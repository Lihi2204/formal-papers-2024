module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2406_04441.L2Semigroup
public import Papers.arxiv_2406_04441.ModelExamples
public import PaperLib.Analysis.Fourier.BabenkoBeckner.CentralLimit
public import PaperLib.Analysis.Fourier.BabenkoBeckner.Tensor
public import PaperLib.Analysis.Fourier.ExponentNecessity
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Sharp Dispersive Estimates for Degenerate Schrödinger Semigroups

This module formalizes Section 4 (`\label{S:main}`) and the Section 1 dispersive applications
(`\eqref{KS}`, `\eqref{feOU}`) of Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups
and the Hörmander hypoellipticity condition"*, `arXiv:2406.04441v1` (2024), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Fourier-disguise & quadratic chirp infrastructure**: `quadChirp`, `quadChirpSchwartz`,
  `disguiseCLE`, `schrodingerSemigroup_fourier_disguise` (`\eqref{disguise}`), and
  `eLpNorm_schrodingerSemigroup_eq_fourier` (`\eqref{Ttnice}`, `\eqref{disguise}`).
* **Proposition 4.2 (`\label{P:TtL1infty}`, `\eqref{1infty}`)**:
  `eLpNorm_schrodingerSemigroup_top_le`.
* **Theorem 4.1(i) (`\label{T:fest}(i)`) — Exponent necessity**:
  `schrodingerSemigroup_exponent_necessity` and `schrodingerSemigroup_clm_exponent_necessity`.
* **Theorem 4.1(ii) (`\label{T:fest}(ii)`) — Sharp Babenko–Beckner dispersive estimate**:
  `sharpDispersiveConst`, `schrodingerSemigroupLp`, `norm_schrodingerSemigroupLp_le`
  (`\eqref{fe}` / `\eqref{fe0}`), `norm_schrodingerSemigroupLp_le_explicit`,
  `norm_schrodingerSemigroupLp_le_nonsharp` (`\eqref{nonsharp}`),
  `schrodingerSemigroupLp_gaussian_sharp_eq`, `opNorm_schrodingerSemigroupLp_eq`, and the `p = 2`
  bridge `schrodingerSemigroupLp_two_eq_schrodingerSemigroupL2`.
* **Section 1 PDE applications**: `norm_schrodingerSemigroupLp_kolmogorov_le` (`\eqref{KS}`) and
  `norm_schrodingerSemigroupLp_ornsteinUhlenbeck_le` (`\eqref{feOU}`).
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Operator SchwartzMap

section ExponentialHelpers

private theorem det_exp_smul_raw {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • B)).det = Real.exp (t * B.trace) := by
  rw [Matrix.det_exp, Matrix.trace_smul, smul_eq_mul, ← Real.exp_eq_exp_ℝ]

end ExponentialHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

private abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev SchwartzC (m : ℕ) := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

section FourierDisguiseAndChirp

/-- Determinant formula for the exponential of a scaled real matrix:
`det(e^{t B}) = e^{t tr B}`. -/
theorem det_exp_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • B)).det = Real.exp (t * B.trace) :=
  det_exp_smul_raw B t

private theorem norm_cexp_imag_div_four (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ) / 4)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.div_ofNat_re]

private theorem norm_schrodingerKernel {m : ℕ} (Q B : MatR m) (x y : ESp m) (t : ℝ) :
    ‖schrodingerKernel Q B x y t‖ =
      (4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B t).det := by
  rw [schrodingerKernel_apply, norm_mul, norm_mul, norm_mul, norm_cexp_imag_div_four, mul_one,
    Complex.norm_exp, show (-Complex.I * (m : ℂ) * Real.pi / 4).re = 0 by simp,
    Real.exp_zero, mul_one, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_mul_inv]

/-- Unimodular quadratic chirp `y ↦ exp(i ⟨M y, y⟩ / 4)` associated with a real matrix `M`. -/
noncomputable def quadChirp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.exp (Complex.I * ((star y.ofLp ⬝ᵥ M.mulVec y.ofLp : ℝ) : ℂ) / 4)

/-- Definitional unfolding of `quadChirp` as a function. -/
theorem quadChirp_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    quadChirp M = fun y : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * ((star y.ofLp ⬝ᵥ M.mulVec y.ofLp : ℝ) : ℂ) / 4) := by
  ext y
  simp only [quadChirp]

/-- Pointwise evaluation of `quadChirp`. -/
theorem quadChirp_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    quadChirp M y = Complex.exp (Complex.I * ((star y.ofLp ⬝ᵥ M.mulVec y.ofLp : ℝ) : ℂ) / 4) := by
  simp only [quadChirp]

/-- Unimodularity of the quadratic chirp: `‖quadChirp M y‖ = 1`. -/
@[simp]
theorem norm_quadChirp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ‖quadChirp M y‖ = 1 := by
  rw [quadChirp_apply]
  exact norm_cexp_imag_div_four _

/-- Multiplicative cancellation between opposite quadratic chirps:
`quadChirp (-M) y * quadChirp M y = 1`. -/
@[simp]
theorem quadChirp_neg_mul_self {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : quadChirp (-M) y * quadChirp M y = 1 := by
  simp only [quadChirp_apply]
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 2
  simp only [Matrix.neg_mulVec, dotProduct_neg, Complex.ofReal_neg]
  ring

/-- The quadratic chirp `quadChirp M` has temperate growth on `ℝ^m`. -/
theorem hasTemperateGrowth_quadChirp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Function.HasTemperateGrowth (quadChirp M) := by
  let coord : Fin m → ESp m →L[ℝ] ℝ := fun i ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v.ofLp i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcoord : ∀ (i : Fin m) (y : ESp m), coord i y = y.ofLp i := fun _ _ ↦ rfl
  have hq :
      Function.HasTemperateGrowth (fun y : ESp m ↦ (star y.ofLp ⬝ᵥ M.mulVec y.ofLp) / 4) := by
    have heq : (fun y : ESp m ↦ (star y.ofLp ⬝ᵥ M.mulVec y.ofLp) / 4) =
        fun y ↦ ∑ i : Fin m, ∑ j : Fin m, (M i j / 4) * (coord i y * coord j y) := by
      ext y
      simp only [hcoord, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact Function.HasTemperateGrowth.sum fun i _ ↦ Function.HasTemperateGrowth.sum fun j _ ↦
      (Function.HasTemperateGrowth.const (M i j / 4)).mul
        ((coord i).hasTemperateGrowth.mul (coord j).hasTemperateGrowth)
  have heq : quadChirp M = (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ∘
      fun y : ESp m ↦ (star y.ofLp ⬝ᵥ M.mulVec y.ofLp) / 4 := by
    ext y
    simp only [quadChirp_apply, Function.comp_apply, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [mul_comm Complex.I, mul_div_right_comm]
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

/-- Multiplication by the quadratic chirp `quadChirp M` as an endomorphism of `𝓢(ℝ^m, ℂ)`. -/
noncomputable def quadChirpSchwartz {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (quadChirp M) φ

/-- Pointwise evaluation of `quadChirpSchwartz`: `quadChirpSchwartz M φ y = φ y * quadChirp M y`. -/
@[simp]
theorem quadChirpSchwartz_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (y : EuclideanSpace ℝ (Fin m)) :
    quadChirpSchwartz M φ y = φ y * quadChirp M y := by
  rw [quadChirpSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadChirp M),
    smul_eq_mul, mul_comm]

/-- Multiplication by `quadChirp M` preserves all `L^r` seminorms (`1 ≤ r ≤ ∞`, and `r ≥ 0`)
on Schwartz space. -/
@[simp]
theorem eLpNorm_quadChirpSchwartz {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (r : ℝ≥0∞) :
    eLpNorm ⇑(quadChirpSchwartz M φ) r volume = eLpNorm ⇑φ r volume := by
  refine eLpNorm_congr_norm_ae (quadChirpSchwartz M φ).continuous.aestronglyMeasurable
    φ.continuous.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [quadChirpSchwartz_apply, norm_mul, norm_quadChirp, mul_one]

private theorem exp_smul_mul_exp_neg_smul {m : ℕ} (B : MatR m) (t : ℝ) :
    NormedSpace.exp (t • B) * NormedSpace.exp ((-t) • B) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left t).smul_right (-t)),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private theorem exp_neg_smul_mul_exp_smul {m : ℕ} (B : MatR m) (t : ℝ) :
    NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
  simpa [neg_neg] using exp_smul_mul_exp_neg_smul B (-t)

/-- Under the Hörmander condition and `t > 0`, the global linear diffeomorphism
`x ↦ (4π)⁻¹ Q(t)⁻¹ e^{tB} x` (`\eqref{dif}`). -/
noncomputable def disguiseCLE {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let Qt := covMatrix Q B t
  have hQt : IsUnit Qt.det := (Matrix.isUnit_iff_isUnit_det Qt).mp (hH t ht).isUnit
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  let F : MatR m := (4 * Real.pi)⁻¹ • (Qt⁻¹ * NormedSpace.exp (t • B))
  let G : MatR m := (4 * Real.pi) • (NormedSpace.exp ((-t) • B) * Qt)
  have hFG : F * G = 1 := by
    dsimp only [F, G]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hpi, one_smul,
      ← mul_assoc, mul_assoc Qt⁻¹, exp_smul_mul_exp_neg_smul, mul_one,
      Matrix.nonsing_inv_mul Qt hQt]
  have hGF : G * F = 1 := by
    dsimp only [F, G]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hpi, one_smul,
      ← mul_assoc, mul_assoc (NormedSpace.exp ((-t) • B)),
      Matrix.mul_nonsing_inv Qt hQt, mul_one, exp_neg_smul_mul_exp_smul]
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (F.mulVec x.ofLp)
      invFun := fun y ↦ WithLp.toLp 2 (G.mulVec y.ofLp)
      left_inv := fun x ↦ by ext i; simp [Matrix.mulVec_mulVec, hGF]
      right_inv := fun y ↦ by ext i; simp [Matrix.mulVec_mulVec, hFG]
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Pointwise evaluation of `disguiseCLE`: `disguiseCLE hH ht x = (4π)⁻¹ Q(t)⁻¹ e^{tB} x`. -/
@[simp]
theorem disguiseCLE_apply {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin m)) :
    disguiseCLE hH ht x =
      WithLp.toLp 2 ((4 * Real.pi)⁻¹ •
        ((covMatrix Q B t)⁻¹.mulVec ((NormedSpace.exp (t • B)).mulVec x.ofLp))) := by
  ext i
  simp [disguiseCLE, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

private theorem linearMap_det_disguiseCLE {m : ℕ} {Q B : MatR m}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    LinearMap.det ((disguiseCLE hH ht).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) =
      ((4 * Real.pi) ^ m * Real.exp (-t * B.trace) * (covMatrix Q B t).det)⁻¹ := by
  let e : ESp m ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  let F : MatR m := (4 * Real.pi)⁻¹ • ((covMatrix Q B t)⁻¹ * NormedSpace.exp (t • B))
  have hconj : (e : ESp m →ₗ[ℝ] (Fin m → ℝ)).comp
      (((disguiseCLE hH ht).toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m).comp
        (e.symm : (Fin m → ℝ) →ₗ[ℝ] ESp m)) = Matrix.toLin' F := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change ((disguiseCLE hH ht) (WithLp.toLp 2 v)).ofLp i = (F.mulVec v) i
    rw [disguiseCLE_apply]
    simp [F, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_toLin']
  dsimp only [F]
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', det_exp_smul, neg_mul, Real.exp_neg, inv_pow, mul_inv, mul_inv, inv_inv]
  ring

/-- Pushforward of Lebesgue measure under `disguiseCLE`:
`Measure.map (disguiseCLE hH ht) volume = ENNReal.ofReal ((4π)^m e^{-t tr B} det Q(t)) • volume`.
-/
theorem map_disguiseCLE {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    Measure.map (disguiseCLE hH ht) volume =
      ENNReal.ofReal ((4 * Real.pi) ^ m * Real.exp (-t * B.trace) * (covMatrix Q B t).det) •
        volume := by
  let A := disguiseCLE hH ht
  let J : ℝ := (4 * Real.pi) ^ m * Real.exp (-t * B.trace) * (covMatrix Q B t).det
  have hdet_pos : 0 < (covMatrix Q B t).det := (hH t ht).det_pos
  have hJ_pos : 0 < J := by dsimp only [J]; positivity
  have hdet_ne : LinearMap.det (A.toContinuousLinearMap : ESp m →ₗ[ℝ] ESp m) ≠ 0 := by
    rw [linearMap_det_disguiseCLE]; exact (inv_pos.mpr hJ_pos).ne'
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ESp m)) hdet_ne
  dsimp only [A] at hm ⊢
  rw [linearMap_det_disguiseCLE, inv_inv, abs_of_pos hJ_pos] at hm
  exact hm

private theorem eLpNorm_comp_disguiseCLE {m : ℕ} {Q B : MatR m}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) {g : ESp m → ℂ}
    (hg : AEStronglyMeasurable g volume) (q : ℝ≥0∞) :
    eLpNorm (g ∘ disguiseCLE hH ht) q volume =
      ENNReal.ofReal (((4 * Real.pi) ^ m * Real.exp (-t * B.trace) * (covMatrix Q B t).det) ^
        q⁻¹.toReal) * eLpNorm g q volume := by
  let A := disguiseCLE hH ht
  let J : ℝ := (4 * Real.pi) ^ m * Real.exp (-t * B.trace) * (covMatrix Q B t).det
  have hdet_pos : 0 < (covMatrix Q B t).det := (hH t ht).det_pos
  have hJ_pos : 0 < J := by dsimp only [J]; positivity
  have hmap : Measure.map A volume = ENNReal.ofReal J • volume := map_disguiseCLE hH ht
  have hg_map : AEStronglyMeasurable g (Measure.map A volume) := by
    dsimp only [A]; rw [hmap]; exact hg.smul_measure (ENNReal.ofReal J)
  rw [← eLpNorm_map_measure hg_map A.continuous.aemeasurable, hmap,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hJ_pos).ne', smul_eq_mul,
    one_div, ENNReal.toReal_inv, ← ENNReal.ofReal_rpow_of_pos hJ_pos]

/-- **Fourier-disguise representation (`\eqref{disguise}`)**: for `t > 0` and `φ ∈ 𝓢(ℝ^m, ℂ)`,
`𝒯(t) φ(x)` equals a unimodular chirp and scaling prefactor times the Fourier transform of
`y ↦ φ(y) exp(i ⟨Q(t)⁻¹ y, y⟩ / 4)` evaluated at `(4π)⁻¹ Q(t)⁻¹ e^{tB} x`. -/
theorem schrodingerSemigroup_fourier_disguise {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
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
          (WithLp.toLp 2 ((4 * Real.pi)⁻¹ •
            ((covMatrix Q B t)⁻¹.mulVec ((NormedSpace.exp (t • B)).mulVec x.ofLp)))) := by
  let M : MatR m := (covMatrix Q B t)⁻¹
  let z : Fin m → ℝ := (NormedSpace.exp (t • B)).mulVec x.ofLp
  let ξ : ESp m := WithLp.toLp 2 ((4 * Real.pi)⁻¹ • M.mulVec z)
  have hMT : Mᵀ = M := by
    dsimp only [M]
    rw [Matrix.transpose_nonsing_inv, (hH t ht).isHermitian.isSymm.eq]
  have hquad (y : ESp m) :
      star (y.ofLp - z) ⬝ᵥ M.mulVec (y.ofLp - z) =
        star y.ofLp ⬝ᵥ M.mulVec y.ofLp + star z ⬝ᵥ M.mulVec z - 2 * ⟪y, ξ⟫_ℝ * (4 * Real.pi) := by
    have hsym : star y.ofLp ⬝ᵥ M.mulVec z = star z ⬝ᵥ M.mulVec y.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, dotProduct_comm]
      simp only [star_trivial]
    have hinner : ⟪y, ξ⟫_ℝ * (4 * Real.pi) = star y.ofLp ⬝ᵥ M.mulVec z := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp only [ξ, star_trivial, dotProduct_smul, smul_eq_mul]
      field_simp [Real.pi_ne_zero]
    rw [Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      mul_assoc 2, hinner, hsym]
    ring
  rw [schrodingerSemigroup_pos Q B ht, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [schrodingerKernel_apply]
  change (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
      ((Real.sqrt (covMatrix Q B t).det : ℝ) : ℂ)⁻¹ *
      Complex.exp (Complex.I * ((star (y.ofLp - z) ⬝ᵥ M.mulVec (y.ofLp - z) : ℝ) : ℂ) / 4) *
        φ y =
    (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
      ((Real.sqrt (covMatrix Q B t).det : ℝ) : ℂ)⁻¹ *
      Complex.exp (Complex.I * ((star z ⬝ᵥ M.mulVec z : ℝ) : ℂ) / 4) *
      (Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (φ y * Complex.exp (Complex.I * ((star y.ofLp ⬝ᵥ M.mulVec y.ofLp : ℝ) : ℂ) / 4)))
  rw [hquad y]
  have hexp :
      Complex.exp (Complex.I *
        (((star y.ofLp ⬝ᵥ M.mulVec y.ofLp + star z ⬝ᵥ M.mulVec z -
          2 * ⟪y, ξ⟫_ℝ * (4 * Real.pi) : ℝ) : ℂ)) / 4) =
      Complex.exp (Complex.I * ((star z ⬝ᵥ M.mulVec z : ℝ) : ℂ) / 4) *
        (Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * ((star y.ofLp ⬝ᵥ M.mulVec y.ofLp : ℝ) : ℂ) / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hexp]
  ring

private theorem eLpNorm_schrodingerSemigroup_eq_fourier_of_one_le {m : ℕ} {Q B : MatR m}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {q : ℝ≥0∞} (φ : SchwartzC m) :
    eLpNorm (schrodingerSemigroup Q B t ⇑φ) q volume =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * q⁻¹.toReal) *
        Real.exp (-B.trace * q⁻¹.toReal * t) /
        (covMatrix Q B t).det ^ (1 / 2 - q⁻¹.toReal)) *
      eLpNorm (𝓕 (fun y : ESp m ↦
        φ y * Complex.exp (Complex.I *
          ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4))) q volume := by
  let ψ : SchwartzC m := quadChirpSchwartz (covMatrix Q B t)⁻¹ φ
  have hψ_fn : (ψ : ESp m → ℂ) = fun y : ESp m ↦
      φ y * Complex.exp (Complex.I *
        ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4) :=
    funext fun y ↦ (quadChirpSchwartz_apply _ φ y).trans (by rw [quadChirp_apply])
  let c₀ : ℝ := (4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B t).det
  have hdet_pos : 0 < (covMatrix Q B t).det := (hH t ht).det_pos
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hnorm_eq : ∀ᵐ x : ESp m ∂volume,
      ‖schrodingerSemigroup Q B t ⇑φ x‖ = ‖c₀ • ((𝓕 ⇑ψ) ∘ disguiseCLE hH ht) x‖ := by
    refine .of_forall fun x ↦ ?_
    dsimp only [Pi.smul_apply, Function.comp_apply]
    rw [schrodingerSemigroup_fourier_disguise hH ht φ x, ← hψ_fn, ← disguiseCLE_apply hH ht x,
      Complex.real_smul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_cexp_imag_div_four, mul_one, Complex.norm_exp,
      show (-Complex.I * (m : ℂ) * Real.pi / 4).re = 0 by simp,
      Real.exp_zero, mul_one, norm_inv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hc₀_pos.le]
    dsimp only [c₀]
    ring
  have hmeas_lhs : AEStronglyMeasurable (schrodingerSemigroup Q B t ⇑φ) volume := by
    have heq : schrodingerSemigroup Q B t ⇑φ = ⇑(schrodingerSemigroupSchwartz Q B t φ) :=
      funext fun x ↦ (schrodingerSemigroupSchwartz_apply hH ht.le φ x).symm
    rw [heq]; exact (schrodingerSemigroupSchwartz Q B t φ).continuous.aestronglyMeasurable
  have hmeas_rhs : AEStronglyMeasurable (c₀ • ((𝓕 ⇑ψ) ∘ disguiseCLE hH ht)) volume :=
    (Continuous.const_smul ((𝓕 ψ).continuous.comp (disguiseCLE hH ht).continuous) c₀
      ).aestronglyMeasurable
  rw [eLpNorm_congr_norm_ae hmeas_lhs hmeas_rhs hnorm_eq, eLpNorm_const_smul,
    Real.eNorm_eq_ofReal_abs, abs_of_pos hc₀_pos,
    eLpNorm_comp_disguiseCLE hH ht (𝓕 ψ).continuous.aestronglyMeasurable q, ← mul_assoc,
    ← ENNReal.ofReal_mul hc₀_pos.le, ← hψ_fn]
  congr 2
  let J : ℝ := (4 * Real.pi) ^ m * Real.exp (-t * B.trace) * (covMatrix Q B t).det
  have hJ_pos : 0 < J := by dsimp only [J]; positivity
  have hJ_rpow : J ^ q⁻¹.toReal =
      (4 * Real.pi) ^ ((m : ℝ) * q⁻¹.toReal) * Real.exp (-B.trace * q⁻¹.toReal * t) *
        (covMatrix Q B t).det ^ q⁻¹.toReal := by
    dsimp only [J]
    rw [Real.mul_rpow (by positivity) hdet_pos.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (4 * Real.pi) m, ← Real.rpow_mul (by positivity), ← Real.exp_mul]
    congr 1
    congr 1
    ring_nf
  dsimp only [c₀]
  rw [hJ_rpow, Real.sqrt_eq_rpow, div_eq_mul_inv ((4 * Real.pi) ^ _), div_eq_mul_inv (_ * _),
    ← Real.rpow_neg hdet_pos.le, ← Real.rpow_neg hdet_pos.le]
  calc (4 * Real.pi) ^ (-(m : ℝ) / 2) * (covMatrix Q B t).det ^ (-(1 / 2 : ℝ)) *
        ((4 * Real.pi) ^ ((m : ℝ) * q⁻¹.toReal) * Real.exp (-B.trace * q⁻¹.toReal * t) *
          (covMatrix Q B t).det ^ q⁻¹.toReal)
      = ((4 * Real.pi) ^ (-(m : ℝ) / 2) * (4 * Real.pi) ^ ((m : ℝ) * q⁻¹.toReal)) *
          Real.exp (-B.trace * q⁻¹.toReal * t) *
          ((covMatrix Q B t).det ^ (-(1 / 2 : ℝ)) * (covMatrix Q B t).det ^ q⁻¹.toReal) := by
        ring
    _ = (4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * q⁻¹.toReal) *
          Real.exp (-B.trace * q⁻¹.toReal * t) *
          (covMatrix Q B t).det ^ (-(1 / 2 - q⁻¹.toReal)) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add hdet_pos]
        congr 2
        ring

/-- **`L^{p'}` norm reduction (`\eqref{Ttnice}`, `\eqref{disguise}`)**: for `t > 0` and
`p : ℝ≥0∞`, the `L^{p'}` norm of `𝒯(t) φ` reduces via `y = (4π)⁻¹ Q(t)⁻¹ e^{tB} x` (with Jacobian
`(4π)^m e^{-t tr B} det Q(t)`) to the `L^{p'}` norm of `𝓕 (φ · exp(i ⟨Q(t)⁻¹·, ·⟩ / 4))`. -/
theorem eLpNorm_schrodingerSemigroup_eq_fourier {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    eLpNorm (schrodingerSemigroup Q B t ⇑φ) p.conjExponent volume =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * p.conjExponent⁻¹.toReal) *
        Real.exp (-B.trace * p.conjExponent⁻¹.toReal * t) /
        (covMatrix Q B t).det ^ (1 / 2 - p.conjExponent⁻¹.toReal)) *
      eLpNorm (𝓕 (fun y : EuclideanSpace ℝ (Fin m) ↦
        φ y * Complex.exp (Complex.I *
          ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4)))
        p.conjExponent volume :=
  eLpNorm_schrodingerSemigroup_eq_fourier_of_one_le hH ht φ

end FourierDisguiseAndChirp

section L1LinftyAndExponentNecessity

/-- **Proposition 4.2 (`\label{P:TtL1infty}`) — `L¹ → L^∞` Dispersive Estimate (`\eqref{1infty}`)**:
for `t > 0`, `‖𝒯(t) φ‖_{L^∞} ≤ (4π)^{-m/2} (det Q(t))^{-1/2} ‖φ‖_{L¹}` for all `φ ∈ 𝓢(ℝ^m, ℂ)`. -/
theorem eLpNorm_schrodingerSemigroup_top_le {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    eLpNorm (schrodingerSemigroup Q B t ⇑φ) ⊤ volume ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B t).det) *
        eLpNorm ⇑φ 1 volume := by
  let C₀ : ℝ := (4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.sqrt (covMatrix Q B t).det
  have hdet_pos : 0 < (covMatrix Q B t).det := (hH t ht).det_pos
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hmeas : AEStronglyMeasurable (schrodingerSemigroup Q B t ⇑φ) volume := by
    have heq : schrodingerSemigroup Q B t ⇑φ = ⇑(schrodingerSemigroupSchwartz Q B t φ) :=
      funext fun x ↦ (schrodingerSemigroupSchwartz_apply hH ht.le φ x).symm
    rw [heq]; exact (schrodingerSemigroupSchwartz Q B t φ).continuous.aestronglyMeasurable
  have hpt : ∀ x : ESp m, ‖schrodingerSemigroup Q B t ⇑φ x‖ ≤ C₀ * ∫ y : ESp m, ‖φ y‖ := by
    intro x
    rw [schrodingerSemigroup_pos Q B ht]
    calc ‖∫ y : ESp m, schrodingerKernel Q B
            (WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)) y t * φ y‖
        ≤ ∫ y : ESp m, ‖schrodingerKernel Q B
            (WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)) y t * φ y‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y : ESp m, C₀ * ‖φ y‖ := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_mul, norm_schrodingerKernel]
      _ = C₀ * ∫ y : ESp m, ‖φ y‖ := integral_const_mul C₀ _
  rw [eLpNorm_exponent_top hmeas,
    eLpNorm_one_eq_lintegral_eNorm φ.continuous.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm φ.integrable, ← ENNReal.ofReal_mul hC₀]
  exact essSup_le_of_ae_le _ (.of_forall fun x ↦ by
    dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt x))

/-- **Theorem 4.1(i) (`\label{T:fest}(i)`) — Exponent Necessity (`eLpNorm` form)**: if for some
`t > 0` and `1 ≤ p, q ≤ ∞` the operator `𝒯(t)` satisfies `‖𝒯(t) φ‖_{L^q} ≤ C ‖φ‖_{L^p}` on
`𝓢(ℝ^m, ℂ)` with `m ≥ 1`, then `p ≤ 2` and `q = p'`. -/
theorem schrodingerSemigroup_exponent_necessity {m : ℕ} [NeZero m]
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    {t : ℝ} (ht : 0 < t) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
        eLpNorm (schrodingerSemigroup Q B t ⇑φ) q volume ≤
          ENNReal.ofReal C * eLpNorm ⇑φ p volume) :
    p ≤ 2 ∧ q = p.conjExponent := by
  have : Nontrivial (ESp m) := by
    refine ⟨0, EuclideanSpace.single (0 : Fin m) 1, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : ESp m ↦ v 0) h
    simp at h0
  obtain ⟨C, hC0, hC⟩ := hbound
  let K : ℝ := (4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * q⁻¹.toReal) *
    Real.exp (-B.trace * q⁻¹.toReal * t) /
    (covMatrix Q B t).det ^ (1 / 2 - q⁻¹.toReal)
  have hdet_pos : 0 < (covMatrix Q B t).det := (hH t ht).det_pos
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine MeasureTheory.exponent_necessity_of_eLpNorm_fourier_le (E := ESp m) hp1 hq1
    ⟨C / K, div_nonneg hC0 hK_pos.le, fun ψ ↦ ?_⟩
  let φ : SchwartzC m := quadChirpSchwartz (-(covMatrix Q B t)⁻¹) ψ
  have hrecover : (fun y : ESp m ↦ φ y * Complex.exp (Complex.I *
      ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4)) = ⇑ψ := by
    ext y
    change φ y * quadChirp (covMatrix Q B t)⁻¹ y = ψ y
    rw [quadChirpSchwartz_apply, mul_assoc, quadChirp_neg_mul_self, mul_one]
  have hstep := hC φ
  rw [eLpNorm_schrodingerSemigroup_eq_fourier_of_one_le hH ht φ, hrecover,
    eLpNorm_quadChirpSchwartz] at hstep
  have hinv_le : ENNReal.ofReal K⁻¹ * (ENNReal.ofReal K * eLpNorm (𝓕 ⇑ψ) q volume) ≤
      ENNReal.ofReal K⁻¹ * (ENNReal.ofReal C * eLpNorm ⇑ψ p volume) := by
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le),
    inv_mul_cancel₀ hK_pos.ne', ENNReal.ofReal_one, one_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le), inv_mul_eq_div] at hinv_le
  exact hinv_le

/-- **Theorem 4.1(i) (`\label{T:fest}(i)`) — Exponent Necessity (CLM extension form)**: if for
some `t > 0` and `1 ≤ p, q ≤ ∞` with `m ≥ 1` there exists a continuous linear operator
`T : L^p(ℝ^m) →L[ℂ] L^q(ℝ^m)` extending `𝒯(t)` on `𝓢(ℝ^m, ℂ)`, then `p ≤ 2` and `q = p'`. -/
theorem schrodingerSemigroup_clm_exponent_necessity {m : ℕ} [NeZero m]
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    {t : ℝ} (ht : 0 < t) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp ℂ q (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (hT : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      T (φ.toLp p volume) = (schrodingerSemigroupSchwartz Q B t φ).toLp q volume) :
    p ≤ 2 ∧ q = p.conjExponent := by
  refine schrodingerSemigroup_exponent_necessity hH ht hp1 hq1 ⟨‖T‖, norm_nonneg T, fun φ ↦ ?_⟩
  have hL : eLpNorm (schrodingerSemigroup Q B t ⇑φ) q volume =
      ENNReal.ofReal ‖T (φ.toLp p volume)‖ := by
    have h1 : eLpNorm (schrodingerSemigroup Q B t ⇑φ) q volume =
        eLpNorm ((schrodingerSemigroupSchwartz Q B t φ).toLp q volume : ESp m → ℂ) q volume := by
      rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ q volume)]
      exact eLpNorm_congr_ae
        (.of_forall fun x ↦ (schrodingerSemigroupSchwartz_apply hH ht.le φ x).symm)
    rw [h1, ← hT φ, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hR : eLpNorm ⇑φ p volume = ENNReal.ofReal ‖φ.toLp p volume‖ := by
    rw [← eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ p volume), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [hL, hR, ← ENNReal.ofReal_mul (norm_nonneg T)]
  exact ENNReal.ofReal_le_ofReal (T.le_opNorm _)

end L1LinftyAndExponentNecessity

section DispersiveConstants

/-- Non-sharp Riesz–Thorin dispersive prefactor `\eqref{nonsharp}`:
`(4π)^{-m/2 + m/p'} e^{-(tr B / p') t} (det Q(t))^{-(1/2 - 1/p')}`. -/
noncomputable def dispersiveConst {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (p : ℝ≥0∞) : ℝ :=
  (4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * p.conjExponent⁻¹.toReal) *
    Real.exp (-B.trace * p.conjExponent⁻¹.toReal * t) /
    (covMatrix Q B t).det ^ (1 / 2 - p.conjExponent⁻¹.toReal)

/-- Definitional expansion of `dispersiveConst`. -/
theorem dispersiveConst_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (p : ℝ≥0∞) :
    dispersiveConst Q B t p =
      (4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * p.conjExponent⁻¹.toReal) *
        Real.exp (-B.trace * p.conjExponent⁻¹.toReal * t) /
        (covMatrix Q B t).det ^ (1 / 2 - p.conjExponent⁻¹.toReal) := by
  simp only [dispersiveConst]

/-- Positivity of `dispersiveConst Q B t p` for `t > 0` under the Hörmander condition. -/
theorem dispersiveConst_pos {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) (p : ℝ≥0∞) :
    0 < dispersiveConst Q B t p := by
  have hdet_pos : 0 < (covMatrix Q B t).det := (hH t ht).det_pos
  rw [dispersiveConst_def]
  positivity

/-- Sharp Babenko–Beckner dispersive constant `\eqref{fe}` / `\eqref{fe0}`:
`babenkoBecknerConst p.toReal ^ m * dispersiveConst Q B t p`. -/
noncomputable def sharpDispersiveConst {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (p : ℝ≥0∞) : ℝ :=
  babenkoBecknerConst p.toReal ^ m * dispersiveConst Q B t p

/-- Definitional expansion of `sharpDispersiveConst`. -/
theorem sharpDispersiveConst_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (p : ℝ≥0∞) :
    sharpDispersiveConst Q B t p =
      babenkoBecknerConst p.toReal ^ m * dispersiveConst Q B t p := by
  simp only [sharpDispersiveConst]

/-- Positivity of `sharpDispersiveConst Q B t p` for `1 ≤ p ≤ 2` and `t > 0`. -/
theorem sharpDispersiveConst_pos {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    0 < sharpDispersiveConst Q B t p := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
  rw [sharpDispersiveConst_def]
  exact mul_pos (pow_pos (babenkoBecknerConst_pos hp_real) m) (dispersiveConst_pos hH ht p)

/-- Explicit formula for `sharpDispersiveConst` when `1 < p ≤ 2`:
`(p^{1/p} / p'^{1/p'})^{m/2} (4π)^{-m/2 + m/p'} e^{-(tr B / p') t} (det Q(t))^{-(1/2 - 1/p')}`. -/
theorem sharpDispersiveConst_eq {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    sharpDispersiveConst Q B t p =
      (p.toReal ^ p⁻¹.toReal / p.conjExponent.toReal ^ p.conjExponent⁻¹.toReal) ^
          ((m : ℝ) / 2) *
        ((4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * p.conjExponent⁻¹.toReal) *
          Real.exp (-B.trace * p.conjExponent⁻¹.toReal * t) /
          (covMatrix Q B t).det ^ (1 / 2 - p.conjExponent⁻¹.toReal)) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hp_conj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  have hpq_real := hp_conj.toReal hp_gt1
  have hpq_sum : 1 / p.toReal + 1 / p.conjExponent.toReal = 1 := by
    simpa only [one_div] using hpq_real.inv_add_inv_eq_one
  have hbb := babenkoBecknerConst_eq_of_conjExponent hp_gt1 hpq_sum
  have hnonneg :
      0 ≤ p.toReal ^ p⁻¹.toReal / p.conjExponent.toReal ^ p.conjExponent⁻¹.toReal := by
    have h1 : 0 ≤ p.toReal := (zero_lt_one.trans hp_gt1).le
    have h2 : 0 ≤ p.conjExponent.toReal := ENNReal.toReal_nonneg
    positivity
  rw [sharpDispersiveConst_def, dispersiveConst_def, hbb]
  congr 1
  simp only [one_div, ← ENNReal.toReal_inv] at ⊢
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  congr 1
  ring

/-- Strict improvement of the sharp constant over `\eqref{nonsharp}` for `m ≥ 1` and
`1 < p < 2`. -/
theorem sharpDispersiveConst_lt_dispersiveConst {m : ℕ} [NeZero m]
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p < 2) :
    sharpDispersiveConst Q B t p < dispersiveConst Q B t p := by
  have hp_top : p ≠ ∞ := (hp2.trans ENNReal.ofNat_lt_top).ne
  have hp_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hp_lt2 : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hp2
  have hbb_pos : 0 < babenkoBecknerConst p.toReal := babenkoBecknerConst_pos hp_gt1.le
  have hbb_lt : babenkoBecknerConst p.toReal < 1 := babenkoBecknerConst_lt_one hp_gt1 hp_lt2
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hpow_lt : babenkoBecknerConst p.toReal ^ m < 1 :=
    pow_lt_one₀ hbb_pos.le hbb_lt hm_pos.ne'
  rw [sharpDispersiveConst_def]
  exact mul_lt_of_lt_one_left (dispersiveConst_pos hH ht p) hpow_lt

end DispersiveConstants

section SharpDispersiveLpExtension

/-- Schwartz-space sharp `L^p → L^{p'}` dispersive estimate via Babenko–Beckner's theorem. -/
theorem schwartz_norm_schrodingerSemigroup_toLp_sharp_le {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ‖(SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ p.conjExponent volume)
        (schrodingerSemigroupSchwartz Q B t φ)‖ ≤
      sharpDispersiveConst Q B t p *
        ‖(SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ p volume) φ‖ := by
  have hC : 0 ≤ sharpDispersiveConst Q B t p := (sharpDispersiveConst_pos hH ht hp1 hp2).le
  rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply, Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm ((schrodingerSemigroupSchwartz Q B t φ).toLp p.conjExponent volume :
      ESp m → ℂ) p.conjExponent volume =
      eLpNorm (schrodingerSemigroup Q B t ⇑φ) p.conjExponent volume := by
    rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ p.conjExponent volume)]
    exact eLpNorm_congr_ae (.of_forall fun x ↦ schrodingerSemigroupSchwartz_apply hH ht.le φ x)
  have h2 : eLpNorm (φ.toLp p volume : ESp m → ℂ) p volume = eLpNorm ⇑φ p volume :=
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ p volume)
  rw [h1, h2]
  let ψ : SchwartzC m := quadChirpSchwartz (covMatrix Q B t)⁻¹ φ
  have hψ_fn : (ψ : ESp m → ℂ) = fun y : ESp m ↦
      φ y * Complex.exp (Complex.I *
        ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4) :=
    funext fun y ↦ (quadChirpSchwartz_apply _ φ y).trans (by rw [quadChirp_apply])
  have hbb := (ψ.integrable.eLpNorm_fourier_le_babenkoBeckner hp1 hp2).trans_eq
    (congrArg (ENNReal.ofReal (babenkoBecknerConst p.toReal ^ Module.finrank ℝ (ESp m)) * ·)
      (eLpNorm_quadChirpSchwartz (covMatrix Q B t)⁻¹ φ p))
  rw [finrank_euclideanSpace_fin] at hbb
  have hdisp_nn : 0 ≤ dispersiveConst Q B t p := (dispersiveConst_pos hH ht p).le
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
  have hbb_nn : 0 ≤ babenkoBecknerConst p.toReal ^ m :=
    pow_nonneg (babenkoBecknerConst_pos hp_real).le m
  have heLp : eLpNorm (schrodingerSemigroup Q B t ⇑φ) p.conjExponent volume ≤
      ENNReal.ofReal (sharpDispersiveConst Q B t p) * eLpNorm ⇑φ p volume := by
    rw [eLpNorm_schrodingerSemigroup_eq_fourier hH ht φ, ← hψ_fn]
    change ENNReal.ofReal (dispersiveConst Q B t p) * eLpNorm (𝓕 ⇑ψ) p.conjExponent volume ≤ _
    refine (mul_le_mul_of_nonneg_left hbb bot_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hdisp_nn, mul_comm (dispersiveConst Q B t p),
      sharpDispersiveConst_def]
  have htop : ENNReal.ofReal (sharpDispersiveConst Q B t p) * eLpNorm ⇑φ p volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (φ.memLp p volume).eLpNorm_lt_top.ne
  have hmono := ENNReal.toReal_mono htop heLp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hmono

private noncomputable def schwartzRangeSemigroupCLM {m : ℕ} {Q B : MatR m}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    LinearMap.range
        (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ p volume).toLinearMap →L[ℂ]
      Lp ℂ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  let e := (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ p volume).toLinearMap
  let f :=
    (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ
      p.conjExponent volume).toLinearMap.comp (schrodingerSemigroupSchwartz Q B t).toLinearMap
  have hker : LinearMap.ker e ≤ LinearMap.ker f := fun φ hφ ↦ by
    rw [LinearMap.mem_ker] at hφ ⊢
    have h := schwartz_norm_schrodingerSemigroup_toLp_sharp_le hH ht hp1 hp2 φ
    change (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ p volume) φ = 0 at hφ
    rw [hφ, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  (((LinearMap.ker e).liftQ f hker).comp e.quotKerEquivRange.symm.toLinearMap).mkContinuous
    (sharpDispersiveConst Q B t p) fun ⟨y, φ, hφ⟩ ↦ by
      have hq : e.quotKerEquivRange.symm ⟨y, φ, hφ⟩ = Submodule.Quotient.mk φ := by
        subst hφ
        exact LinearMap.quotKerEquivRange_symm_apply_image e φ _
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply]
      change ‖(SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ p.conjExponent volume)
          (schrodingerSemigroupSchwartz Q B t φ)‖ ≤ sharpDispersiveConst Q B t p * ‖y‖
      rw [← hφ]
      exact schwartz_norm_schrodingerSemigroup_toLp_sharp_le hH ht hp1 hp2 φ

/-- **Theorem 4.1(ii) (`\label{T:fest}(ii)`) — Dispersive `L^p → L^{p'}` Extension**:
for `HormanderCondition Q B`, `t > 0`, and `1 ≤ p ≤ 2`, the unique continuous `ℂ`-linear extension
of `𝒯(t)` from `𝓢(ℝ^m, ℂ)` to `L^p(ℝ^m) →L[ℂ] L^{p'}(ℝ^m)`. -/
noncomputable def schrodingerSemigroupLp {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp ℂ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin m))) := by
  classical
  exact if h : HormanderCondition Q B ∧ 0 < t then
    (schwartzRangeSemigroupCLM h.1 h.2 hp1 hp2).extend
      (LinearMap.range
        (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin m)) ℂ p volume).toLinearMap).subtypeL
  else
    0

/-- On Schwartz functions `φ ∈ 𝓢(ℝ^m, ℂ)`, `schrodingerSemigroupLp` agrees with
`schrodingerSemigroupSchwartz Q B t φ`. -/
@[simp]
theorem schrodingerSemigroupLp_toLp_schwartz {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    schrodingerSemigroupLp Q B t p hp1 hp2 (φ.toLp p volume) =
      (schrodingerSemigroupSchwartz Q B t φ).toLp p.conjExponent volume := by
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hdense0 : DenseRange (SchwartzMap.toLpCLM ℂ (E := ESp m) ℂ p volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  have hdense :
      DenseRange
        (LinearMap.range
          (SchwartzMap.toLpCLM ℂ (E := ESp m) ℂ p volume).toLinearMap).subtypeL := by
    rw [DenseRange] at hdense0 ⊢
    convert hdense0 using 1
    ext u
    simp [Set.mem_range]
  let e := (SchwartzMap.toLpCLM ℂ (E := ESp m) ℂ p volume).toLinearMap
  have hext := (schwartzRangeSemigroupCLM hH ht hp1 hp2).extend_eq hdense
    isUniformEmbedding_subtype_val.isUniformInducing ⟨e φ, LinearMap.mem_range_self e φ⟩
  have hval : schwartzRangeSemigroupCLM hH ht hp1 hp2 ⟨e φ, LinearMap.mem_range_self e φ⟩ =
      (schrodingerSemigroupSchwartz Q B t φ).toLp p.conjExponent volume := by
    dsimp only [schwartzRangeSemigroupCLM, LinearMap.mkContinuous_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  dsimp only [schrodingerSemigroupLp]
  simp only [hH, ht, and_self, ↓reduceDIte]
  exact hext.trans hval

/-- Uniqueness of the continuous `L^p → L^{p'}` extension of `𝒯(t)` from Schwartz space. -/
theorem schrodingerSemigroupLp_unique {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp ℂ p.conjExponent (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (hT : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      T (φ.toLp p volume) = (schrodingerSemigroupSchwartz Q B t φ).toLp p.conjExponent volume) :
    T = schrodingerSemigroupLp Q B t p hp1 hp2 := by
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ESp m) ℂ p volume) :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  refine DFunLike.coe_injective (hdense.equalizer T.continuous
    (schrodingerSemigroupLp Q B t p hp1 hp2).continuous (funext fun φ ↦ ?_))
  dsimp only [Function.comp_apply]
  rw [SchwartzMap.toLpCLM_apply, hT φ, schrodingerSemigroupLp_toLp_schwartz hH ht hp1 hp2 φ]

/-- **Theorem 4.1(ii) (`\label{T:fest}(ii)`) — Sharp Dispersive `L^p → L^{p'}` Estimate
(`\eqref{fe}`, `\eqref{fe0}`)**: for `1 ≤ p ≤ 2`, `t > 0`, and `f ∈ L^p(ℝ^m)`,
`‖𝒯(t) f‖_{L^{p'}} ≤ sharpDispersiveConst Q B t p * ‖f‖_{L^p}`. -/
theorem norm_schrodingerSemigroupLp_le {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖schrodingerSemigroupLp Q B t p hp1 hp2 f‖ ≤ sharpDispersiveConst Q B t p * ‖f‖ := by
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ESp m) ℂ p volume) :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  refine hdense.induction (fun v hv ↦ ?_) (isClosed_le (by fun_prop) (by fun_prop)) f
  rcases hv with ⟨φ, rfl⟩
  rw [SchwartzMap.toLpCLM_apply, schrodingerSemigroupLp_toLp_schwartz hH ht hp1 hp2 φ]
  simpa only [SchwartzMap.toLpCLM_apply] using
    schwartz_norm_schrodingerSemigroup_toLp_sharp_le hH ht hp1 hp2 φ

/-- **Theorem 4.1(ii) (`\label{T:fest}(ii)`) — Explicit Sharp Formula (`\eqref{fe}`)**:
for `1 < p ≤ 2`, `t > 0`, and `f ∈ L^p(ℝ^m)`, expands `sharpDispersiveConst` into
`(p^{1/p} / p'^{1/p'})^{m/2} (4π)^{-m/2 + m/p'} e^{-(tr B / p') t} (det Q(t))^{-(1/2 - 1/p')}`. -/
theorem norm_schrodingerSemigroupLp_le_explicit {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖schrodingerSemigroupLp Q B t p hp1.le hp2 f‖ ≤
      (p.toReal ^ p⁻¹.toReal / p.conjExponent.toReal ^ p.conjExponent⁻¹.toReal) ^
          ((m : ℝ) / 2) *
        ((4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * p.conjExponent⁻¹.toReal) *
          Real.exp (-B.trace * p.conjExponent⁻¹.toReal * t) /
          (covMatrix Q B t).det ^ (1 / 2 - p.conjExponent⁻¹.toReal)) * ‖f‖ := by
  rw [← sharpDispersiveConst_eq Q B t hp1 hp2]
  exact norm_schrodingerSemigroupLp_le hH ht hp1.le hp2 f

/-- **Non-sharp Riesz–Thorin Dispersive Estimate (`\eqref{nonsharp}`)**:
for `1 ≤ p ≤ 2`, `t > 0`, and `f ∈ L^p(ℝ^m)`,
`‖𝒯(t) f‖_{L^{p'}} ≤ dispersiveConst Q B t p * ‖f‖_{L^p}`. -/
theorem norm_schrodingerSemigroupLp_le_nonsharp {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖schrodingerSemigroupLp Q B t p hp1 hp2 f‖ ≤ dispersiveConst Q B t p * ‖f‖ := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_real_ge1 : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
  have hp_real_le2 : p.toReal ≤ 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hbb_le : babenkoBecknerConst p.toReal ^ m ≤ 1 :=
    pow_le_one₀ (babenkoBecknerConst_pos hp_real_ge1).le
      (babenkoBecknerConst_le_one hp_real_ge1 hp_real_le2)
  have hsharp_le : sharpDispersiveConst Q B t p ≤ dispersiveConst Q B t p := by
    rw [sharpDispersiveConst_def]
    exact mul_le_of_le_one_left (dispersiveConst_pos hH ht p).le hbb_le
  exact (norm_schrodingerSemigroupLp_le hH ht hp1 hp2 f).trans
    (mul_le_mul_of_nonneg_right hsharp_le (norm_nonneg f))

/-- **Sharpness Maximizer for `1 < p ≤ 2`**: the chirped self-dual Gaussian
`φ(y) = exp(-π‖y‖²) exp(-i ⟨Q(t)⁻¹ y, y⟩ / 4)` is nonzero in `L^p(ℝ^m)` and attains exact
equality in `norm_schrodingerSemigroupLp_le`. -/
theorem schrodingerSemigroupLp_gaussian_sharp_eq {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      φ.toLp p volume ≠ 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin m),
        φ y = MeasureTheory.gaussianPiInnerProduct y * quadChirp (-(covMatrix Q B t)⁻¹) y) ∧
      ‖schrodingerSemigroupLp Q B t p hp1.le hp2 (φ.toLp p volume)‖ =
        sharpDispersiveConst Q B t p * ‖φ.toLp p volume‖ := by
  let g : SchwartzC m := SchwartzMap.gaussian (V := ESp m) (b := (Real.pi : ℂ)) Real.pi_pos
  have hg_fn : ∀ y : ESp m, g y = gaussianPiInnerProduct y := fun y ↦ by
    dsimp only [g]
    rw [SchwartzMap.gaussian_apply Real.pi_pos, gaussianPiInnerProduct_apply]
    congr 1
    push_cast
    ring
  let φ : SchwartzC m := quadChirpSchwartz (-(covMatrix Q B t)⁻¹) g
  have hφ_pt : ∀ y : ESp m,
      φ y = gaussianPiInnerProduct y * quadChirp (-(covMatrix Q B t)⁻¹) y := fun y ↦ by
    dsimp only [φ]
    rw [quadChirpSchwartz_apply, hg_fn]
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt1
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpq_conj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  have hq_ne0 : p.conjExponent ≠ 0 := ENNReal.HolderConjugate.ne_zero p.conjExponent p
  have hq_top : p.conjExponent ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).mpr hp1).ne
  have hq_real : p.conjExponent.toReal = p.toReal / (p.toReal - 1) :=
    (Real.holderConjugate_iff_eq_conjExponent hp_gt1).mp (hpq_conj.toReal hp_gt1)
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  have hφ_norm : ‖φ.toLp p volume‖ =
      (∫ x : ESp m, ‖gaussianPiInnerProduct x‖ ^ p.toReal) ^ (1 / p.toReal) := by
    rw [SchwartzMap.norm_toLp' hp_ne0 hp_top, ← one_div]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hφ_pt x, norm_mul, norm_quadChirp, mul_one]
  obtain ⟨hgauss_eq, hgauss_pos⟩ :=
    rpow_integral_norm_fourier_gaussianPiInnerProduct_eq (E := ESp m) hp_gt1
  rw [finrank_euclideanSpace_fin] at hgauss_eq
  have hφ_ne : φ.toLp p volume ≠ 0 := by
    rw [← norm_pos_iff, hφ_norm]
    exact hgauss_pos
  refine ⟨φ, hφ_ne, hφ_pt, ?_⟩
  rw [schrodingerSemigroupLp_toLp_schwartz hH ht hp1.le hp2 φ, Lp.norm_def]
  have h1 : eLpNorm ((schrodingerSemigroupSchwartz Q B t φ).toLp p.conjExponent volume :
      ESp m → ℂ) p.conjExponent volume =
      eLpNorm (schrodingerSemigroup Q B t ⇑φ) p.conjExponent volume := by
    rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ p.conjExponent volume)]
    exact eLpNorm_congr_ae (.of_forall fun x ↦ schrodingerSemigroupSchwartz_apply hH ht.le φ x)
  have hrecover : (fun y : ESp m ↦ φ y * Complex.exp (Complex.I *
      ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4)) =
      (gaussianPiInnerProduct : ESp m → ℂ) := by
    ext y
    change φ y * quadChirp (covMatrix Q B t)⁻¹ y = gaussianPiInnerProduct y
    rw [hφ_pt y, mul_assoc, quadChirp_neg_mul_self, mul_one]
  rw [h1, eLpNorm_schrodingerSemigroup_eq_fourier hH ht φ, hrecover]
  change (ENNReal.ofReal (dispersiveConst Q B t p) *
    eLpNorm (𝓕 (gaussianPiInnerProduct : ESp m → ℂ)) p.conjExponent volume).toReal = _
  have hF_norm : (eLpNorm (𝓕 (gaussianPiInnerProduct : ESp m → ℂ))
      p.conjExponent volume).toReal =
      (∫ ξ : ESp m, ‖𝓕 (gaussianPiInnerProduct : ESp m → ℂ) ξ‖ ^ (p.toReal / (p.toReal - 1))) ^
        (1 / (p.toReal / (p.toReal - 1))) := by
    have h1 : eLpNorm (𝓕 (gaussianPiInnerProduct : ESp m → ℂ)) p.conjExponent volume =
        eLpNorm (g.toLp p.conjExponent volume : ESp m → ℂ) p.conjExponent volume := by
      rw [fourier_gaussianPiInnerProduct]
      refine (eLpNorm_congr_ae (.of_forall fun x ↦ (hg_fn x).symm)).trans
        (eLpNorm_congr_ae (SchwartzMap.coeFn_toLp g p.conjExponent volume).symm)
    rw [h1, ← Lp.norm_def, SchwartzMap.norm_toLp' hq_ne0 hq_top, ← one_div, ← hq_real]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_gaussianPiInnerProduct, hg_fn]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (dispersiveConst_pos hH ht p).le, hF_norm,
    hgauss_eq, ← hφ_norm, ← mul_assoc, mul_comm (dispersiveConst Q B t p),
    sharpDispersiveConst_def]

/-- **Exact Operator Norm of `schrodingerSemigroupLp`**: for every `1 ≤ p ≤ 2` (including
`p = 1` and `p = 2`) and `t > 0`,
`‖schrodingerSemigroupLp Q B t p hp1 hp2‖ = sharpDispersiveConst Q B t p`. -/
theorem opNorm_schrodingerSemigroupLp_eq {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ‖schrodingerSemigroupLp Q B t p hp1 hp2‖ = sharpDispersiveConst Q B t p := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _
    (sharpDispersiveConst_pos hH ht hp1 hp2).le
    (norm_schrodingerSemigroupLp_le hH ht hp1 hp2)) ?_
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · let g : SchwartzC m := SchwartzMap.gaussian (V := ESp m) (b := (Real.pi : ℂ)) Real.pi_pos
    have hg_fn : ∀ y : ESp m, g y = gaussianPiInnerProduct y := fun y ↦ by
      dsimp only [g]
      rw [SchwartzMap.gaussian_apply Real.pi_pos, gaussianPiInnerProduct_apply]
      congr 1; push_cast; ring
    let φ : SchwartzC m := quadChirpSchwartz (-(covMatrix Q B t)⁻¹) g
    have hφ_pt : ∀ y : ESp m,
        φ y = gaussianPiInnerProduct y * quadChirp (-(covMatrix Q B t)⁻¹) y := fun y ↦ by
      dsimp only [φ]; rw [quadChirpSchwartz_apply, hg_fn]
    have hφ_norm : ‖φ.toLp 1 volume‖ = 1 := by
      rw [SchwartzMap.norm_toLp' one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, inv_one,
        Real.rpow_one]
      have hg1 : (∫ x : ESp m, ‖gaussianPiInnerProduct x‖) = 1 := by
        simpa using rpow_integral_norm_gaussianPiInnerProduct_eq (E := ESp m) zero_lt_one
      calc ∫ x : ESp m, ‖φ x‖ ^ (1 : ℝ)
          = ∫ x : ESp m, ‖gaussianPiInnerProduct x‖ := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [hφ_pt x, norm_mul, norm_quadChirp, mul_one, Real.rpow_one]
        _ = 1 := hg1
    have h1conj : (1 : ℝ≥0∞).conjExponent = ⊤ :=
      ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
    have htop_gauss : eLpNorm (gaussianPiInnerProduct : ESp m → ℂ) ⊤ volume = 1 := by
      rw [eLpNorm_exponent_top continuous_gaussianPiInnerProduct.aestronglyMeasurable]
      have hle_top : eLpNormEssSup (gaussianPiInnerProduct : ESp m → ℂ) volume ≤ 1 :=
        (eLpNormEssSup_le_of_ae_bound (C := 1) (ae_of_all _ fun x ↦ by
          rw [gaussianPiInnerProduct_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [Real.pi_pos, sq_nonneg ‖x‖])).trans_eq ENNReal.ofReal_one
      have hge_top : 1 ≤ eLpNormEssSup (gaussianPiInnerProduct : ESp m → ℂ) volume := by
        by_contra hlt
        push Not at hlt
        let c := (eLpNormEssSup (gaussianPiInnerProduct : ESp m → ℂ) volume).toReal
        have hc_lt : c < 1 := by
          simpa only [c, ENNReal.toReal_one] using
            ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
        have hsub : {x : ESp m | c < ‖gaussianPiInnerProduct x‖} ⊆
            {x : ESp m | ¬ ‖gaussianPiInnerProduct x‖ₑ ≤
              eLpNormEssSup (gaussianPiInnerProduct : ESp m → ℂ) volume} := fun x hx hle_e ↦ by
          have hle_r := ENNReal.toReal_mono (hlt.trans ENNReal.one_lt_top).ne hle_e
          rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle_r
          exact hx.not_ge hle_r
        exact ((isOpen_lt continuous_const continuous_gaussianPiInnerProduct.norm).measure_pos
          volume ⟨0, by simpa [gaussianPiInnerProduct_apply] using hc_lt⟩).ne'
          (measure_mono_null hsub
            (ae_iff.mp (ae_le_eLpNormEssSup (f := (gaussianPiInnerProduct : ESp m → ℂ))
              (μ := volume))))
      exact le_antisymm hle_top hge_top
    have hrecover : (fun y : ESp m ↦ φ y * Complex.exp (Complex.I *
        ((star y.ofLp ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec y.ofLp : ℝ) : ℂ) / 4)) =
        (gaussianPiInnerProduct : ESp m → ℂ) := by
      ext y
      change φ y * quadChirp (covMatrix Q B t)⁻¹ y = gaussianPiInnerProduct y
      rw [hφ_pt y, mul_assoc, quadChirp_neg_mul_self, mul_one]
    have hTφ_norm : ‖schrodingerSemigroupLp Q B t 1 hp1 hp2 (φ.toLp 1 volume)‖ =
        sharpDispersiveConst Q B t 1 := by
      rw [schrodingerSemigroupLp_toLp_schwartz hH ht hp1 hp2 φ, Lp.norm_def]
      have h1 : eLpNorm ((schrodingerSemigroupSchwartz Q B t φ).toLp
          (1 : ℝ≥0∞).conjExponent volume : ESp m → ℂ) (1 : ℝ≥0∞).conjExponent volume =
          eLpNorm (schrodingerSemigroup Q B t ⇑φ) (1 : ℝ≥0∞).conjExponent volume := by
        rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ (1 : ℝ≥0∞).conjExponent volume)]
        exact eLpNorm_congr_ae (.of_forall fun x ↦ schrodingerSemigroupSchwartz_apply hH ht.le φ x)
      rw [h1, eLpNorm_schrodingerSemigroup_eq_fourier hH ht φ, hrecover,
        ← dispersiveConst_def, fourier_gaussianPiInnerProduct,
        show eLpNorm (gaussianPiInnerProduct : ESp m → ℂ) (1 : ℝ≥0∞).conjExponent volume = 1 by
          rw [h1conj, htop_gauss],
        mul_one, ENNReal.toReal_ofReal (dispersiveConst_pos hH ht 1).le,
        sharpDispersiveConst_def, ENNReal.toReal_one, babenkoBecknerConst_one, one_pow, one_mul]
    have hle := ContinuousLinearMap.le_opNorm
      (schrodingerSemigroupLp Q B t 1 hp1 hp2) (φ.toLp 1 volume)
    rwa [hTφ_norm, hφ_norm, mul_one] at hle
  · obtain ⟨φ, hφ_ne, _, hφ_eq⟩ := schrodingerSemigroupLp_gaussian_sharp_eq hH ht hp1_lt hp2
    have hle := ContinuousLinearMap.le_opNorm
      (schrodingerSemigroupLp Q B t p hp1 hp2) (φ.toLp p volume)
    rw [hφ_eq] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hφ_ne)

/-- Bridge at `p = 2`: `schrodingerSemigroupLp Q B t 2 one_le_two le_rfl f` agrees almost
everywhere with `schrodingerSemigroupL2 Q B t f` for all `f ∈ L²(ℝ^m, ℂ)`. -/
theorem schrodingerSemigroupLp_two_eq_schrodingerSemigroupL2 {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hH : HormanderCondition Q B)
    {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (schrodingerSemigroupLp Q B t 2 one_le_two le_rfl f : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
      (schrodingerSemigroupL2 Q B t f : EuclideanSpace ℝ (Fin m) → ℂ) := by
  have h2conj : (2 : ℝ≥0∞).conjExponent = 2 := by
    rw [ENNReal.conjExponent, ← one_add_one_eq_two,
      ENNReal.add_sub_cancel_right ENNReal.one_ne_top, inv_one]
  have hmem (u : Lp ℂ 2 (volume : Measure (ESp m))) :
      MemLp (u : ESp m → ℂ) (2 : ℝ≥0∞).conjExponent volume := by
    rw [h2conj]
    exact Lp.memLp u
  let e2 : Lp ℂ 2 (volume : Measure (ESp m)) →L[ℂ]
      Lp ℂ (2 : ℝ≥0∞).conjExponent (volume : Measure (ESp m)) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ (hmem u).toLp (u : ESp m → ℂ)
        map_add' := fun u v ↦ Lp.ext <| by
          filter_upwards [(hmem (u + v)).coeFn_toLp,
            Lp.coeFn_add ((hmem u).toLp (u : ESp m → ℂ)) ((hmem v).toLp (v : ESp m → ℂ)),
            (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, Lp.coeFn_add u v] with x ha hb hc hd he
          rw [ha, hb, he, Pi.add_apply, Pi.add_apply, hc, hd]
        map_smul' := fun c u ↦ Lp.ext <| by
          filter_upwards [(hmem (c • u)).coeFn_toLp,
            Lp.coeFn_smul c ((hmem u).toLp (u : ESp m → ℂ)),
            (hmem u).coeFn_toLp, Lp.coeFn_smul c u] with x ha hb hc hd
          rw [RingHom.id_apply, ha, hb, hd, Pi.smul_apply, Pi.smul_apply, hc] }
      1 fun u ↦ by
        change ‖(hmem u).toLp (u : ESp m → ℂ)‖ ≤ 1 * ‖u‖
        rw [one_mul, Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (hmem u).coeFn_toLp, h2conj]
  have e2_apply (u : Lp ℂ 2 (volume : Measure (ESp m))) :
      e2 u = (hmem u).toLp (u : ESp m → ℂ) := rfl
  have heq : e2 ∘L schrodingerSemigroupL2 Q B t =
      schrodingerSemigroupLp Q B t 2 one_le_two le_rfl :=
    schrodingerSemigroupLp_unique hH ht one_le_two le_rfl
      (e2 ∘L schrodingerSemigroupL2 Q B t) fun φ ↦ by
        rw [ContinuousLinearMap.comp_apply]
        have hL2 : schrodingerSemigroupL2 Q B t (φ.toLp 2 volume) =
            (schrodingerSemigroupSchwartz Q B t φ).toLp 2 volume := by
          simpa only [SchwartzMap.toLpCLM_apply] using
            schrodingerSemigroupL2_toLp_schwartz Q B t φ
        rw [hL2, e2_apply]
        refine Lp.ext ?_
        filter_upwards [(hmem ((schrodingerSemigroupSchwartz Q B t φ).toLp 2 volume)).coeFn_toLp,
          SchwartzMap.coeFn_toLp (schrodingerSemigroupSchwartz Q B t φ) 2 volume,
          SchwartzMap.coeFn_toLp (schrodingerSemigroupSchwartz Q B t φ)
            (2 : ℝ≥0∞).conjExponent volume] with x ha hb hc
        rw [ha, hb, hc]
  have hfeq : schrodingerSemigroupLp Q B t 2 one_le_two le_rfl f =
      e2 (schrodingerSemigroupL2 Q B t f) := by
    rw [← heq, ContinuousLinearMap.comp_apply]
  rw [hfeq]
  exact (hmem (schrodingerSemigroupL2 Q B t f)).coeFn_toLp

end SharpDispersiveLpExtension

section Section1Applications

/-- **Section 1 Degenerate Kolmogorov Dispersive Estimate (`\eqref{KS}`)**: for the degenerate
Kolmogorov Schrödinger operator in `ℝ^{2n}` (`m = n + n`, `\eqref{Skol}`), `t > 0`, and
`1 ≤ p ≤ 2`, the dispersive decay rate is `t^{-2m(1/2 - 1/p')}` (twice as fast as free
Schrödinger). -/
theorem norm_schrodingerSemigroupLp_kolmogorov_le (n : ℕ) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    ‖schrodingerSemigroupLp (kolmogorovQ n) (kolmogorovB n) t p hp1 hp2 f‖ ≤
      babenkoBecknerConst p.toReal ^ (n + n) *
        (4 * Real.pi) ^ (-((n + n : ℕ) : ℝ) / 2 + ((n + n : ℕ) : ℝ) * p.conjExponent⁻¹.toReal) *
        12 ^ ((n : ℝ) * (1 / 2 - p.conjExponent⁻¹.toReal)) /
        t ^ (2 * ((n + n : ℕ) : ℝ) * (1 / 2 - p.conjExponent⁻¹.toReal)) * ‖f‖ := by
  have hH := hormanderCondition_kolmogorov n
  refine (norm_schrodingerSemigroupLp_le hH ht hp1 hp2 f).trans_eq ?_
  congr 1
  rw [sharpDispersiveConst_def, dispersiveConst_def, trace_kolmogorovB, neg_zero, zero_mul,
    zero_mul, Real.exp_zero, mul_one, det_covMatrix_kolmogorov]
  have hbase_nonneg : 0 ≤ t ^ 4 / 12 := by positivity
  rw [← Real.rpow_natCast (t ^ 4 / 12) n, ← Real.rpow_mul hbase_nonneg,
    Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 4,
    ← Real.rpow_mul ht.le]
  have hexp : ((4 : ℕ) : ℝ) * ((n : ℝ) * (1 / 2 - p.conjExponent⁻¹.toReal)) =
      2 * ((n + n : ℕ) : ℝ) * (1 / 2 - p.conjExponent⁻¹.toReal) := by
    push_cast
    ring
  rw [hexp, div_div_eq_mul_div]
  ring

/-- **Section 1 Ornstein–Uhlenbeck Dispersive Estimate (`\eqref{feOU}`)**: for `Q = I_m` and
`B = -I_m` (`\eqref{OU}`), `t > 0`, and `1 ≤ p ≤ 2`,
`‖𝒯(t) f‖_{L^{p'}} ≤ C(m, p) e^{(m / p') t} (1 - e^{-2t})^{-m (1/2 - 1/p')} ‖f‖_{L^p}`. -/
theorem norm_schrodingerSemigroupLp_ornsteinUhlenbeck_le (m : ℕ) {t : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖schrodingerSemigroupLp (1 : Matrix (Fin m) (Fin m) ℝ) (-1) t p hp1 hp2 f‖ ≤
      babenkoBecknerConst p.toReal ^ m *
        (4 * Real.pi) ^ (-(m : ℝ) / 2 + (m : ℝ) * p.conjExponent⁻¹.toReal) *
        2 ^ ((m : ℝ) * (1 / 2 - p.conjExponent⁻¹.toReal)) *
        (Real.exp ((m : ℝ) * p.conjExponent⁻¹.toReal * t) /
          (1 - Real.exp (-2 * t)) ^ ((m : ℝ) * (1 / 2 - p.conjExponent⁻¹.toReal))) * ‖f‖ := by
  have hH := hormanderCondition_ornsteinUhlenbeck m
  refine (norm_schrodingerSemigroupLp_le hH ht hp1 hp2 f).trans_eq ?_
  congr 1
  rw [sharpDispersiveConst_def, dispersiveConst_def, trace_neg_one, neg_neg,
    det_covMatrix_ornsteinUhlenbeck]
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub_nonneg : 0 ≤ 1 - Real.exp (-2 * t) := by linarith
  have hbase_nonneg : 0 ≤ (1 - Real.exp (-2 * t)) / 2 := by linarith
  rw [← Real.rpow_natCast ((1 - Real.exp (-2 * t)) / 2) m, ← Real.rpow_mul hbase_nonneg,
    Real.div_rpow hsub_nonneg (by positivity), div_div_eq_mul_div]
  ring

end Section1Applications

end Papers.arxiv_2406_04441
