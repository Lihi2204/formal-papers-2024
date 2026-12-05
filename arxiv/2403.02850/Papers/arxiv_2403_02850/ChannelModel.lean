module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Papers.arxiv_2403_02850.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Complex AWGN Channel Model, Bit-Error Probability, and Bit-LLR Measures

This module formalizes Sections II-A and II-B (including Eqs. (1)–(3) and Appendix A Eqs. (25)–(28))
from De Boni Rovella et al. (`arXiv:2403.02850v1`) inside `namespace Papers.«arxiv-2403.02850»`,
grounded on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Complex AWGN model (Eq. (1))**: `complexGaussianPDF` defined via
   `TauCeti.Probability.properComplexGaussianPDFReal`, bridging
   `InformationTheory.complexGaussian1D` and `InformationTheory.complexAWGNKernel` via
   `withDensity`, plus vector AWGN shift invariance (`awgnVector_eq_add_noise`) and product PDF
   factorization (`awgnVectorPDF_eq_prod`).
2. **Bit-Error Probability (Eq. (2))**: `bitErrorProb` on probability spaces `(Ω, μ)`.
3. **Position-specific channel & Bit-LLR (Eq. (3), Eqs. (25)–(28))**: `posChannelMeasure`,
   `posChannelPDF`, `bitLLR` bridged to `MeasureTheory.llr` (`bitLLR_eq_llr`), plus `minSqDist`,
   `maxChannelPDF`, `approxBitLLR`, `exactDecisionRegion`, and `approxDecisionRegion`.

## Main declarations

- `Papers.«arxiv-2403.02850».complexGaussianPDF`,
  `Papers.«arxiv-2403.02850».complexGaussian1D_eq_withDensity`,
  `Papers.«arxiv-2403.02850».awgnVector_eq_add_noise`,
  `Papers.«arxiv-2403.02850».awgnVectorPDF_eq_prod`
- `Papers.«arxiv-2403.02850».bitErrorProb`
- `Papers.«arxiv-2403.02850».posChannelPDF`, `Papers.«arxiv-2403.02850».posChannelMeasure`
- `Papers.«arxiv-2403.02850».bitLLR`, `Papers.«arxiv-2403.02850».bitLLR_eq_llr`
- `Papers.«arxiv-2403.02850».minSqDist`, `Papers.«arxiv-2403.02850».maxChannelPDF`,
  `Papers.«arxiv-2403.02850».approxBitLLR`, `Papers.«arxiv-2403.02850».exactDecisionRegion`,
  `Papers.«arxiv-2403.02850».approxDecisionRegion`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section II-A (`\label{sec:system_model}`), Eqs. (1)–(2): `complexGaussianPDF`,
  `awgnVector_eq_add_noise`, `awgnVectorPDF_eq_prod`, `bitErrorProb`.
- Section II-B (`\label{sec:preliminary}`), Eq. (3) & Appendix A Eqs. (25)–(28):
  `posChannelMeasure`, `posChannelPDF`, `bitLLR`, `bitLLR_eq_llr`, `approxBitLLR`,
  `log_maxChannelPDF_sub_eq_approxBitLLR`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal ComplexOrder Matrix

namespace Papers.arxiv_2403_02850

/-! ### 1. Complex AWGN Channel Model on Canonical `TauCeti` & `PaperLib` Carriers -/

section ComplexAWGN

/-- Circularly symmetric complex AWGN transition probability density $P_{Y|X}(y|x)$ with noise
variance $\sigma^2$, defined directly as the 1D specialization of
`TauCeti.Probability.properComplexGaussianPDFReal` (returning `0` when $\sigma^2 \le 0$). -/
noncomputable def complexGaussianPDF (σSq : ℝ) (x y : ℂ) : ℝ :=
  TauCeti.Probability.properComplexGaussianPDFReal
    (fun _ : Unit ↦ x) (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)) (fun _ : Unit ↦ y)

private lemma unitCov_eq_diagonal (σSq : ℝ) :
    (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)) = Matrix.diagonal (fun _ : Unit ↦ (σSq : ℂ)) := by
  ext i j; simp

private lemma unitCov_posDef_iff (σSq : ℝ) :
    (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)).PosDef ↔ 0 < σSq := by
  rw [unitCov_eq_diagonal, Matrix.posDef_diagonal_iff]
  simp [Complex.pos_iff]

/-- For $\sigma^2 > 0$, `complexGaussianPDF` equals $\frac{1}{\pi\sigma^2}
\exp(-\|y - x\|^2 / \sigma^2)$. -/
theorem complexGaussianPDF_of_pos {σSq : ℝ} (hσ : 0 < σSq) (x y : ℂ) :
    complexGaussianPDF σSq x y = (1 / (Real.pi * σSq)) * Real.exp (- ‖y - x‖ ^ 2 / σSq) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)
  have hC : C.PosDef := (unitCov_posDef_iff σSq).mpr hσ
  rw [complexGaussianPDF, TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC]
  have hmat : C = Matrix.diagonal (fun _ : Unit ↦ (σSq : ℂ)) := unitCov_eq_diagonal σSq
  have hdet : C.det.re = σSq := by
    rw [hmat, Matrix.det_diagonal]; simp
  have hinv : C⁻¹ = Matrix.diagonal (fun _ : Unit ↦ (σSq : ℂ)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hmat, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Complex.ofReal_ne_zero.mpr hσ.ne']
  have hquad : (star ((fun _ : Unit ↦ y) - fun _ : Unit ↦ x) ⬝ᵥ
      (C⁻¹ *ᵥ ((fun _ : Unit ↦ y) - fun _ : Unit ↦ x))).re = ‖y - x‖ ^ 2 / σSq := by
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_unique, Pi.star_apply,
      Complex.star_def]
    have hconj : starRingEnd ℂ (y - x) * (y - x) = ((‖y - x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hmul : starRingEnd ℂ (y - x) * ((σSq : ℂ)⁻¹ * (y - x)) =
        (((‖y - x‖ ^ 2 / σSq : ℝ) : ℂ)) := by
      rw [mul_comm (σSq : ℂ)⁻¹, ← mul_assoc, hconj, ← div_eq_mul_inv, Complex.ofReal_div]
    change (starRingEnd ℂ (y - x) * ((σSq : ℂ)⁻¹ * (y - x))).re = _
    rw [hmul, Complex.ofReal_re]
  rw [hdet, hquad, Fintype.card_unit, pow_one, div_eq_mul_inv, mul_comm, one_div]
  congr 2; ring

/-- For $\sigma^2 \le 0$, `complexGaussianPDF` vanishes. -/
@[simp]
theorem complexGaussianPDF_of_nonpos {σSq : ℝ} (hσ : σSq ≤ 0) (x y : ℂ) :
    complexGaussianPDF σSq x y = 0 := by
  have hC : ¬ (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)).PosDef := by
    rw [unitCov_posDef_iff]; linarith
  exact TauCeti.Probability.properComplexGaussianPDFReal_of_not_posDef _ _ hC

theorem complexGaussianPDF_pos {σSq : ℝ} (hσ : 0 < σSq) (x y : ℂ) :
    0 < complexGaussianPDF σSq x y := by rw [complexGaussianPDF_of_pos hσ]; positivity

theorem complexGaussianPDF_nonneg (σSq : ℝ) (x y : ℂ) : 0 ≤ complexGaussianPDF σSq x y :=
  TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _

@[fun_prop]
theorem measurable_complexGaussianPDF (σSq : ℝ) (x : ℂ) :
    Measurable (complexGaussianPDF σSq x) := by
  have h : complexGaussianPDF σSq x =
      (TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ x) (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ))) ∘
        (fun (y : ℂ) (_ : Unit) ↦ y) := rfl
  rw [h]
  exact (TauCeti.Probability.measurable_properComplexGaussianPDFReal _ _).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_id)

theorem complexGaussianPDF_of_norm_sub_eq (σSq : ℝ) {x₁ y₁ x₂ y₂ : ℂ}
    (h : ‖y₁ - x₁‖ = ‖y₂ - x₂‖) :
    complexGaussianPDF σSq x₁ y₁ = complexGaussianPDF σSq x₂ y₂ := by
  by_cases hσ : 0 < σSq
  · simp only [complexGaussianPDF_of_pos hσ, h]
  · simp only [complexGaussianPDF_of_nonpos (not_lt.mp hσ)]

theorem complexGaussianPDF_symm (σSq : ℝ) (x y : ℂ) :
    complexGaussianPDF σSq x y = complexGaussianPDF σSq y x :=
  complexGaussianPDF_of_norm_sub_eq σSq (norm_sub_rev y x)

@[simp, grind =]
theorem complexGaussianPDF_conj (σSq : ℝ) (x y : ℂ) :
    complexGaussianPDF σSq (starRingEnd ℂ x) (starRingEnd ℂ y) = complexGaussianPDF σSq x y :=
  complexGaussianPDF_of_norm_sub_eq σSq (by rw [← map_sub, Complex.norm_conj])

@[simp, grind =]
theorem complexGaussianPDF_neg (σSq : ℝ) (x y : ℂ) :
    complexGaussianPDF σSq (-x) (-y) = complexGaussianPDF σSq x y := by
  apply complexGaussianPDF_of_norm_sub_eq
  have hsub : -y - -x = -(y - x) := by ring
  rw [hsub, norm_neg]

theorem complexGaussianPDF_mul_unit (σSq : ℝ) (x y : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    complexGaussianPDF σSq (x * u) (y * u) = complexGaussianPDF σSq x y :=
  complexGaussianPDF_of_norm_sub_eq σSq (by rw [← sub_mul, norm_mul, hu, mul_one])

@[simp, grind =]
theorem complexGaussianPDF_mul_cexp (σSq : ℝ) (x y : ℂ) (φ : ℝ) :
    complexGaussianPDF σSq (x * Complex.exp (φ * Complex.I)) (y * Complex.exp (φ * Complex.I)) =
      complexGaussianPDF σSq x y :=
  complexGaussianPDF_mul_unit σSq x y (Complex.norm_exp_ofReal_mul_I φ)

@[simp, grind =]
theorem complexGaussianPDF_mul_I (σSq : ℝ) (x y : ℂ) :
    complexGaussianPDF σSq (x * Complex.I) (y * Complex.I) = complexGaussianPDF σSq x y :=
  complexGaussianPDF_mul_unit σSq x y Complex.norm_I

/-- For $\sigma^2 > 0$, `InformationTheory.complexGaussian1D x σSq` has Radon–Nikodym density
`ENNReal.ofReal (complexGaussianPDF σSq x y)` with respect to planar Lebesgue measure on `ℂ`. -/
theorem complexGaussian1D_eq_withDensity {σSq : ℝ} (hσ : 0 < σSq) (x : ℂ) :
    InformationTheory.complexGaussian1D x σSq =
      volume.withDensity (fun y ↦ ENNReal.ofReal (complexGaussianPDF σSq x y)) := by
  have hC : (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)).PosDef := (unitCov_posDef_iff σSq).mpr hσ
  rw [InformationTheory.complexGaussian1D_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  have he_mp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique Unit ℂ
  have he_coe : (e : (Unit → ℂ) → ℂ) = (· ()) := rfl
  rw [← he_coe, MeasurableEquiv.map_withDensity, he_mp.map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [complexGaussianPDF, TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  congr 2

/-- For $\sigma^2 > 0$, `complexGaussianPDF σSq x` integrates to `1` over `ℂ`. -/
theorem integral_complexGaussianPDF_eq_one {σSq : ℝ} (hσ : 0 < σSq) (x : ℂ) :
    ∫ y : ℂ, complexGaussianPDF σSq x y = 1 := by
  have hC : (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)).PosDef := (unitCov_posDef_iff σSq).mpr hσ
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  have he_mp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique Unit ℂ
  have h1 := TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one (fun _ : Unit ↦ x) hC
  have hfn : (fun y : ℂ ↦ TauCeti.Probability.properComplexGaussianPDFReal
      (fun _ : Unit ↦ x) (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)) (e.symm y)) =
      complexGaussianPDF σSq x := by
    ext y
    simp only [complexGaussianPDF]
    congr 1
  rw [← he_mp.symm.integral_comp', hfn] at h1
  exact h1

/-- For any $\sigma^2 \in \mathbb{R}$, `complexGaussianPDF σSq x` is Lebesgue integrable on `ℂ`. -/
theorem integrable_complexGaussianPDF (σSq : ℝ) (x : ℂ) :
    Integrable (complexGaussianPDF σSq x) := by
  by_cases hσ : 0 < σSq
  · apply Integrable.of_integral_ne_zero
    rw [integral_complexGaussianPDF_eq_one hσ x]
    exact one_ne_zero
  · have hz : complexGaussianPDF σSq x = 0 := funext fun y ↦ complexGaussianPDF_of_nonpos
      (not_lt.mp hσ) x y
    rw [hz]
    exact integrable_zero _ _ _

/-- For $\sigma^2 > 0$ and any measurable set $s \subset \mathbb{C}$, the probability assigned by
`InformationTheory.complexGaussian1D x σSq` equals the set integral of `complexGaussianPDF`. -/
theorem complexGaussian1D_real_apply {σSq : ℝ} (hσ : 0 < σSq) (x : ℂ) {s : Set ℂ}
    (hs : MeasurableSet s) :
    (InformationTheory.complexGaussian1D x σSq).real s = ∫ y in s, complexGaussianPDF σSq x y := by
  rw [complexGaussian1D_eq_withDensity hσ x, Measure.real, withDensity_apply _ hs]
  rw [← integral_toReal ((measurable_complexGaussianPDF σSq x).ennreal_ofReal.aemeasurable.restrict)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hs fun y _ ↦ ENNReal.toReal_ofReal (complexGaussianPDF_nonneg σSq x y)

/-- Evaluating `InformationTheory.complexAWGNKernel 1 σSq` at `x` yields `complexGaussian1D x σSq`.
-/
theorem complexAWGNKernel_one_apply (σSq : ℝ) (x : ℂ) :
    InformationTheory.complexAWGNKernel 1 σSq x = InformationTheory.complexGaussian1D x σSq := by
  simp

/-- Vector AWGN channel law: adding i.i.d. complex Gaussian noise
$\boldsymbol{W} \sim \mathcal{CN}(\boldsymbol{0}, \sigma^2 \mathrm{I}_{n'})$ to a symbol vector
$\boldsymbol{X} \in \mathbb{C}^{n'}$ produces $\boldsymbol{Y} \sim \mathcal{CN}(\boldsymbol{X},
\sigma^2 \mathrm{I}_{n'})$. -/
theorem awgnVector_eq_add_noise {n' : ℕ} (X : Fin n' → ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (TauCeti.Probability.properComplexGaussianMeasure 0
        ((σSq : ℂ) • (1 : Matrix (Fin n') (Fin n') ℂ))).map (fun w ↦ X + w) =
      TauCeti.Probability.properComplexGaussianMeasure X
        ((σSq : ℂ) • (1 : Matrix (Fin n') (Fin n') ℂ)) := by
  let C : Matrix (Fin n') (Fin n') ℂ := (σSq : ℂ) • (1 : Matrix (Fin n') (Fin n') ℂ)
  have hdiag : C = Matrix.diagonal (fun _ : Fin n' ↦ (σSq : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [C, h]
  have hC : C.PosSemidef := by
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    exact fun _ ↦ Complex.nonneg_iff.mpr ⟨hσ, rfl⟩
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (m := 0) hC
    (1 : Matrix (Fin n') (Fin n') ℂ) X
  simpa [C, add_comm] using haff

/-- For $\sigma^2 > 0$, the joint PDF of $\boldsymbol{Y} \sim \mathcal{CN}(\boldsymbol{X},
\sigma^2 \mathrm{I}_{n'})$ factorizes across the $n'$ complex symbols as
$\prod_{i=1}^{n'} P_{Y|X}(Y_i | X_i)$. -/
theorem awgnVectorPDF_eq_prod {n' : ℕ} (X Y : Fin n' → ℂ) {σSq : ℝ} (hσ : 0 < σSq) :
    TauCeti.Probability.properComplexGaussianPDFReal X
        ((σSq : ℂ) • (1 : Matrix (Fin n') (Fin n') ℂ)) Y =
      ∏ i : Fin n', complexGaussianPDF σSq (X i) (Y i) := by
  let C : Matrix (Fin n') (Fin n') ℂ := (σSq : ℂ) • (1 : Matrix (Fin n') (Fin n') ℂ)
  have hdiag : C = Matrix.diagonal (fun _ : Fin n' ↦ (σSq : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [C, h]
  have hC : C.PosDef := by
    rw [hdiag, Matrix.posDef_diagonal_iff]
    exact fun _ ↦ Complex.pos_iff.mpr ⟨hσ, rfl⟩
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef X Y hC]
  have hdet : C.det.re = σSq ^ n' := by
    rw [hdiag, Matrix.det_diagonal]; simp [← Complex.ofReal_pow]
  have hinv : C⁻¹ = Matrix.diagonal (fun _ : Fin n' ↦ (σSq : ℂ)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Complex.ofReal_ne_zero.mpr hσ.ne']
  have hquad : (star (Y - X) ⬝ᵥ C⁻¹ *ᵥ (Y - X)).re = ∑ i : Fin n', ‖Y i - X i‖ ^ 2 / σSq := by
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, Pi.sub_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : starRingEnd ℂ (Y i - X i) * (Y i - X i) = ((‖Y i - X i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hmul : starRingEnd ℂ (Y i - X i) * ((σSq : ℂ)⁻¹ * (Y i - X i)) =
        (((‖Y i - X i‖ ^ 2 / σSq : ℝ) : ℂ)) := by
      rw [mul_comm (σSq : ℂ)⁻¹, ← mul_assoc, hconj, ← div_eq_mul_inv, Complex.ofReal_div]
    rw [hmul, Complex.ofReal_re]
  simp only [complexGaussianPDF_of_pos hσ, Fintype.card_fin, hdet, hquad, ← Finset.sum_neg_distrib,
    Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, one_div, mul_inv,
    neg_div]
  ring

end ComplexAWGN

/-! ### 2. Bit-Error Probability (BEP, Eq. (2)) -/

section BitErrorProb

variable {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}

/-- The Bit-Error Probability (BEP)
$P_e(g) = \frac{1}{k} \sum_{i=1}^k \mathbb{P}(\hat{U}_i \neq U_i)$
of a block decoder $g : \mathbb{R}^n \to (\mathbb{Z}/2\mathbb{Z})^k$. -/
noncomputable def bitErrorProb (μ : Measure Ω) (U : Ω → Fin k → ZMod 2)
    (L : Ω → Fin n → ℝ) (g : (Fin n → ℝ) → (Fin k → ZMod 2)) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, μ.real {ω | g (L ω) i ≠ U ω i}

@[simp, grind =]
theorem bitErrorProb_def (μ : Measure Ω) (U : Ω → Fin k → ZMod 2)
    (L : Ω → Fin n → ℝ) (g : (Fin n → ℝ) → (Fin k → ZMod 2)) :
    bitErrorProb μ U L g = (1 / (k : ℝ)) * ∑ i : Fin k, μ.real {ω | g (L ω) i ≠ U ω i} := rfl

theorem bitErrorProb_nonneg (μ : Measure Ω) (U : Ω → Fin k → ZMod 2)
    (L : Ω → Fin n → ℝ) (g : (Fin n → ℝ) → (Fin k → ZMod 2)) :
    0 ≤ bitErrorProb μ U L g := by
  rw [bitErrorProb_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

theorem bitErrorProb_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → Fin k → ZMod 2) (L : Ω → Fin n → ℝ) (g : (Fin n → ℝ) → (Fin k → ZMod 2)) :
    bitErrorProb μ U L g ≤ 1 := by
  rw [bitErrorProb_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hsum : (∑ i : Fin k, μ.real {ω | g (L ω) i ≠ U ω i}) ≤ ∑ _i : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    calc
      (1 / (k : ℝ)) * ∑ i : Fin k, μ.real {ω | g (L ω) i ≠ U ω i}
        ≤ (1 / (k : ℝ)) * ∑ _i : Fin k, (1 : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by simp [hk_pos.ne']

theorem bitErrorProb_eq_zero_of_eq (μ : Measure Ω) (U : Ω → Fin k → ZMod 2)
    (L : Ω → Fin n → ℝ) (g : (Fin n → ℝ) → (Fin k → ZMod 2)) (h : ∀ ω, g (L ω) = U ω) :
    bitErrorProb μ U L g = 0 := by
  rw [bitErrorProb_def]
  have hemp : ∀ i : Fin k, {ω | g (L ω) i ≠ U ω i} = ∅ := fun i ↦ by ext ω; simp [h ω]
  simp [hemp]

end BitErrorProb

/-! ### 3. Position-Specific Channel Measure, Exact Bit-LLR via `llr`, and Max-Log LLR -/

section BitLLR

variable {m : ℕ}

/-- Position-specific conditional channel density $P^s_{Y|C}(y|c)$. -/
noncomputable def posChannelPDF (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) (y : ℂ) : ℝ :=
  (1 / ((C.subconstellation s c).card : ℝ)) *
    ∑ x ∈ C.subconstellation s c, complexGaussianPDF σSq x y

@[simp, grind =]
theorem posChannelPDF_def (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) (y : ℂ) :
    posChannelPDF C σSq s c y =
      (1 / ((C.subconstellation s c).card : ℝ)) *
        ∑ x ∈ C.subconstellation s c, complexGaussianPDF σSq x y := rfl

theorem posChannelPDF_nonneg (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) (y : ℂ) :
    0 ≤ posChannelPDF C σSq s c y := by
  rw [posChannelPDF_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ ↦ complexGaussianPDF_nonneg σSq x y)

theorem sum_subconstellation_complexGaussianPDF_pos (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) (c : ZMod 2) (y : ℂ) :
    0 < ∑ x ∈ C.subconstellation s c, complexGaussianPDF σSq x y :=
  Finset.sum_pos (fun x _ ↦ complexGaussianPDF_pos hσ x y) (subconstellation_nonempty C s c)

theorem posChannelPDF_pos (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin m) (c : ZMod 2) (y : ℂ) :
    0 < posChannelPDF C σSq s c y := by
  rw [posChannelPDF_def]
  have hcard : (0 : ℝ) < ((C.subconstellation s c).card : ℝ) :=
    Nat.cast_pos.mpr (card_subconstellation_pos C s c)
  exact mul_pos (div_pos one_pos hcard) (sum_subconstellation_complexGaussianPDF_pos C hσ s c y)

@[fun_prop]
theorem measurable_posChannelPDF (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) :
    Measurable (posChannelPDF C σSq s c) := by
  unfold posChannelPDF
  exact (Finset.measurable_sum _ fun x _ ↦ measurable_complexGaussianPDF σSq x).const_mul _

private lemma integrable_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ x ∈ S, Integrable (f x) ν) :
    Integrable (fun y ↦ ∑ x ∈ S, f x y) ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun y ↦ ∑ x ∈ insert a t, f x y) = f a + fun y ↦ ∑ x ∈ t, f x y := by
      ext y; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma integral_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ x ∈ S, Integrable (f x) ν) :
    (∫ y, ∑ x ∈ S, f x y ∂ν) = ∑ x ∈ S, ∫ y, f x y ∂ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsum : (fun y ↦ ∑ x ∈ insert a t, f x y) = fun y ↦ f a y + ∑ x ∈ t, f x y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_fun t fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx), Finset.sum_insert ha]

theorem integrable_posChannelPDF (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) :
    Integrable (posChannelPDF C σSq s c) := by
  unfold posChannelPDF
  exact (integrable_finset_sum_fun _ fun x _ ↦ integrable_complexGaussianPDF σSq x).const_mul _

theorem integral_posChannelPDF_eq_one (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin m) (c : ZMod 2) :
    ∫ y : ℂ, posChannelPDF C σSq s c y = 1 := by
  have heq : posChannelPDF C σSq s c =
      fun y ↦ (1 / ((C.subconstellation s c).card : ℝ)) *
        ∑ x ∈ C.subconstellation s c, complexGaussianPDF σSq x y := rfl
  rw [heq, integral_const_mul,
    integral_finset_sum_fun _ fun x _ ↦ integrable_complexGaussianPDF σSq x]
  simp only [integral_complexGaussianPDF_eq_one hσ, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (card_subconstellation_pos C s c).ne')

/-- Position-specific conditional channel probability measure $P^s_{Y|C}(\cdot|c)$ on `ℂ`. -/
noncomputable def posChannelMeasure (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) : Measure ℂ :=
  ((C.subconstellation s c).card : ℝ≥0∞)⁻¹ •
    Measure.sum (fun x : C.subconstellation s c ↦ InformationTheory.complexGaussian1D x.1 σSq)

theorem posChannelMeasure_def (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) :
    posChannelMeasure C σSq s c =
      ((C.subconstellation s c).card : ℝ≥0∞)⁻¹ •
        Measure.sum (fun x : C.subconstellation s c ↦
          InformationTheory.complexGaussian1D x.1 σSq) := rfl

private lemma withDensity_finset_sum {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    (S : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ x, Measurable (f x)) :
    ν.withDensity (fun y ↦ ∑ x ∈ S, f x y) = ∑ x ∈ S, ν.withDensity (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ← ih]
    exact withDensity_add_left (hf a) (fun y ↦ ∑ x ∈ s, f x y)

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ x ∈ S, μ x) A = ∑ x ∈ S, μ x A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma measure_sum_fintype_eq_finset_sum {α : Type*} [MeasurableSpace α]
    (S : Finset ℂ) (μ : ℂ → Measure α) :
    Measure.sum (fun x : S ↦ μ x.1) = ∑ x ∈ S, μ x := by
  classical
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_fintype, measure_finset_sum_apply S μ A]
  exact Finset.sum_coe_sort S (fun x ↦ μ x A)

/-- Every `posChannelMeasure C σSq s c` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_posChannelMeasure (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (c : ZMod 2) :
    IsProbabilityMeasure (posChannelMeasure C σSq s c) where
  measure_univ := by
    rw [posChannelMeasure, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (card_subconstellation_pos C s c).ne')
      (ENNReal.natCast_ne_top _)

/-- For $\sigma^2 > 0$, `posChannelMeasure C σSq s c` has density `posChannelPDF C σSq s c`. -/
theorem posChannelMeasure_eq_withDensity (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin m) (c : ZMod 2) :
    posChannelMeasure C σSq s c =
      volume.withDensity (fun y ↦ ENNReal.ofReal (posChannelPDF C σSq s c y)) := by
  rw [posChannelMeasure,
    measure_sum_fintype_eq_finset_sum (C.subconstellation s c)
      (fun x ↦ InformationTheory.complexGaussian1D x σSq)]
  have hsum : (∑ x ∈ C.subconstellation s c, InformationTheory.complexGaussian1D x σSq) =
      volume.withDensity (fun y ↦
        ∑ x ∈ C.subconstellation s c, ENNReal.ofReal (complexGaussianPDF σSq x y)) := by
    rw [withDensity_finset_sum _ _ (fun x ↦ (measurable_complexGaussianPDF σSq x).ennreal_ofReal)]
    exact Finset.sum_congr rfl fun x _ ↦ complexGaussian1D_eq_withDensity hσ x
  have hmeas : Measurable (fun y ↦
      ∑ x ∈ C.subconstellation s c, ENNReal.ofReal (complexGaussianPDF σSq x y)) :=
    Finset.measurable_sum _ fun x _ ↦ (measurable_complexGaussianPDF σSq x).ennreal_ofReal
  rw [hsum, ← withDensity_smul _ hmeas]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, posChannelPDF_def, one_div]
  have hnonneg : ∀ x ∈ C.subconstellation s c, 0 ≤ complexGaussianPDF σSq x y :=
    fun x _ ↦ complexGaussianPDF_nonneg σSq x y
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr
      (card_subconstellation_pos C s c)),
    ENNReal.ofReal_sum_of_nonneg hnonneg]

/-- Exact bit-LLR function $f^s(y) \triangleq \log(P^s_{Y|C}(y|0)) - \log(P^s_{Y|C}(y|1))$. -/
noncomputable def bitLLR (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m) (y : ℂ) : ℝ :=
  Real.log (posChannelPDF C σSq s 0 y) - Real.log (posChannelPDF C σSq s 1 y)

@[simp, grind =]
theorem bitLLR_def (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m) (y : ℂ) :
    bitLLR C σSq s y =
      Real.log (posChannelPDF C σSq s 0 y) - Real.log (posChannelPDF C σSq s 1 y) := rfl

@[fun_prop]
theorem measurable_bitLLR (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m) :
    Measurable (bitLLR C σSq s) :=
  (measurable_posChannelPDF C σSq s 0).log.sub (measurable_posChannelPDF C σSq s 1).log

theorem bitLLR_eq_log_sum_sub_log_sum (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin m) (y : ℂ) :
    bitLLR C σSq s y =
      Real.log (∑ x ∈ C.subconstellation s 0, complexGaussianPDF σSq x y) -
        Real.log (∑ x ∈ C.subconstellation s 1, complexGaussianPDF σSq x y) := by
  rw [bitLLR_def, posChannelPDF_def, posChannelPDF_def]
  have hc0 : (0 : ℝ) < ((C.subconstellation s 0).card : ℝ) :=
    Nat.cast_pos.mpr (card_subconstellation_pos C s 0)
  have hc1 : (0 : ℝ) < ((C.subconstellation s 1).card : ℝ) :=
    Nat.cast_pos.mpr (card_subconstellation_pos C s 1)
  have hs0 : 0 < ∑ x ∈ C.subconstellation s 0, complexGaussianPDF σSq x y :=
    sum_subconstellation_complexGaussianPDF_pos C hσ s 0 y
  have hs1 : 0 < ∑ x ∈ C.subconstellation s 1, complexGaussianPDF σSq x y :=
    sum_subconstellation_complexGaussianPDF_pos C hσ s 1 y
  rw [Real.log_mul (div_pos one_pos hc0).ne' hs0.ne',
    Real.log_mul (div_pos one_pos hc1).ne' hs1.ne',
    card_subconstellation_zero_eq_one C s]
  ring

/-- Bridge to Mathlib's `MeasureTheory.llr`: for $\sigma^2 > 0$, `bitLLR C σSq s` agrees
Lebesgue-a.e. with `MeasureTheory.llr (posChannelMeasure C σSq s 0) (posChannelMeasure C σSq s 1)`.
-/
theorem bitLLR_eq_llr (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) :
    MeasureTheory.llr (posChannelMeasure C σSq s 0) (posChannelMeasure C σSq s 1) =ᵐ[volume]
      bitLLR C σSq s := by
  let f0 : ℂ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (posChannelPDF C σSq s 0 y)
  let f1 : ℂ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (posChannelPDF C σSq s 1 y)
  have hf0 : Measurable f0 := (measurable_posChannelPDF C σSq s 0).ennreal_ofReal
  have hf1 : Measurable f1 := (measurable_posChannelPDF C σSq s 1).ennreal_ofReal
  have h1_pos : ∀ y, f1 y ≠ 0 := fun y ↦ (ENNReal.ofReal_pos.mpr (posChannelPDF_pos C hσ s 1 y)).ne'
  have h1_top : ∀ y, f1 y ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have h0_eq := posChannelMeasure_eq_withDensity C hσ s 0
  have h1_eq := posChannelMeasure_eq_withDensity C hσ s 1
  have hrn1 := Measure.rnDeriv_withDensity_right (posChannelMeasure C σSq s 0) volume
    hf1.aemeasurable (ae_of_all _ h1_pos) (ae_of_all _ h1_top)
  have hrn0 := Measure.rnDeriv_withDensity volume hf0
  rw [← h1_eq] at hrn1
  rw [← h0_eq] at hrn0
  filter_upwards [hrn1, hrn0] with y hy1 hy0
  rw [MeasureTheory.llr_def]
  dsimp only
  rw [hy1, hy0]
  have hp0 : 0 < posChannelPDF C σSq s 0 y := posChannelPDF_pos C hσ s 0 y
  have hp1 : 0 < posChannelPDF C σSq s 1 y := posChannelPDF_pos C hσ s 1 y
  have hf1_eq : (f1 y)⁻¹ = ENNReal.ofReal (posChannelPDF C σSq s 1 y)⁻¹ :=
    (ENNReal.ofReal_inv_of_pos hp1).symm
  rw [hf1_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp1.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hp1.le) hp0.le),
    inv_mul_eq_div, Real.log_div hp0.ne' hp1.ne', bitLLR_def]

/-- Minimum squared Euclidean distance $\min_{x \in S} \|y - x\|^2$ from $y \in \mathbb{C}$ to
$S \subset \mathbb{C}$. -/
noncomputable def minSqDist (S : Finset ℂ) (y : ℂ) : ℝ :=
  if hS : S.Nonempty then S.inf' hS (fun x ↦ ‖y - x‖ ^ 2) else 0

theorem minSqDist_def (S : Finset ℂ) (y : ℂ) :
    minSqDist S y = if hS : S.Nonempty then S.inf' hS (fun x ↦ ‖y - x‖ ^ 2) else 0 := rfl

theorem minSqDist_eq_inf' {S : Finset ℂ} (hS : S.Nonempty) (y : ℂ) :
    minSqDist S y = S.inf' hS (fun x ↦ ‖y - x‖ ^ 2) := by
  simp only [minSqDist_def, hS, ↓reduceDIte]

theorem minSqDist_le_of_mem {S : Finset ℂ} {x : ℂ} (hx : x ∈ S) (y : ℂ) :
    minSqDist S y ≤ ‖y - x‖ ^ 2 := by
  rw [minSqDist_eq_inf' ⟨x, hx⟩]
  exact Finset.inf'_le (fun z ↦ ‖y - z‖ ^ 2) hx

theorem le_minSqDist_iff {S : Finset ℂ} (hS : S.Nonempty) (y : ℂ) (r : ℝ) :
    r ≤ minSqDist S y ↔ ∀ x ∈ S, r ≤ ‖y - x‖ ^ 2 := by
  rw [minSqDist_eq_inf' hS, Finset.le_inf'_iff]

theorem exists_mem_eq_minSqDist {S : Finset ℂ} (hS : S.Nonempty) (y : ℂ) :
    ∃ x ∈ S, ‖y - x‖ ^ 2 = minSqDist S y := by
  rw [minSqDist_eq_inf' hS]
  obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun z ↦ ‖y - z‖ ^ 2)
  exact ⟨x, hx, hmin.symm⟩

@[fun_prop]
theorem measurable_minSqDist (S : Finset ℂ) : Measurable (minSqDist S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hz : minSqDist ∅ = fun _ ↦ 0 := funext fun y ↦ by simp [minSqDist_def]
    rw [hz]; exact measurable_const
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : minSqDist (insert a t) = fun y ↦ min (‖y - a‖ ^ 2) (minSqDist t y) := by
        ext y
        rw [minSqDist_eq_inf' (Finset.insert_nonempty a t), minSqDist_eq_inf' ht,
          Finset.inf'_insert]
      rw [heq]
      exact (((continuous_id.sub continuous_const).norm.pow 2).measurable).min ih
    · have ht0 : insert a t = {a} := by rw [Finset.not_nonempty_iff_eq_empty.mp ht]; rfl
      have heq : minSqDist {a} = fun y ↦ ‖y - a‖ ^ 2 := by
        ext y; rw [minSqDist_eq_inf' (Finset.singleton_nonempty a), Finset.inf'_singleton]
      rw [ht0, heq]
      exact ((continuous_id.sub continuous_const).norm.pow 2).measurable

@[simp, grind =]
theorem minSqDist_image_conj (S : Finset ℂ) (y : ℂ) :
    minSqDist (S.image (starRingEnd ℂ)) (starRingEnd ℂ y) = minSqDist S y := by
  classical
  by_cases hS : S.Nonempty
  · rw [minSqDist_eq_inf' (hS.image _), minSqDist_eq_inf' hS, Finset.inf'_image]
    refine Finset.inf'_congr hS rfl fun x _ ↦ ?_
    dsimp [Function.comp_def]; rw [← map_sub, Complex.norm_conj]
  · have hSim : ¬(S.image (starRingEnd ℂ)).Nonempty := by simpa using hS
    simp [minSqDist_def, hS, hSim]

@[simp, grind =]
theorem minSqDist_image_neg (S : Finset ℂ) (y : ℂ) :
    minSqDist (S.image (-·)) (-y) = minSqDist S y := by
  classical
  by_cases hS : S.Nonempty
  · rw [minSqDist_eq_inf' (hS.image _), minSqDist_eq_inf' hS, Finset.inf'_image]
    refine Finset.inf'_congr hS rfl fun x _ ↦ ?_
    dsimp [Function.comp_def]
    have hsub : -y - -x = -(y - x) := by ring
    rw [hsub, norm_neg]
  · have hSim : ¬(S.image (-·)).Nonempty := by simpa using hS
    simp [minSqDist_def, hS, hSim]

theorem minSqDist_image_mul_unit (S : Finset ℂ) (y : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    minSqDist (S.image (· * u)) (y * u) = minSqDist S y := by
  classical
  by_cases hS : S.Nonempty
  · rw [minSqDist_eq_inf' (hS.image _), minSqDist_eq_inf' hS, Finset.inf'_image]
    refine Finset.inf'_congr hS rfl fun x _ ↦ ?_
    dsimp [Function.comp_def]; rw [← sub_mul, norm_mul, hu, mul_one]
  · have hSim : ¬(S.image (· * u)).Nonempty := by simpa using hS
    simp [minSqDist_def, hS, hSim]

/-- Maximum Gaussian transition density $\max_{x \in S} P_{Y|X}(y|x)$. -/
noncomputable def maxChannelPDF (S : Finset ℂ) (σSq : ℝ) (y : ℂ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS (fun x ↦ complexGaussianPDF σSq x y) else 0

theorem maxChannelPDF_def (S : Finset ℂ) (σSq : ℝ) (y : ℂ) :
    maxChannelPDF S σSq y =
      if hS : S.Nonempty then S.sup' hS (fun x ↦ complexGaussianPDF σSq x y) else 0 := rfl

theorem maxChannelPDF_eq_exp_minSqDist {S : Finset ℂ} (hS : S.Nonempty)
    {σSq : ℝ} (hσ : 0 < σSq) (y : ℂ) :
    maxChannelPDF S σSq y = (1 / (Real.pi * σSq)) * Real.exp (- minSqDist S y / σSq) := by
  simp only [maxChannelPDF_def, hS, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le hS _ fun x hx ↦ ?_
    rw [complexGaussianPDF_of_pos hσ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg (minSqDist_le_of_mem hx y)) hσ.le
  · obtain ⟨x₀, hx₀, hmin⟩ := exists_mem_eq_minSqDist hS y
    rw [← hmin, ← complexGaussianPDF_of_pos hσ]
    exact Finset.le_sup' (fun x ↦ complexGaussianPDF σSq x y) hx₀

/-- Max-log approximate bit-LLR function. -/
noncomputable def approxBitLLR (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m) (y : ℂ) : ℝ :=
  (1 / σSq) * (minSqDist (C.subconstellation s 1) y - minSqDist (C.subconstellation s 0) y)

@[simp, grind =]
theorem approxBitLLR_def (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m) (y : ℂ) :
    approxBitLLR C σSq s y =
      (1 / σSq) * (minSqDist (C.subconstellation s 1) y - minSqDist (C.subconstellation s 0) y) :=
  rfl

@[fun_prop]
theorem measurable_approxBitLLR (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m) :
    Measurable (approxBitLLR C σSq s) :=
  ((measurable_minSqDist _).sub (measurable_minSqDist _)).const_mul _

theorem log_maxChannelPDF_sub_eq_approxBitLLR (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) (y : ℂ) :
    Real.log (maxChannelPDF (C.subconstellation s 0) σSq y) -
        Real.log (maxChannelPDF (C.subconstellation s 1) σSq y) =
      approxBitLLR C σSq s y := by
  have hS0 : (C.subconstellation s 0).Nonempty := subconstellation_nonempty C s 0
  have hS1 : (C.subconstellation s 1).Nonempty := subconstellation_nonempty C s 1
  have hcoef : (1 / (Real.pi * σSq)) ≠ 0 := by positivity
  rw [maxChannelPDF_eq_exp_minSqDist hS0 hσ, maxChannelPDF_eq_exp_minSqDist hS1 hσ,
    Real.log_mul hcoef (Real.exp_ne_zero _), Real.log_mul hcoef (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp, approxBitLLR_def]
  ring

theorem approxHardDecision_eq_one_iff (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) (y : ℂ) :
    llrHardDecision (approxBitLLR C σSq s y) = 1 ↔
      minSqDist (C.subconstellation s 1) y < minSqDist (C.subconstellation s 0) y := by
  rw [llrHardDecision_eq_one_iff, approxBitLLR_def]
  have hpos : 0 < 1 / σSq := one_div_pos.mpr hσ
  constructor
  · intro h; have hsub := neg_of_mul_neg_right h hpos.le; linarith
  · exact fun h ↦ mul_neg_of_pos_of_neg hpos (sub_lt_zero.mpr h)

theorem approxHardDecision_eq_zero_iff (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) (y : ℂ) :
    llrHardDecision (approxBitLLR C σSq s y) = 0 ↔
      minSqDist (C.subconstellation s 0) y ≤ minSqDist (C.subconstellation s 1) y := by
  rw [llrHardDecision_eq_zero_iff, approxBitLLR_def]
  have hpos : 0 < 1 / σSq := one_div_pos.mpr hσ
  constructor
  · intro h; have hsub := nonneg_of_mul_nonneg_right h hpos; linarith
  · exact fun h ↦ mul_nonneg hpos.le (sub_nonneg.mpr h)

/-- Exact hard-decision region $\mathcal{Y}_b^s = \{y \in \mathbb{C} :
\mathbb{1}(f^s(y) < 0) = b\}$. -/
def exactDecisionRegion (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) : Set ℂ :=
  {y : ℂ | llrHardDecision (bitLLR C σSq s y) = b}

theorem exactDecisionRegion_def (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) :
    exactDecisionRegion C σSq s b = {y : ℂ | llrHardDecision (bitLLR C σSq s y) = b} := rfl

@[simp, grind =]
theorem mem_exactDecisionRegion_iff (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) (y : ℂ) :
    y ∈ exactDecisionRegion C σSq s b ↔ llrHardDecision (bitLLR C σSq s y) = b := Iff.rfl

theorem measurableSet_exactDecisionRegion (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) : MeasurableSet (exactDecisionRegion C σSq s b) :=
  (measurable_llrHardDecision.comp (measurable_bitLLR C σSq s)) (measurableSet_singleton b)

/-- Max-log approximate hard-decision region. -/
def approxDecisionRegion (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) : Set ℂ :=
  {y : ℂ | llrHardDecision (approxBitLLR C σSq s y) = b}

theorem approxDecisionRegion_def (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) :
    approxDecisionRegion C σSq s b = {y : ℂ | llrHardDecision (approxBitLLR C σSq s y) = b} := rfl

@[simp, grind =]
theorem mem_approxDecisionRegion_iff (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) (y : ℂ) :
    y ∈ approxDecisionRegion C σSq s b ↔ llrHardDecision (approxBitLLR C σSq s y) = b := Iff.rfl

theorem measurableSet_approxDecisionRegion (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (b : ZMod 2) : MeasurableSet (approxDecisionRegion C σSq s b) :=
  (measurable_llrHardDecision.comp (measurable_approxBitLLR C σSq s)) (measurableSet_singleton b)

theorem mem_approxDecisionRegion_zero_iff (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) (y : ℂ) :
    y ∈ approxDecisionRegion C σSq s 0 ↔
      minSqDist (C.subconstellation s 0) y ≤ minSqDist (C.subconstellation s 1) y :=
  approxHardDecision_eq_zero_iff C hσ s y

theorem mem_approxDecisionRegion_one_iff (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) (y : ℂ) :
    y ∈ approxDecisionRegion C σSq s 1 ↔
      minSqDist (C.subconstellation s 1) y < minSqDist (C.subconstellation s 0) y :=
  approxHardDecision_eq_one_iff C hσ s y

end BitLLR

end Papers.arxiv_2403_02850
