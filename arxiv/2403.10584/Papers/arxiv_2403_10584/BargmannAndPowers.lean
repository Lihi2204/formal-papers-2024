module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, A. Bravo, H. Render, "The
   apolar inner product and a Bombieri type inequality for polynomials", arXiv:2403.10584,
   https://arxiv.org/abs/2403.10584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.BargmannFock
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2403_10584.ApolarDefs
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Bargmann Integral Representation, Unitary Equality, and Iterated Powers (Sections 4b–5)

Formalization of the second half of Section 4 and Section 5 of J. M. Aldaz, A. Bravo, and
H. Render, *The apolar inner product and a Bombieri type inequality for polynomials*
(`arXiv:2403.10584v1`).

## Main declarations

- `Papers.arxiv_2403_10584.apolarInner_eq_integral_bargmannFockMeasure`,
  `Papers.arxiv_2403_10584.bargmann_integral_repr` (Theorem 7, Equation (8)):
  Bargmann's complex Gaussian integral representation of `⟨P, Q⟩_a` on `ℂ^d`.
- `Papers.arxiv_2403_10584.apolarNorm_linearSubst_unitary`,
  `Papers.arxiv_2403_10584.apolarNorm_mul_of_disjoint_vars`: unitary invariance of the apolar
  norm and multiplicativity for disjoint variable blocks.
- `Papers.arxiv_2403_10584.bombieriJensen_counterexample_of_det_eq_one`,
  `Papers.arxiv_2403_10584.bombieriJensen_of_unitary`,
  `Papers.arxiv_2403_10584.bombieriJensen_of_unitary_nonvacuous` (Theorem 8):
  counterexample to the unimodular literal statement and sharp unitary repair.
- `Papers.arxiv_2403_10584.exists_equality_one_var_nonconstant`: Section 4 equality example
  for non-constant univariate polynomials (Example 9).
- `Papers.arxiv_2403_10584.apolarNorm_le_of_coeff_eq_on_support`: term-deletion monotonicity.
- `Papers.arxiv_2403_10584.counterexample_nonmonotone_add_higher_deg`: failure of product
  monotonicity when adding a higher-degree homogeneous term.
- `Papers.arxiv_2403_10584.bombieriJensen2` (Theorem 10): `‖P‖_a^s ≤ ‖P^s‖_a`.
- `tendsto_apolarNorm_pow_root_atTop` (Theorem 11): `lim_{s → ∞} ‖P^s‖_a^{1/s} = ∞`
  whenever `1 ≤ P.totalDegree`.

## Source correspondence

- `main.tex`:
  - Theorem 7 / Equation (8) (`main.tex:421-429`):
    `bargmann_integral_repr`, `apolarInner_eq_integral_bargmannFockMeasure`.
  - Theorem 8 (`main.tex:436-443`):
    `bombieriJensen_counterexample_of_det_eq_one`, `bombieriJensen_of_unitary`.
  - Example 9 (`main.tex:449-451`): `exists_equality_one_var_nonconstant`.
  - Term-deletion bound (`main.tex:455-459`): `apolarNorm_le_of_coeff_eq_on_support`.
  - Non-monotonicity counterexample (`main.tex:461-487`):
    `counterexample_nonmonotone_add_higher_deg`.
  - Theorem 10 (`main.tex:501-508`): `bombieriJensen2`.
  - Theorem 11 (`main.tex:522-528`): `tendsto_apolarNorm_pow_root_atTop`.

## Formalization notes

- Theorem 8 (`main.tex:436-443`) states a target typo `T : ℂ^d → ℂ`
  (intended `T : ℂ^d → ℂ^d`) and omits the hypothesis that `T` is unitary, requiring only
  `|det T| = 1`. See `bombieriJensen_counterexample_of_det_eq_one` and
  `bombieriJensen_of_unitary` (detailed in `README.md#formalization-notes`).
-/

public section

open MvPolynomial Finset MeasureTheory Set TauCeti TauCeti.Probability
open scoped Matrix ENNReal NNReal Topology ComplexOrder

namespace Papers.arxiv_2403_10584

section BargmannIntegral

/-- Bargmann–Fock integral representation of `apolarInner` against `bargmannFockMeasure σ`. -/
theorem apolarInner_eq_integral_bargmannFockMeasure {σ : Type*} [Fintype σ]
    (P Q : MvPolynomial σ ℂ) :
    Integrable (fun z : σ → ℂ ↦ eval z P * star (eval z Q)) (bargmannFockMeasure σ) ∧
      apolarInner P Q = ∫ z : σ → ℂ, eval z P * star (eval z Q) ∂bargmannFockMeasure σ := by
  have hint := integrable_star_eval_mul_eval_bargmannFockMeasure Q P
  have heq : (fun z : σ → ℂ ↦ eval z P * star (eval z Q)) =
      fun z ↦ star (eval z Q) * eval z P := funext fun z ↦ mul_comm _ _
  rw [heq]
  refine ⟨hint, ?_⟩
  rw [apolarInner_def, integral_star_eval_mul_eval_bargmannFockMeasure]

/-- Bargmann–Fock integral representation of `apolarNorm P ^ 2` against `bargmannFockMeasure σ`. -/
theorem apolarNorm_sq_eq_integral_bargmannFockMeasure {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) :
    Integrable (fun z : σ → ℂ ↦ ‖eval z P‖ ^ 2) (bargmannFockMeasure σ) ∧
      apolarNorm P ^ 2 = ∫ z : σ → ℂ, ‖eval z P‖ ^ 2 ∂bargmannFockMeasure σ := by
  have hint : Integrable (fun z : σ → ℂ ↦ ‖eval z P‖ ^ 2) (bargmannFockMeasure σ) := by
    have hnorm := (integrable_star_eval_mul_eval_bargmannFockMeasure P P).norm
    refine hnorm.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [norm_mul, norm_star, ← sq]
  exact ⟨hint, by rw [apolarNorm_def, integral_norm_eval_sq_bargmannFockMeasure]⟩

private lemma properComplexGaussianPDFReal_zero_one (d : ℕ) (z : Fin d → ℂ) :
    properComplexGaussianPDFReal (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ) z =
      Real.exp (-∑ j, (z j).re ^ 2 - ∑ j, (z j).im ^ 2) / Real.pi ^ d := by
  rw [properComplexGaussianPDFReal_of_posDef 0 z Matrix.PosDef.one, Fintype.card_fin]
  have hdet : ((1 : Matrix (Fin d) (Fin d) ℂ).det).re = 1 := by simp
  have hquad : (star (z - 0) ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℂ)⁻¹ *ᵥ (z - 0)).re =
      ∑ j, (z j).re ^ 2 + ∑ j, (z j).im ^ 2 := by
    simp only [sub_zero, inv_one, Matrix.one_mulVec, dotProduct, Complex.re_sum,
      Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add, ← sq, Finset.sum_add_distrib]
  rw [hdet, mul_one, hquad]
  congr 2
  ring

/-- Bargmann's integral representation
`⟨P, Q⟩_a = π⁻ᵈ ∫_{ℝ^d} ∫_{ℝ^d} P(x + iy) conj(Q(x + iy)) e^{-|x|² - |y|²} dy dx`
together with Lebesgue integrability over `ℝ^{2d}`. -/
theorem bargmann_integral_repr {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      eval (fun j ↦ (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I) P *
        star (eval (fun j ↦ (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I) Q) *
        ((Real.exp (-∑ j, p.1 j ^ 2 - ∑ j, p.2 j ^ 2) : ℝ) : ℂ)) ∧
    apolarInner P Q =
      ((Real.pi ^ d : ℝ)⁻¹ : ℂ) *
        ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
          eval (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) P *
            star (eval (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) Q) *
            ((Real.exp (-∑ j, x j ^ 2 - ∑ j, y j ^ 2) : ℝ) : ℂ) := by
  let f : (Fin d → ℂ) → ℂ := fun z ↦ eval z P * star (eval z Q)
  let ρ : (Fin d → ℂ) → ℝ :=
    properComplexGaussianPDFReal (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)
  have hγ : bargmannFockMeasure (Fin d) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) := by
    rw [bargmannFockMeasure_eq_properComplexGaussianMeasure,
      properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
      properComplexGaussianPDF_eq_ofReal]
  have hf_int_γ : Integrable f (bargmannFockMeasure (Fin d)) :=
    (apolarInner_eq_integral_bargmannFockMeasure P Q).1
  have hρ_meas : Measurable ρ := measurable_properComplexGaussianPDFReal _ _
  have hρ_nn : ∀ z, 0 ≤ ρ z := fun z ↦ properComplexGaussianPDFReal_nonneg _ _ z
  rw [hγ] at hf_int_γ
  have hf_int_vol : Integrable (fun z ↦ ρ z • f z) volume :=
    (integrable_withDensity_ofReal_iff hρ_meas.aemeasurable
      (Filter.Eventually.of_forall hρ_nn)).mp hf_int_γ
  let g : (Fin d → ℂ) → ℂ := fun z ↦
    f z * ((Real.exp (-∑ j, (z j).re ^ 2 - ∑ j, (z j).im ^ 2) : ℝ) : ℂ)
  have hg_eq : g = fun z ↦ (Real.pi ^ d : ℝ) • (ρ z • f z) := by
    ext z
    simp only [g, ρ, properComplexGaussianPDFReal_zero_one, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_pow]
    have hpi : ((Real.pi : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
  have hg_int_vol : Integrable g volume := by
    rw [hg_eq]
    exact hf_int_vol.smul (Real.pi ^ d : ℝ)
  let e1 : (Fin d → ℂ) ≃ᵐ (Fin d → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ Complex.measurableEquivRealProd
  let e2 : (Fin d → ℝ × ℝ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  let e : (Fin d → ℂ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ) := e1.trans e2
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).comp
      (volume_preserving_pi fun _ ↦ Complex.volume_preserving_equiv_real_prod)
  have he_symm (p : (Fin d → ℝ) × (Fin d → ℝ)) :
      e.symm p = fun j ↦ (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I := by
    ext j
    change Complex.equivRealProd.symm (p.1 j, p.2 j) = _
    exact Complex.equivRealProd_symm_apply (p.1 j, p.2 j)
  have hg_comp_eq : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (e.symm p)) =
      fun p ↦ eval (fun j ↦ (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I) P *
        star (eval (fun j ↦ (p.1 j : ℂ) + (p.2 j : ℂ) * Complex.I) Q) *
        ((Real.exp (-∑ j, p.1 j ^ 2 - ∑ j, p.2 j ^ 2) : ℝ) : ℂ) := by
    ext p
    simp only [g, f, he_symm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add]
  have hg_prod_int : Integrable (fun p ↦ g (e.symm p)) volume :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int_vol
  refine ⟨hg_comp_eq ▸ hg_prod_int, ?_⟩
  have hint_eq : apolarInner P Q = ∫ z, ρ z • f z ∂volume := by
    rw [(apolarInner_eq_integral_bargmannFockMeasure P Q).2, hγ]
    let w : (Fin d → ℂ) → ℝ≥0 := fun z ↦ ⟨ρ z, hρ_nn z⟩
    have hw_meas : Measurable w := hρ_meas.subtype_mk
    have hw_eq : (fun z ↦ ENNReal.ofReal (ρ z)) = fun z ↦ (w z : ℝ≥0∞) := by
      ext z
      rw [show ρ z = (w z : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    rw [hw_eq, integral_withDensity_eq_integral_smul hw_meas f]
    rfl
  have hscale : ∫ z, g z ∂volume = (Real.pi ^ d : ℝ) • ∫ z, ρ z • f z ∂volume := by
    rw [hg_eq, integral_smul]
  have hcomp_int : ∫ p : (Fin d → ℝ) × (Fin d → ℝ), g (e.symm p) ∂volume =
      ∫ z, g z ∂volume :=
    hmp.symm.integral_comp' g
  rw [Measure.volume_eq_prod] at hcomp_int hg_prod_int
  rw [integral_prod _ hg_prod_int] at hcomp_int
  have hg_xy (x y : Fin d → ℝ) : g (e.symm (x, y)) =
      eval (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) P *
        star (eval (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) Q) *
        ((Real.exp (-∑ j, x j ^ 2 - ∑ j, y j ^ 2) : ℝ) : ℂ) :=
    congrFun hg_comp_eq (x, y)
  simp_rw [hg_xy] at hcomp_int
  rw [hint_eq, hcomp_int, hscale, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero d Real.pi_ne_zero), Complex.ofReal_one, one_mul]

end BargmannIntegral

section UnitaryAndDisjointVariables

/-- Unitary invariance of the apolar inner product, proved via Bargmann's integral
representation and the affine pushforward law of `properComplexGaussianMeasure 0 1`. -/
theorem apolarInner_linearSubst_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (P Q : MvPolynomial (Fin d) ℂ) :
    apolarInner (linearSubst (U : Matrix (Fin d) (Fin d) ℂ) P)
        (linearSubst (U : Matrix (Fin d) (Fin d) ℂ) Q) =
      apolarInner P Q := by
  rw [(apolarInner_eq_integral_bargmannFockMeasure _ _).2,
    (apolarInner_eq_integral_bargmannFockMeasure P Q).2]
  simp_rw [eval_linearSubst]
  have hU_map : (bargmannFockMeasure (Fin d)).map
      (fun z ↦ (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ z) = bargmannFockMeasure (Fin d) := by
    rw [bargmannFockMeasure_eq_properComplexGaussianMeasure]
    have haff := map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
      (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)) (U : Matrix (Fin d) (Fin d) ℂ) 0
    have hcov : (U : Matrix (Fin d) (Fin d) ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
      rw [Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff.mp U.2)
    simpa only [Matrix.mulVec_zero, add_zero, hcov] using haff
  have hmeas : Measurable (fun z : Fin d → ℂ ↦ (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ z) :=
    (Matrix.mulVecLin (U : Matrix (Fin d) (Fin d) ℂ)).continuous_of_finiteDimensional.measurable
  have haes : AEStronglyMeasurable (fun z : Fin d → ℂ ↦ eval z P * star (eval z Q))
      ((bargmannFockMeasure (Fin d)).map
        (fun z ↦ (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ z)) := by
    rw [hU_map]
    exact (apolarInner_eq_integral_bargmannFockMeasure P Q).1.aestronglyMeasurable
  have hint_map := integral_map hmeas.aemeasurable haes
  rw [hU_map] at hint_map
  exact hint_map.symm

/-- Unitary invariance of the apolar norm: `‖P ∘ U‖_a = ‖P‖_a` for `U ∈ U(d)`. -/
theorem apolarNorm_linearSubst_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (P : MvPolynomial (Fin d) ℂ) :
    apolarNorm (linearSubst (U : Matrix (Fin d) (Fin d) ℂ) P) = apolarNorm P := by
  have hsq : apolarNorm (linearSubst (U : Matrix (Fin d) (Fin d) ℂ) P) ^ 2 =
      apolarNorm P ^ 2 := by
    rw [apolarNorm_sq_eq_re_apolarInner, apolarNorm_sq_eq_re_apolarInner,
      apolarInner_linearSubst_unitary]
  exact (sq_eq_sq₀ (apolarNorm_nonneg _) (apolarNorm_nonneg _)).mp hsq

/-- Factorization of `apolarNorm` for polynomials depending on disjoint sets of variables. -/
theorem apolarNorm_mul_of_disjoint_vars {σ : Type*} {A B : MvPolynomial σ ℂ}
    (hdisj : Disjoint A.vars B.vars) :
    apolarNorm (A * B) = apolarNorm A * apolarNorm B := by
  classical
  let e : {i : σ // i ∈ A.vars} ⊕ {i : σ // i ∉ A.vars} ≃ σ :=
    Equiv.sumCompl (· ∈ A.vars)
  have hA_sub : (A.vars : Set σ) ⊆ Set.range (e ∘ Sum.inl) := by
    intro i hi
    refine ⟨⟨i, hi⟩, ?_⟩
    simp [e]
  have hB_sub : (B.vars : Set σ) ⊆ Set.range (e ∘ Sum.inr) := by
    intro i hi
    have hnot : i ∉ A.vars := Finset.disjoint_right.mp hdisj hi
    refine ⟨⟨i, hnot⟩, ?_⟩
    simp [e]
  have hinj_l : Function.Injective (e ∘ Sum.inl) := e.injective.comp Sum.inl_injective
  have hinj_r : Function.Injective (e ∘ Sum.inr) := e.injective.comp Sum.inr_injective
  obtain ⟨A', hA'⟩ := exists_rename_eq_of_vars_subset_range A (e ∘ Sum.inl) hinj_l hA_sub
  obtain ⟨B', hB'⟩ := exists_rename_eq_of_vars_subset_range B (e ∘ Sum.inr) hinj_r hB_sub
  have hA_eq : A = rename e (rename Sum.inl A') := by
    rw [← AlgHom.comp_apply, rename_comp_rename]; exact hA'.symm
  have hB_eq : B = rename e (rename Sum.inr B') := by
    rw [← AlgHom.comp_apply, rename_comp_rename]; exact hB'.symm
  have h1A : apolarNorm (rename (Sum.inl : {i : σ // i ∈ A.vars} →
      {i : σ // i ∈ A.vars} ⊕ {i : σ // i ∉ A.vars}) A') = apolarNorm A' := by
    have h := apolarNorm_rename_sum_inl_mul_inr A' (1 : MvPolynomial {i : σ // i ∉ A.vars} ℂ)
    have hone : (rename (Sum.inr : {i : σ // i ∉ A.vars} →
        {i : σ // i ∈ A.vars} ⊕ {i : σ // i ∉ A.vars})
        (1 : MvPolynomial {i : σ // i ∉ A.vars} ℂ)) = 1 := map_one _
    have hnorm1 : apolarNorm (1 : MvPolynomial {i : σ // i ∉ A.vars} ℂ) = 1 := by
      rw [apolarNorm_def, show (1 : MvPolynomial {i : σ // i ∉ A.vars} ℂ) = monomial 0 1 from rfl,
        fischerNorm_monomial, norm_one, multiFactorial_zero, Nat.cast_one, Real.sqrt_one, mul_one]
    rwa [hone, mul_one, hnorm1, mul_one] at h
  have h1B : apolarNorm (rename (Sum.inr : {i : σ // i ∉ A.vars} →
      {i : σ // i ∈ A.vars} ⊕ {i : σ // i ∉ A.vars}) B') = apolarNorm B' := by
    have h := apolarNorm_rename_sum_inl_mul_inr (1 : MvPolynomial {i : σ // i ∈ A.vars} ℂ) B'
    have hone : (rename (Sum.inl : {i : σ // i ∈ A.vars} →
        {i : σ // i ∈ A.vars} ⊕ {i : σ // i ∉ A.vars})
        (1 : MvPolynomial {i : σ // i ∈ A.vars} ℂ)) = 1 := map_one _
    have hnorm1 : apolarNorm (1 : MvPolynomial {i : σ // i ∈ A.vars} ℂ) = 1 := by
      rw [apolarNorm_def, show (1 : MvPolynomial {i : σ // i ∈ A.vars} ℂ) = monomial 0 1 from rfl,
        fischerNorm_monomial, norm_one, multiFactorial_zero, Nat.cast_one, Real.sqrt_one, mul_one]
    rwa [hone, one_mul, hnorm1, one_mul] at h
  rw [hA_eq, hB_eq, ← map_mul, apolarNorm_rename_equiv, apolarNorm_rename_sum_inl_mul_inr,
    apolarNorm_rename_equiv, apolarNorm_rename_equiv, h1A, h1B]

end UnitaryAndDisjointVariables

section BombieriJensenAndExamples

private lemma eval_linearSubst_shear_witness :
    let T : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
    linearSubst T (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) = X 0 ∧
      linearSubst T (X 1 : MvPolynomial (Fin 2) ℂ) = X 1 := by
  intro T
  have h00 : T 0 0 = 1 := rfl
  have h01 : T 0 1 = -1 := rfl
  have h10 : T 1 0 = 0 := rfl
  have h11 : T 1 1 = 1 := rfl
  constructor
  · rw [map_add, linearSubst_X, linearSubst_X, Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11]
    simp only [C_1, one_mul, C_0, zero_mul, zero_add, map_neg, neg_mul]
    ring
  · rw [linearSubst_X, Fin.sum_univ_two, h10, h11]
    simp

/-- Counterexample showing unimodular (`|det T| = 1`) variable separation does not imply
multiplicativity: for `d = 2`, `P = z₀ + z₁`, `Q = z₁`, and the invertible linear shear
`T(w₀, w₁) = (w₀ - w₁, w₁)`, `T` has complex determinant `1`, real Jacobian determinant `1`, and
separates `P` and `Q` into disjoint variables `w₀` and `w₁`, yet
`‖P * Q‖_a² = 3 ≠ 2 = (‖P‖_a * ‖Q‖_a)²`. -/
theorem bombieriJensen_counterexample_of_det_eq_one :
    ∃ (P Q : MvPolynomial (Fin 2) ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit T.det ∧ ‖T.det‖ = 1 ∧ |T.realify.det| = 1 ∧
      Disjoint (linearSubst T P).vars (linearSubst T Q).vars ∧
      apolarNorm (P * Q) ^ 2 = 3 ∧ (apolarNorm P * apolarNorm Q) ^ 2 = 2 ∧
      apolarNorm (P * Q) ≠ apolarNorm P * apolarNorm Q := by
  let P : MvPolynomial (Fin 2) ℂ := X 0 + X 1
  let Q : MvPolynomial (Fin 2) ℂ := X 1
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hdet : T.det = 1 := by
    rw [Matrix.det_fin_two]
    have h00 : T 0 0 = 1 := rfl
    have h01 : T 0 1 = -1 := rfl
    have h10 : T 1 0 = 0 := rfl
    have h11 : T 1 1 = 1 := rfl
    rw [h00, h11, h01, h10]
    ring
  have hrdet : |T.realify.det| = 1 := by
    rw [Matrix.det_realify, hdet, map_one, abs_one]
  have hdisj : Disjoint (linearSubst T P).vars (linearSubst T Q).vars := by
    rw [eval_linearSubst_shear_witness.1, eval_linearSubst_shear_witness.2, vars_X, vars_X]
    simp
  have hx0 : (X 0 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hx1 : (X 1 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hP_sq : apolarNorm P ^ 2 = 2 := by
    rw [apolarNorm_sq_eq_re_apolarInner]
    dsimp only [P]
    rw [hx0, hx1, apolarInner_add_left, apolarInner_add_right, apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right hne01, ite_eq_right hne01.symm,
      multiFactorial_single, Nat.factorial_one, Nat.cast_one, mul_one, star_one, add_zero,
      zero_add, Complex.add_re, Complex.one_re]
    norm_num
  have hQ_sq : apolarNorm Q ^ 2 = 1 := by
    rw [apolarNorm_def]
    dsimp only [Q]
    rw [hx1, fischerNorm_monomial, norm_one, one_mul, multiFactorial_single,
      Nat.factorial_one, Nat.cast_one, Real.sqrt_one, one_pow]
  have h11 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 = Finsupp.single 1 2 := by
    ext i
    fin_cases i <;> simp
  have hPQ : P * Q = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 +
      monomial (Finsupp.single 1 2) 1 := by
    dsimp only [P, Q]
    rw [add_mul, hx0, hx1, monomial_mul_monomial, monomial_mul_monomial, one_mul, h11]
  have hne_pq : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) ≠ Finsupp.single 1 2 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 0
  have hmf_mixed : multiFactorial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) = 1 := by
    rw [add_comm, multiFactorial_add_single, Finsupp.single_apply,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), zero_add, one_mul, multiFactorial_single,
      Nat.factorial_one]
  have hPQ_sq : apolarNorm (P * Q) ^ 2 = 3 := by
    rw [apolarNorm_sq_eq_re_apolarInner, hPQ, apolarInner_add_left, apolarInner_add_right,
      apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right hne_pq, ite_eq_right hne_pq.symm,
      hmf_mixed, multiFactorial_single, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      mul_one, star_one, add_zero, zero_add, Complex.add_re, Complex.one_re]
    norm_num
  refine ⟨P, Q, T, hdet ▸ isUnit_one, by rw [hdet, norm_one], hrdet, hdisj, hPQ_sq,
    by rw [mul_pow, hP_sq, hQ_sq]; norm_num, fun heq ↦ ?_⟩
  have hsq_eq : apolarNorm (P * Q) ^ 2 = (apolarNorm P * apolarNorm Q) ^ 2 := by rw [heq]
  rw [hPQ_sq, mul_pow, hP_sq, hQ_sq] at hsq_eq
  norm_num at hsq_eq

/-- Unitary variable-separation equality: if a unitary change of variables
`U : Matrix.unitaryGroup (Fin d) ℂ` separates `P` and `Q` into disjoint sets of variables, then
`‖P * Q‖_a = ‖P‖_a * ‖Q‖_a`. -/
theorem bombieriJensen_of_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (P Q : MvPolynomial (Fin d) ℂ)
    (hdisj : Disjoint (linearSubst (U : Matrix (Fin d) (Fin d) ℂ) P).vars
      (linearSubst (U : Matrix (Fin d) (Fin d) ℂ) Q).vars) :
    apolarNorm (P * Q) = apolarNorm P * apolarNorm Q := by
  let M : Matrix (Fin d) (Fin d) ℂ := U
  rw [← apolarNorm_linearSubst_unitary U (P * Q), map_mul,
    apolarNorm_mul_of_disjoint_vars hdisj,
    apolarNorm_linearSubst_unitary U P, apolarNorm_linearSubst_unitary U Q]

/-- Joint non-vacuity witness for `bombieriJensen_of_unitary` using a non-diagonal unitary rotation
in `ℂ²` and polynomials `P = z₀ + z₁`, `Q = z₀ - z₁` that both depend on both original variables
yet become variable-disjoint under `U`. -/
theorem bombieriJensen_of_unitary_nonvacuous :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (P Q : MvPolynomial (Fin 2) ℂ),
      (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 ∧
      P.vars = Finset.univ ∧ Q.vars = Finset.univ ∧
      Disjoint (linearSubst (U : Matrix (Fin 2) (Fin 2) ℂ) P).vars
        (linearSubst (U : Matrix (Fin 2) (Fin 2) ℂ) Q).vars ∧
      apolarNorm (P * Q) = apolarNorm P * apolarNorm Q := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then s else if j = 0 then s else -s
  have hs2 : s ^ 2 = (2⁻¹ : ℂ) := by
    dsimp only [s]
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_inv]
    norm_num
  have hs_star : star s = s := by
    dsimp only [s]
    exact Complex.conj_ofReal _
  have hM_unit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.of_apply, Matrix.star_apply, star_neg, hs_star, ↓reduceIte,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one]
    · linear_combination 2 * hs2
    · ring
    · ring
    · linear_combination 2 * hs2
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨M, hM_unit⟩
  let P : MvPolynomial (Fin 2) ℂ := X 0 + X 1
  let Q : MvPolynomial (Fin 2) ℂ := X 0 - X 1
  have hs_ne : s ≠ 0 := by
    dsimp only [s]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hUP : linearSubst M P = C (2 * s) * X 0 := by
    dsimp only [P]
    rw [map_add, linearSubst_X, linearSubst_X, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : M 0 0 = s := rfl
    have h01 : M 0 1 = s := rfl
    have h10 : M 1 0 = s := rfl
    have h11 : M 1 1 = -s := rfl
    rw [h00, h01, h10, h11, map_neg, map_mul, map_ofNat]
    ring
  have hUQ : linearSubst M Q = C (2 * s) * X 1 := by
    dsimp only [Q]
    rw [map_sub, linearSubst_X, linearSubst_X, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : M 0 0 = s := rfl
    have h01 : M 0 1 = s := rfl
    have h10 : M 1 0 = s := rfl
    have h11 : M 1 1 = -s := rfl
    rw [h00, h01, h10, h11, map_neg, map_mul, map_ofNat]
    ring
  have h2s_ne : (2 : ℂ) * s ≠ 0 := mul_ne_zero (by norm_num) hs_ne
  have hdisj : Disjoint (linearSubst (U : Matrix (Fin 2) (Fin 2) ℂ) P).vars
      (linearSubst (U : Matrix (Fin 2) (Fin 2) ℂ) Q).vars := by
    change Disjoint (linearSubst M P).vars (linearSubst M Q).vars
    rw [hUP, hUQ, vars_C_mul _ h2s_ne, vars_C_mul _ h2s_ne, vars_X, vars_X]
    simp
  have hPvars : P.vars = Finset.univ := by
    dsimp only [P]
    rw [vars_add_of_disjoint (by rw [vars_X, vars_X]; simp), vars_X, vars_X]
    ext i; fin_cases i <;> simp
  have hQvars : Q.vars = Finset.univ := by
    dsimp only [Q]
    have hneg1 : (-X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) = C (-1) * X 1 := by simp
    rw [sub_eq_add_neg, vars_add_of_disjoint (by
      rw [vars_X, hneg1, vars_C_mul _ (by norm_num), vars_X]; simp),
      vars_X, hneg1, vars_C_mul _ (by norm_num), vars_X]
    ext i; fin_cases i <;> simp
  exact ⟨U, P, Q, hs_ne, hPvars, hQvars, hdisj, bombieriJensen_of_unitary U P Q hdisj⟩

/-- Equality `‖P * Q‖_a = ‖P‖_a * ‖Q‖_a` can hold for non-constant univariate polynomials
(`-1 + x` and `c + x` for some `c ∈ (0, 1)`), showing Reznick's necessity criterion fails in
the non-homogeneous case. -/
theorem exists_equality_one_var_nonconstant :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      let P : MvPolynomial (Fin 1) ℂ := -1 + X 0
      let Q : MvPolynomial (Fin 1) ℂ := C (c : ℂ) + X 0
      apolarNorm (P * Q) = apolarNorm P * apolarNorm Q := by
  let P : MvPolynomial (Fin 1) ℂ := -1 + X 0
  let Q : ℝ → MvPolynomial (Fin 1) ℂ := fun t ↦ C (t : ℂ) + X 0
  let f : ℝ → ℝ := fun t ↦ apolarNorm (P * Q t) ^ 2
  let g : ℝ → ℝ := fun t ↦ apolarNorm P ^ 2 * apolarNorm (Q t) ^ 2
  have hP_sq : apolarNorm P ^ 2 = 2 := by
    have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    have hm1 : (-1 : MvPolynomial (Fin 1) ℂ) = monomial 0 (-1) := by
      rw [show (1 : MvPolynomial (Fin 1) ℂ) = monomial 0 1 from rfl, map_neg]
    have hx : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) = monomial (Finsupp.single 0 1) 1 := rfl
    rw [apolarNorm_sq_eq_re_apolarInner]
    dsimp only [P]
    rw [hm1, hx, apolarInner_add_left, apolarInner_add_right, apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm,
      multiFactorial_zero, multiFactorial_single, Nat.factorial_one, Nat.cast_one,
      mul_one, star_one, add_zero, zero_add, star_neg, mul_neg, neg_neg, Complex.add_re,
      Complex.one_re]
    norm_num
  have hQ_sq (t : ℝ) : apolarNorm (Q t) ^ 2 = t ^ 2 + 1 := by
    have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    have hc : (C (t : ℂ) : MvPolynomial (Fin 1) ℂ) = monomial 0 (t : ℂ) := by
      rw [C_apply]
    have hx : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) = monomial (Finsupp.single 0 1) 1 := rfl
    rw [apolarNorm_sq_eq_re_apolarInner]
    dsimp only [Q]
    rw [hc, hx, apolarInner_add_left, apolarInner_add_right, apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm,
      multiFactorial_zero, multiFactorial_single, Nat.factorial_one, Nat.cast_one,
      mul_one, one_mul, star_one, add_zero, zero_add, Complex.add_re, Complex.one_re,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hf_eq (t : ℝ) : f t = t ^ 2 + (t - 1) ^ 2 + 2 := by
    have hprod : P * Q t = monomial 0 (-(t : ℂ)) +
        monomial (Finsupp.single 0 1) ((t : ℂ) - 1) +
        monomial (Finsupp.single 0 2) 1 := by
      dsimp only [P, Q]
      have hc0 : (C (-(t : ℂ)) : MvPolynomial (Fin 1) ℂ) = monomial 0 (-(t : ℂ)) := C_apply
      have hc1 : (C ((t : ℂ) - 1) : MvPolynomial (Fin 1) ℂ) * X 0 =
          monomial (Finsupp.single 0 1) ((t : ℂ) - 1) := by
        rw [X, C_mul_monomial, mul_one]
      have hx2 : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) ^ 2 =
          monomial (Finsupp.single 0 2) 1 := X_pow_eq_monomial
      rw [← hc0, ← hc1, ← hx2]
      simp only [map_neg, map_sub, map_one]
      ring
    have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    have h02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    have h12 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 2 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    dsimp only [f]
    rw [apolarNorm_sq_eq_re_apolarInner, hprod, apolarInner_add_left, apolarInner_add_left,
      apolarInner_add_right, apolarInner_add_right, apolarInner_add_right,
      apolarInner_add_right, apolarInner_add_right, apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm,
      ite_eq_right h02, ite_eq_right h02.symm, ite_eq_right h12, ite_eq_right h12.symm,
      multiFactorial_zero, multiFactorial_single, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, star_one, add_zero, zero_add,
      Complex.add_re]
    have h1 : (-(t : ℂ) * star (-(t : ℂ))).re = t ^ 2 := by
      simp [← Complex.ofReal_mul, sq]
    have h2 : (((t : ℂ) - 1) * star ((t : ℂ) - 1)).re = (t - 1) ^ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [h1, h2]
    norm_num
  have hg_eq (t : ℝ) : g t = 2 * (t ^ 2 + 1) := by
    dsimp only [g]
    rw [hP_sq, hQ_sq]
  let h : ℝ → ℝ := fun t ↦ f t - g t
  have hh_eq (t : ℝ) : h t = 1 - 2 * t := by
    dsimp only [h]
    rw [hf_eq, hg_eq]
    ring
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
    rw [show h = fun t ↦ 1 - 2 * t from funext hh_eq]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hh0 : h 0 = 1 := by rw [hh_eq]; norm_num
  have hh1 : h 1 = -1 := by rw [hh_eq]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (h 1) (h 0) := by rw [hh0, hh1]; norm_num
  obtain ⟨c, hcIcc, hhc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hh_cont hmem
  have hc_ne0 : c ≠ 0 := by rintro rfl; rw [hh0] at hhc; norm_num at hhc
  have hc_ne1 : c ≠ 1 := by rintro rfl; rw [hh1] at hhc; norm_num at hhc
  have hcIoo : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hcIcc.1 hc_ne0.symm, lt_of_le_of_ne hcIcc.2 hc_ne1⟩
  refine ⟨c, hcIoo, ?_⟩
  have hsq_eq : apolarNorm (P * Q c) ^ 2 = (apolarNorm P * apolarNorm (Q c)) ^ 2 := by
    rw [mul_pow]
    change f c = g c
    linarith [show f c - g c = 0 from hhc]
  exact (sq_eq_sq₀ (apolarNorm_nonneg _)
    (mul_nonneg (apolarNorm_nonneg _) (apolarNorm_nonneg _))).mp hsq_eq

/-- Term-deletion monotonicity: if `Q` is obtained from `P` by deleting some monomial terms, then
`‖Q‖_a ≤ ‖P‖_a` by orthogonality. -/
theorem apolarNorm_le_of_coeff_eq_on_support {σ : Type*} {P Q : MvPolynomial σ ℂ}
    (hsub : ∀ α ∈ Q.support, Q.coeff α = P.coeff α) :
    apolarNorm Q ≤ apolarNorm P := by
  have horth : apolarInner Q (P - Q) = 0 := by
    rw [apolarInner_eq_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [coeff_sub, hsub α hα, sub_self, star_zero, mul_zero]
  have hP_sq : apolarNorm P ^ 2 = apolarNorm Q ^ 2 + apolarNorm (P - Q) ^ 2 := by
    have hsum : P = Q + (P - Q) := by ring
    conv_lhs => rw [hsum]
    rw [apolarNorm_sq_eq_re_apolarInner, apolarInner_add_left, apolarInner_add_right,
      apolarInner_add_right, horth, ← apolarInner_conj_symm (P - Q) Q, horth, star_zero,
      add_zero, zero_add, Complex.add_re, ← apolarNorm_sq_eq_re_apolarInner,
      ← apolarNorm_sq_eq_re_apolarInner]
  have hsq : apolarNorm Q ^ 2 ≤ apolarNorm P ^ 2 := by
    linarith [sq_nonneg (apolarNorm (P - Q))]
  calc apolarNorm Q = Real.sqrt (apolarNorm Q ^ 2) := (Real.sqrt_sq (apolarNorm_nonneg _)).symm
    _ ≤ Real.sqrt (apolarNorm P ^ 2) := Real.sqrt_le_sqrt hsq
    _ = apolarNorm P := Real.sqrt_sq (apolarNorm_nonneg _)

/-- Counterexample showing product non-monotonicity when adding a higher-degree term: adding
`P₁ = tx` to `P = 1` with `Q = 1 - tx` (`0 < t < 1/2`) gives `‖(P₁ + P) * Q‖_a < ‖P * Q‖_a`. -/
theorem counterexample_nonmonotone_add_higher_deg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let P : MvPolynomial (Fin 1) ℂ := 1
    let P₁ : MvPolynomial (Fin 1) ℂ := C (t : ℂ) * X 0
    let Q : MvPolynomial (Fin 1) ℂ := 1 - C (t : ℂ) * X 0
    apolarNorm ((P₁ + P) * Q) ^ 2 = 1 + 2 * t ^ 4 ∧
      apolarNorm (P * Q) ^ 2 = 1 + t ^ 2 ∧
      apolarNorm ((P₁ + P) * Q) < apolarNorm (P * Q) := by
  intro P P₁ Q
  have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h1 : (1 : MvPolynomial (Fin 1) ℂ) = monomial 0 1 := rfl
  have htx : C (t : ℂ) * (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) =
      monomial (Finsupp.single 0 1) (t : ℂ) := by
    rw [X, C_mul_monomial, mul_one]
  have ht2x2 : C ((t : ℂ) ^ 2) * (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℂ) =
      monomial (Finsupp.single 0 2) ((t : ℂ) ^ 2) := by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  have hPQ1 : (P₁ + P) * Q = monomial 0 1 + monomial (Finsupp.single 0 2) (-((t : ℂ) ^ 2)) := by
    dsimp only [P, P₁, Q]
    conv_rhs => rw [← h1, map_neg, ← ht2x2, map_pow]
    ring
  have hPQ2 : P * Q = monomial 0 1 + monomial (Finsupp.single 0 1) (-(t : ℂ)) := by
    dsimp only [P, Q]
    rw [one_mul, sub_eq_add_neg, h1, htx, ← map_neg]
  have hsq1 : apolarNorm ((P₁ + P) * Q) ^ 2 = 1 + 2 * t ^ 4 := by
    rw [apolarNorm_sq_eq_re_apolarInner, hPQ1, apolarInner_add_left, apolarInner_add_right,
      apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h02, ite_eq_right h02.symm,
      multiFactorial_zero, multiFactorial_single, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, mul_one, one_mul, star_one, add_zero, zero_add, Complex.add_re,
      Complex.one_re]
    have hre : (-((t : ℂ) ^ 2) * star (-((t : ℂ) ^ 2))).re = t ^ 4 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [show (2 : ℂ) * -((t : ℂ) ^ 2) * star (-((t : ℂ) ^ 2)) =
        2 * (-((t : ℂ) ^ 2) * star (-((t : ℂ) ^ 2))) by ring, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hre]
  have hsq2 : apolarNorm (P * Q) ^ 2 = 1 + t ^ 2 := by
    rw [apolarNorm_sq_eq_re_apolarInner, hPQ2, apolarInner_add_left, apolarInner_add_right,
      apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm,
      multiFactorial_zero, multiFactorial_single, Nat.factorial_one, Nat.cast_one,
      mul_one, one_mul, star_one, add_zero, zero_add, Complex.add_re, Complex.one_re]
    have hre : (-(t : ℂ) * star (-(t : ℂ))).re = t ^ 2 := by
      rw [← Complex.ofReal_neg, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre]
  refine ⟨hsq1, hsq2, ?_⟩
  have hlt_sq : apolarNorm ((P₁ + P) * Q) ^ 2 < apolarNorm (P * Q) ^ 2 := by
    rw [hsq1, hsq2]
    have ht_sq : 2 * t ^ 2 < 1 := by nlinarith
    have hpos_t2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    nlinarith
  by_contra! hle
  have := pow_le_pow_left₀ (apolarNorm_nonneg _) hle 2
  linarith

end BombieriJensenAndExamples

section IteratedPowers

private lemma fischerInner_rename_injective {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p q : MvPolynomial σ ℂ) :
    fischerInner (rename f p) (rename f q) = fischerInner p q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    induction q using MvPolynomial.induction_on' with
    | monomial β b =>
      rw [rename_monomial, rename_monomial, fischerInner_monomial, fischerInner_monomial]
      have hmf : multiFactorial (Finsupp.mapDomain f α) = multiFactorial α := by
        rw [multiFactorial_def, multiFactorial_def, Finsupp.prod_mapDomain_index_inj hf]
      have hinj : (Finsupp.mapDomain f α = Finsupp.mapDomain f β) ↔ (α = β) :=
        ⟨fun h ↦ Finsupp.mapDomain_injective hf h, congrArg _⟩
      simp [hmf, hinj]
    | add q₁ q₂ hq₁ hq₂ => simp only [map_add, fischerInner_add_right, hq₁, hq₂]
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, fischerInner_add_left, hp₁, hp₂]

private lemma apolarNorm_rename_injective {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℂ) :
    apolarNorm (rename f p) = apolarNorm p := by
  have hsq : apolarNorm (rename f p) ^ 2 = apolarNorm p ^ 2 := by
    rw [apolarNorm_def, apolarNorm_def, fischerNorm_sq_eq_re_fischerInner,
      fischerNorm_sq_eq_re_fischerInner, fischerInner_rename_injective hf]
  exact (sq_eq_sq₀ (apolarNorm_nonneg _) (apolarNorm_nonneg _)).mp hsq

private lemma bombieriJensen2_fintype {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℂ) {s : ℕ} (hs : 1 ≤ s) :
    apolarNorm P ^ s ≤ apolarNorm (P ^ s) := by
  have : Fintype σ := Fintype.ofFinite σ
  let γ := bargmannFockMeasure σ
  let f : (σ → ℂ) → ℝ := fun z ↦ ‖eval z P‖ ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ (s : ℝ)
  have hg_conv : ConvexOn ℝ (Set.Ici 0) g :=
    convexOn_rpow (by exact_mod_cast hs : (1 : ℝ) ≤ (s : ℝ))
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuous_pow s).continuousOn.congr fun x (hx : 0 ≤ x) ↦
      Real.rpow_natCast x s
  have hf_mem : ∀ᵐ z ∂γ, f z ∈ Set.Ici 0 :=
    Filter.Eventually.of_forall fun z ↦ sq_nonneg _
  have hf_int : Integrable f γ :=
    (apolarNorm_sq_eq_integral_bargmannFockMeasure P).1
  have hpow_eq : (fun z ↦ g (f z)) = fun z ↦ ‖eval z (P ^ s)‖ ^ 2 := by
    ext z
    simp only [g, f, map_pow, norm_pow, Real.rpow_natCast]
    ring
  have hgf_int : Integrable (g ∘ f) γ := by
    change Integrable (fun z ↦ g (f z)) γ
    rw [hpow_eq]
    exact (apolarNorm_sq_eq_integral_bargmannFockMeasure (P ^ s)).1
  have hjensen := hg_conv.map_integral_le hg_cont isClosed_Ici hf_mem hf_int hgf_int
  have hlhs : g (∫ z, f z ∂γ) = (apolarNorm P ^ s) ^ 2 := by
    simp only [g, Real.rpow_natCast]
    rw [← (apolarNorm_sq_eq_integral_bargmannFockMeasure P).2]
    ring
  have hrhs : ∫ z, g (f z) ∂γ = apolarNorm (P ^ s) ^ 2 := by
    rw [hpow_eq, ← (apolarNorm_sq_eq_integral_bargmannFockMeasure (P ^ s)).2]
  have hsq : (apolarNorm P ^ s) ^ 2 ≤ apolarNorm (P ^ s) ^ 2 := by
    rw [← hlhs, ← hrhs]
    exact hjensen
  calc apolarNorm P ^ s = Real.sqrt ((apolarNorm P ^ s) ^ 2) :=
        (Real.sqrt_sq (pow_nonneg (apolarNorm_nonneg P) s)).symm
    _ ≤ Real.sqrt (apolarNorm (P ^ s) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = apolarNorm (P ^ s) := Real.sqrt_sq (apolarNorm_nonneg _)

/-- Power-norm inequality: for every polynomial `P` and every `s ≥ 1`, `‖P‖_a^s ≤ ‖P^s‖_a`. -/
theorem bombieriJensen2 {σ : Type*} (P : MvPolynomial σ ℂ) {s : ℕ} (hs : 1 ≤ s) :
    apolarNorm P ^ s ≤ apolarNorm (P ^ s) := by
  obtain ⟨p, hp⟩ := exists_rename_coe_vars_eq P
  rw [← hp, ← map_pow, apolarNorm_rename_injective Subtype.val_injective,
    apolarNorm_rename_injective Subtype.val_injective]
  exact bombieriJensen2_fintype p hs

private lemma exists_eval_gt_of_totalDegree_pos {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℂ} (hk : 1 ≤ P.totalDegree) (M : ℝ) :
    ∃ z : σ → ℂ, M < ‖eval z P‖ := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let k := P.totalDegree
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, totalDegree_zero] at hk
    omega
  have hPk0 : homogeneousComponent k P ≠ 0 := homogeneousComponent_totalDegree_ne_zero hP0
  have hPk_hom : (homogeneousComponent k P).IsHomogeneous k :=
    homogeneousComponent_isHomogeneous k P
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : σ → ℂ, eval z₀ (homogeneousComponent k P) ≠ 0 := by
    by_contra! hall
    exact hPk0 (hPk_hom.eq_zero_of_forall_eval_eq_zero hall)
  let c : ℝ := ‖eval z₀ (homogeneousComponent k P)‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hz₀
  let B : ℝ := ∑ j ∈ range k, ‖eval z₀ (homogeneousComponent j P)‖
  have heval_ray (t : ℝ) :
      eval ((t : ℂ) • z₀) P = (t : ℂ) ^ k * eval z₀ (homogeneousComponent k P) +
        ∑ j ∈ range k, (t : ℂ) ^ j * eval z₀ (homogeneousComponent j P) := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, sum_range_succ]
    have hterm (j : ℕ) : eval ((t : ℂ) • z₀) (homogeneousComponent j P) =
        (t : ℂ) ^ j * eval z₀ (homogeneousComponent j P) := by
      simpa only [smul_eq_mul] using
        (homogeneousComponent_isHomogeneous j P).eval_smul (t : ℂ) z₀
    simp_rw [hterm]
    rw [add_comm]
  have hbound (t : ℝ) (ht : 1 ≤ t) :
      c * t ^ k - B * t ^ (k - 1) ≤ ‖eval ((t : ℂ) • z₀) P‖ := by
    rw [heval_ray]
    have hlead : ‖(t : ℂ) ^ k * eval z₀ (homogeneousComponent k P)‖ = c * t ^ k := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    have htail : ‖∑ j ∈ range k, (t : ℂ) ^ j * eval z₀ (homogeneousComponent j P)‖ ≤
        B * t ^ (k - 1) := by
      calc ‖∑ j ∈ range k, (t : ℂ) ^ j * eval z₀ (homogeneousComponent j P)‖
          ≤ ∑ j ∈ range k, ‖(t : ℂ) ^ j * eval z₀ (homogeneousComponent j P)‖ :=
            norm_sum_le _ _
        _ = ∑ j ∈ range k, t ^ j * ‖eval z₀ (homogeneousComponent j P)‖ := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ ∑ j ∈ range k, t ^ (k - 1) * ‖eval z₀ (homogeneousComponent j P)‖ := by
            refine sum_le_sum fun j hj ↦ ?_
            have hjk : j ≤ k - 1 := Nat.le_pred_of_lt (mem_range.mp hj)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hjk) (norm_nonneg _)
        _ = B * t ^ (k - 1) := by
            rw [← mul_sum, mul_comm]
    have hrev := norm_sub_le_norm_add ((t : ℂ) ^ k * eval z₀ (homogeneousComponent k P))
      (∑ j ∈ range k, (t : ℂ) ^ j * eval z₀ (homogeneousComponent j P))
    linarith [hlead, htail]
  let t : ℝ := max 1 ((B + max M 0 + 1) / c)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htc : (B + max M 0 + 1) / c ≤ t := le_max_right _ _
  have hct_ge : B + max M 0 + 1 ≤ c * t := by
    calc B + max M 0 + 1 = c * ((B + max M 0 + 1) / c) := by field_simp [hc_pos.ne']
      _ ≤ c * t := mul_le_mul_of_nonneg_left htc hc_pos.le
  have hpoly_gt : M < c * t ^ k - B * t ^ (k - 1) := by
    have hk_eq : t ^ k = t * t ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow_ge1 : 1 ≤ t ^ (k - 1) := one_le_pow₀ ht1
    have hB_nn : 0 ≤ B := sum_nonneg fun _ _ ↦ norm_nonneg _
    have hdiff : max M 0 + 1 ≤ c * t - B := by linarith
    have hmul : (max M 0 + 1) * 1 ≤ (c * t - B) * t ^ (k - 1) := by
      refine mul_le_mul hdiff hpow_ge1 zero_le_one (by linarith [le_max_right M 0])
    calc M ≤ max M 0 := le_max_left _ _
      _ < max M 0 + 1 := by linarith
      _ ≤ (c * t - B) * t ^ (k - 1) := by simpa only [mul_one] using hmul
      _ = c * t ^ k - B * t ^ (k - 1) := by rw [hk_eq]; ring
  exact ⟨(t : ℂ) • z₀, hpoly_gt.trans_le (hbound t ht1)⟩

private lemma bargmannFockMeasure_pos_of_isOpen {σ : Type*} [Fintype σ]
    {U : Set (σ → ℂ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    0 < bargmannFockMeasure σ U := by
  classical
  rw [bargmannFockMeasure_eq_properComplexGaussianMeasure,
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
    withDensity_apply _ hU.measurableSet,
    setLIntegral_pos_iff (measurable_properComplexGaussianPDF _ _)]
  have hsupp : Function.support (properComplexGaussianPDF (0 : σ → ℂ) 1) = Set.univ := by
    ext z
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    exact (properComplexGaussianPDF_pos 0 z Matrix.PosDef.one).ne'
  rw [hsupp, Set.univ_inter]
  let e := complexToRealEuclidean σ
  have hmp : MeasurePreserving e volume volume := volume_preserving_complexToRealEuclidean
  have him_open : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have him_pos : 0 < volume (e '' U) := him_open.measure_pos volume (hUne.image e)
  have hpre : e ⁻¹' (e '' U) = U := e.injective.preimage_image U
  have hmeas_im : MeasurableSet (e '' U) := him_open.measurableSet
  rw [← hpre, hmp.measure_preimage hmeas_im.nullMeasurableSet]
  exact him_pos

private lemma tendsto_apolarNorm_pow_root_atTop_fintype {σ : Type*} [Finite σ]
    {P : MvPolynomial σ ℂ} (hk : 1 ≤ P.totalDegree) :
    Filter.Tendsto (fun s : ℕ ↦ apolarNorm (P ^ s) ^ ((s : ℝ)⁻¹)) Filter.atTop Filter.atTop := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [Filter.tendsto_atTop_atTop]
  intro C
  let M : ℝ := max (2 * C) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨z₁, hz₁⟩ := exists_eval_gt_of_totalDegree_pos hk M
  let U : Set (σ → ℂ) := {z : σ → ℂ | M < ‖eval z P‖}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_norm.comp (MvPolynomial.continuous_eval (p := P)))
  have hU_ne : U.Nonempty := ⟨z₁, hz₁⟩
  let γ := bargmannFockMeasure σ
  have hγU_pos : 0 < γ U := bargmannFockMeasure_pos_of_isOpen hU_open hU_ne
  let δ : ℝ := (γ U).toReal
  have hγU_ne_top : γ U ≠ ⊤ := measure_ne_top γ U
  have hδ_pos : 0 < δ := ENNReal.toReal_pos hγU_pos.ne' hγU_ne_top
  have h_lim : Filter.Tendsto (fun s : ℕ ↦ δ ^ ((2 * (s : ℝ))⁻¹)) Filter.atTop (𝓝 (1 : ℝ)) := by
    have h_exp : Filter.Tendsto (fun s : ℕ ↦ (2 * (s : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
    simpa only [Real.rpow_zero] using
      (Filter.Tendsto.rpow tendsto_const_nhds h_exp (Or.inl hδ_pos.ne'))
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (h_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max S 1, fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  have hsS : S ≤ s := le_trans (le_max_left _ _) hs
  have hδ_half : (1 / 2 : ℝ) ≤ δ ^ ((2 * (s : ℝ))⁻¹) := hS s hsS
  have hpow_int : apolarNorm (P ^ s) ^ 2 = ∫ z, ‖eval z P‖ ^ (2 * s) ∂γ := by
    rw [(apolarNorm_sq_eq_integral_bargmannFockMeasure (P ^ s)).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [map_pow, norm_pow, ← pow_mul, mul_comm s 2]
  have hf_int : Integrable (fun z ↦ ‖eval z P‖ ^ (2 * s)) γ := by
    have hcon : (fun z ↦ ‖eval z P‖ ^ (2 * s)) = fun z ↦ ‖eval z (P ^ s)‖ ^ 2 := by
      ext z; rw [map_pow, norm_pow, ← pow_mul, mul_comm s 2]
    rw [hcon]
    exact (apolarNorm_sq_eq_integral_bargmannFockMeasure (P ^ s)).1
  have hset_le : ∫ z in U, (M ^ (2 * s) : ℝ) ∂γ ≤ ∫ z, ‖eval z P‖ ^ (2 * s) ∂γ := by
    calc ∫ z in U, (M ^ (2 * s) : ℝ) ∂γ
        ≤ ∫ z in U, ‖eval z P‖ ^ (2 * s) ∂γ := by
          refine setIntegral_mono_on (integrableOn_const (hs := hγU_ne_top))
            hf_int.integrableOn hU_open.measurableSet fun z hz ↦ ?_
          exact pow_le_pow_left₀ hM_pos.le (le_of_lt hz) (2 * s)
      _ ≤ ∫ z, ‖eval z P‖ ^ (2 * s) ∂γ :=
          setIntegral_le_integral hf_int
            (Filter.Eventually.of_forall fun z ↦ pow_nonneg (norm_nonneg _) _)
  have hconst_int : ∫ _ in U, (M ^ (2 * s) : ℝ) ∂γ = δ * M ^ (2 * s) := by
    rw [setIntegral_const, smul_eq_mul]
    rfl
  have hlower : δ * M ^ (2 * s) ≤ apolarNorm (P ^ s) ^ 2 := by
    rw [hpow_int, ← hconst_int]
    exact hset_le
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hs1)
  have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hrpow_le : (δ * M ^ (2 * s)) ^ ((2 * (s : ℝ))⁻¹) ≤
      (apolarNorm (P ^ s) ^ 2) ^ ((2 * (s : ℝ))⁻¹) :=
    Real.rpow_le_rpow (mul_nonneg hδ_pos.le (pow_nonneg hM_pos.le _)) hlower
      (inv_nonneg.mpr h2s_pos.le)
  have hlhs_simp : (δ * M ^ (2 * s)) ^ ((2 * (s : ℝ))⁻¹) = δ ^ ((2 * (s : ℝ))⁻¹) * M := by
    rw [Real.mul_rpow hδ_pos.le (pow_nonneg hM_pos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hM_pos.le]
    have hexp : ((2 * s : ℕ) : ℝ) * (2 * (s : ℝ))⁻¹ = 1 := by
      push_cast
      exact mul_inv_cancel₀ h2s_pos.ne'
    rw [hexp, Real.rpow_one]
  have hrhs_simp : (apolarNorm (P ^ s) ^ 2) ^ ((2 * (s : ℝ))⁻¹) =
      apolarNorm (P ^ s) ^ ((s : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast (apolarNorm (P ^ s)) 2, ← Real.rpow_mul (apolarNorm_nonneg _)]
    congr 1
    push_cast
    field_simp [hs_pos.ne']
  rw [hlhs_simp, hrhs_simp] at hrpow_le
  calc C ≤ M / 2 := by linarith [le_max_left (2 * C) 1]
    _ = (1 / 2 : ℝ) * M := by ring
    _ ≤ δ ^ ((2 * (s : ℝ))⁻¹) * M := mul_le_mul_of_nonneg_right hδ_half hM_pos.le
    _ ≤ apolarNorm (P ^ s) ^ ((s : ℝ)⁻¹) := hrpow_le

/-- For every polynomial `P` of total degree `k ≥ 1`, `lim_{s → ∞} ‖P^s‖_a^{1/s} = ∞`. -/
theorem tendsto_apolarNorm_pow_root_atTop {σ : Type*} {P : MvPolynomial σ ℂ}
    (hk : 1 ≤ P.totalDegree) :
    Filter.Tendsto (fun s : ℕ ↦ apolarNorm (P ^ s) ^ ((s : ℝ)⁻¹)) Filter.atTop Filter.atTop := by
  obtain ⟨p, hp⟩ := exists_rename_coe_vars_eq P
  have hp_deg : 1 ≤ p.totalDegree := by
    have hdeg_eq : (rename (Subtype.val : P.vars → σ) p).totalDegree = p.totalDegree := by
      classical
      refine le_antisymm (totalDegree_rename_le _ p) ?_
      refine Finset.sup_le fun α hα ↦ ?_
      have hα_in : Finsupp.mapDomain (Subtype.val : P.vars → σ) α ∈
          (rename (Subtype.val : P.vars → σ) p).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ Subtype.val_injective]
        exact mem_support_iff.mp hα
      have hle := le_totalDegree hα_in
      change (Finsupp.mapDomain (Subtype.val : P.vars → σ) α).degree ≤
        (rename (Subtype.val : P.vars → σ) p).totalDegree at hle
      rwa [Finsupp.degree_mapDomain] at hle
    rw [← hp] at hk
    rwa [hdeg_eq] at hk
  have heq : (fun s : ℕ ↦ apolarNorm (P ^ s) ^ ((s : ℝ)⁻¹)) =
      fun s : ℕ ↦ apolarNorm (p ^ s) ^ ((s : ℝ)⁻¹) := by
    ext s
    conv_lhs => rw [← hp]
    rw [← map_pow, apolarNorm_rename_injective Subtype.val_injective]
  rw [heq]
  exact tendsto_apolarNorm_pow_root_atTop_fintype hp_deg

end IteratedPowers

end Papers.arxiv_2403_10584
