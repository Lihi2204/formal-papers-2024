module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Butzek, Peter Eichelsbacher,
   "Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes",
   arXiv:2409.09439, https://arxiv.org/abs/2409.09439, DOI: https://doi.org/10.1214/26-ejp1607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.Rademacher.SecondOrderPoincare
public import PaperLib.Probability.PointProcess.SecondOrderPoincare
public import Papers.arxiv_2409_09439.SteinPrelims

/-!
# Non-Uniform Second-Order Poincaré Berry–Esseen Bounds (Section 4)

Formalization of Section 4 ("Non-uniform bounds of Poincaré-type", `main.tex:704-813`) of Butzek
and Eichelsbacher (`arXiv:2409.09439`):

* **`theorem_4_1`, `theorem_4_1_combined`, `theorem_4_1_exists`, `exists_theorem_4_1_witness`**:
  Theorem 4.1 (`\label{Poissonmain2}`, `main.tex:728-758`), non-uniform second-order Poincaré
  Berry–Esseen bound for Poisson functionals in terms of `A₁, …, A₅` (omitting the classical
  Last–Peccati–Schulte `γ₃, γ₄` terms as noted in Remark 4.2, `main.tex:760-769`).
* **`theorem_4_3`, `theorem_4_3_combined`, `theorem_4_3_exists`, `exists_theorem_4_3_witness`**:
  Theorem 4.3 (`\label{Rademachermain2}`, `main.tex:774-812`), non-uniform second-order Poincaré
  Berry–Esseen bound for Rademacher functionals in terms of `B₁, …, B₅` (without the redundant
  Sobolev hypothesis `F f_z(F) + 1_{F > z} ∈ D^{1,2}`).

## Implementation Notes

* In Theorems 4.1 and 4.3 (`main.tex:740, 790`), the constant `C` depends on both `k ∈ ℕ` and the
  `2k`-th moment bound `M ≥ 𝔼[F^{2k}]`; both `steinIndicatorDerivMomentConst k M` and
  `steinIndicatorFactorMomentConst k M` are tracked explicitly.
* Because `.toReal` in Lean maps `⊤` to `0`, real-valued second-order bounds explicitly guard
  `A₁ENN..A₅ENN ≠ ⊤` (resp. `B₁ENN..B₅ENN ≠ ⊤`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2409_09439

/-! ### Theorem 4.1: Non-Uniform Second-Order Poincaré Bound for Poisson Functionals -/

private lemma poisson_nonuniform_split {X : Type*} [MeasurableSpace X] {Λ : Measure X}
    [SigmaFinite Λ] {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F)
    (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    {c1 c2 : ℝ} (z : ℝ)
    (hd1 : ∫ μ, |steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ)|
      ∂Λ.poissonLaw ≤ c1)
    (hd_pos : 0 ≤ z → ∫ μ, |steinIndicatorFactor z (F μ) * K μ| ∂Λ.poissonLaw ≤ c2)
    (hd_neg : z ≤ 0 → ∫ μ, |(F μ * steinIndicatorSol z (F μ) -
      (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ| ∂Λ.poissonLaw ≤ c2) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤ c1 + c2 := by
  let P := Λ.poissonLaw
  have hK_m : MemLp K 2 P := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  have hKm : Measurable K := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.1
  have hint_upper : Integrable (fun μ ↦ steinUpperFactor z (F μ) * K μ) P :=
    ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
      (((measurable_steinUpperFactor z).comp hF.measurable).mul hKm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_steinUpperFactor_le_two z (F μ)) (abs_nonneg _))
  have hdecomp := abs_measureReal_le_sub_cdf_le_poisson_stein_decomp hF hF0 hdiv z
  rcases le_or_gt 0 z with hz | hz
  · have hm : Integrable (fun μ ↦ |steinIndicatorFactor z (F μ) * K μ|) P :=
      ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
        (continuous_abs.measurable.comp
          (((measurable_steinIndicatorFactor z).comp hF.measurable).mul hKm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun μ ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_steinIndicatorFactor_le_two z (F μ))
            (abs_nonneg _))
    exact hdecomp.1.trans (add_le_add hd1
      ((integral_mono hint_upper hm fun μ ↦ by
        rw [steinUpperFactor_eq_steinIndicatorFactor_of_nonneg hz]; exact le_abs_self _).trans
          (hd_pos hz)))
  · have hK_int : Integrable (fun μ ↦ (F μ * steinIndicatorSol z (F μ) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ) P := by
      rw [show (fun μ ↦ (F μ * steinIndicatorSol z (F μ) -
            (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ) =
          fun μ ↦ steinUpperFactor z (F μ) * K μ - K μ by
        ext μ; rw [steinUpperFactor_eq_sub_indicator_Iic]; ring]
      exact hint_upper.sub (hK_m.integrable one_le_two)
    have hm_abs : Integrable (fun μ ↦ |(F μ * steinIndicatorSol z (F μ) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ|) P := by
      have hm : Measurable fun w ↦
          w * steinIndicatorSol z w - (Set.Iic z).indicator (1 : ℝ → ℝ) w :=
        (measurable_id.mul (measurable_steinIndicatorSol z)).sub
          (measurable_const.indicator measurableSet_Iic)
      refine ((hK_m.integrable one_le_two).abs.const_mul 2).mono'
        (continuous_abs.measurable.comp ((hm.comp hF.measurable).mul hKm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun μ ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
      have hind : |(Set.Iic z).indicator (1 : ℝ → ℝ) (F μ)| ≤ 1 := by
        by_cases h : F μ ≤ z <;> simp [h]
      linarith [abs_mul_steinIndicatorSol_le_one z (F μ)]
    exact hdecomp.2.trans (add_le_add hd1
      ((integral_mono hK_int hm_abs fun _ ↦ le_abs_self _).trans (hd_neg hz.le)))

/-- **Theorem 4.1 (`\label{Poissonmain2}`, `main.tex:728-758`, Two-Term Pre-Factor Form)**:
for centered unit-variance `F ∈ InPoissonSobolev Λ` with `∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M`,
Skorokhod divergence `K`, and finite second-order integrals `A₁..A₅`, bounds
`|(Λ.poissonLaw).real {μ | F μ ≤ z} - Φ(z)|` with `(1 + |z|)⁻ᵏ` decay and without the `γ₃, γ₄`
terms of Last, Peccati, and Schulte (2016) (Remark 4.2, `main.tex:760-769`). -/
theorem theorem_4_1 {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤) (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤) (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun μ ↦ F μ ^ (2 * k)) Λ.poissonLaw)
    (hM : ∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M) (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          (2 * Real.sqrt (poissonSecondOrderA1 Λ F) +
            Real.sqrt (poissonSecondOrderA2 Λ F)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          (Real.sqrt (poissonSecondOrderA3 Λ F) +
            Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) := by
  have hW_mem := memLp_one_sub_steinWeight_of_secondOrderPoincare_ne_top
    Λ F hF hmean hvar hA1 hA2
  have hK_mem : MemLp K 2 Λ.poissonLaw := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  have h1 := sqrt_integral_one_sub_steinWeight_sq_le_secondOrderPoincare
    Λ F hF hmean hvar hA1 hA2
  have h2 := sqrt_integral_skorokhodDiv_sq_le_secondOrderPoincare
    Λ F hF hmean hvar K hdiv hA3 hA4 hA5
  have hd_nn : 0 ≤ steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k :=
    div_nonneg (steinIndicatorDerivMomentConst_nonneg k M) (by positivity)
  have hf_nn : 0 ≤ steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k :=
    div_nonneg (steinIndicatorFactorMomentConst_nonneg k M) (by positivity)
  refine poisson_nonuniform_split hF hmean hdiv z ?_ ?_ ?_
  · exact (integral_abs_steinIndicatorDeriv_mul_le_of_integral_pow_le
      hF.measurable.aemeasurable hW_mem hint hM z).trans (mul_le_mul_of_nonneg_left h1 hd_nn)
  · intro _
    exact (integral_abs_steinIndicatorFactor_mul_le_of_integral_pow_le
      hF.measurable.aemeasurable hK_mem hint hM z).trans (mul_le_mul_of_nonneg_left h2 hf_nn)
  · intro hz
    exact (integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_integral_pow_le
      hF.measurable.aemeasurable hK_mem hint hM hz).trans (mul_le_mul_of_nonneg_left h2 hf_nn)

/-- **Theorem 4.1 (`\label{Poissonmain2}`, `main.tex:739`, Combined Single-Prefactor Form)**:
combines both Stein prefactors into `max (steinIndicatorDerivMomentConst k M)
(steinIndicatorFactorMomentConst k M) / (1 + |z|) ^ k`. -/
theorem theorem_4_1_combined {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤) (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤) (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun μ ↦ F μ ^ (2 * k)) Λ.poissonLaw)
    (hM : ∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M) (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
          (1 + |z|) ^ k) *
        (2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) +
          Real.sqrt (poissonSecondOrderA3 Λ F) +
          Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) := by
  have hb := theorem_4_1 hF hmean hvar hdiv hA1 hA2 hA3 hA4 hA5 hint hM z
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M)
  have hd : steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hf : steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  refine hb.trans ?_
  calc (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          (2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          (Real.sqrt (poissonSecondOrderA3 Λ F) +
            Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F))
      ≤ (C / (1 + |z|) ^ k) *
          (2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F)) +
        (C / (1 + |z|) ^ k) *
          (Real.sqrt (poissonSecondOrderA3 Λ F) +
            Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) :=
        add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
          (mul_le_mul_of_nonneg_right hf (by positivity))
    _ = (C / (1 + |z|) ^ k) *
          (2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) +
            Real.sqrt (poissonSecondOrderA3 Λ F) +
            Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) := by ring

/-! ### Theorem 4.3: Non-Uniform Second-Order Poincaré Bound for Rademacher Functionals -/

/-- **Theorem 4.3 (`\label{Rademachermain2}`, `main.tex:774-812`, Two-Term Pre-Factor Form)**:
non-uniform second-order Poincaré Berry–Esseen bound for centered unit-variance Rademacher
functionals `F ∈ InRademacherSobolev p` in terms of `B₁..B₅` (established without the redundant
Sobolev assumption `F f_z(F) + 1_{F > z} ∈ D^{1,2}`). -/
theorem theorem_4_3 {p : ℕ → ℝ} (hp : ∀ j, p j ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
        |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (hB4 : rademacherSecondOrderB4ENN p F ≠ ⊤)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p))
    (hM : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
            (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          (2 * Real.sqrt (rademacherSecondOrderB3 p F) +
            2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
            2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) :=
  rademacher_secondOrderPoincare_of_integral_pow_le
    hp hF hmean hvar hdiv hB1 hB2 hB3 hB4 hB5 hint hM z

/-- **Theorem 4.3 (`\label{Rademachermain2}`, `main.tex:790`, Combined Single-Prefactor Form)**:
combines both Stein prefactors into `max (steinIndicatorDerivMomentConst k M)
(steinIndicatorFactorMomentConst k M) / (1 + |z|) ^ k`. -/
theorem theorem_4_3_combined {p : ℕ → ℝ} (hp : ∀ j, p j ∈ Set.Ioo 0 1) {F K : (ℕ → ℝ) → ℝ}
    (hF : InRademacherSobolev p F) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hvar : Var[F; rademacherSeqLaw p] = 1)
    (hdiv : HasRademacherDiv p
      (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
        |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K)
    (hB1 : rademacherSecondOrderB1ENN p F ≠ ⊤) (hB2 : rademacherSecondOrderB2ENN p F ≠ ⊤)
    (hB3 : rademacherSecondOrderB3ENN p F ≠ ⊤) (hB4 : rademacherSecondOrderB4ENN p F ≠ ⊤)
    (hB5 : rademacherSecondOrderB5ENN p F ≠ ⊤) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p))
    (hM : ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M) (z : ℝ) :
    |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
          (1 + |z|) ^ k) *
        ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
          (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F) +
          2 * Real.sqrt (rademacherSecondOrderB3 p F) +
          2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
          2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) := by
  have hb := theorem_4_3 hp hF hmean hvar hdiv hB1 hB2 hB3 hB4 hB5 hint hM z
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M)
  have hd : steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hf : steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  refine hb.trans ?_
  calc (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) *
          ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
            (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F)) +
        (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) *
          (2 * Real.sqrt (rademacherSecondOrderB3 p F) +
            2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
            2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F))
      ≤ (C / (1 + |z|) ^ k) *
          ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
            (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F)) +
        (C / (1 + |z|) ^ k) *
          (2 * Real.sqrt (rademacherSecondOrderB3 p F) +
            2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
            2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) :=
        add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
          (mul_le_mul_of_nonneg_right hf (by positivity))
    _ = (C / (1 + |z|) ^ k) *
          ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
            (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F) +
            2 * Real.sqrt (rademacherSecondOrderB3 p F) +
            2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
            2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) := by ring

/-- **Existential Form of Theorem 4.1 (`\label{Poissonmain2}`, `main.tex:739`)**:
for every `k : ℕ` and `M : ℝ`, there exists `C > 0` such that every centered unit-variance
Poisson functional `F ∈ InPoissonSobolev Λ` with `∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M` and
finite second-order integrals `A₁..A₅` satisfies the non-uniform Berry–Esseen bound with
prefactor `C / (1 + |z|) ^ k`. -/
theorem theorem_4_1_exists (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ]
      (F K : Measure X → ℝ), InPoissonSobolev Λ F → ∫ μ, F μ ∂Λ.poissonLaw = 0 →
      Var[F; Λ.poissonLaw] = 1 →
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K →
      poissonSecondOrderA1ENN Λ F ≠ ⊤ → poissonSecondOrderA2ENN Λ F ≠ ⊤ →
      poissonSecondOrderA3ENN Λ F ≠ ⊤ → poissonSecondOrderA4ENN Λ F ≠ ⊤ →
      poissonSecondOrderA5ENN Λ F ≠ ⊤ →
      Integrable (fun μ ↦ F μ ^ (2 * k)) Λ.poissonLaw →
      ∫ μ, F μ ^ (2 * k) ∂Λ.poissonLaw ≤ M →
      ∀ z : ℝ, |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (C / (1 + |z|) ^ k) *
          (2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) +
            Real.sqrt (poissonSecondOrderA3 Λ F) +
            Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) := by
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) + 1
  have hC_pos : 0 < C := by
    have := steinIndicatorDerivMomentConst_nonneg k M
    have hle : steinIndicatorDerivMomentConst k M ≤
        max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) :=
      le_max_left _ _
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun F K hF hmean hvar hdiv hA1 hA2 hA3 hA4 hA5 hint hM z ↦ ?_⟩
  have hbase := theorem_4_1_combined hF hmean hvar hdiv hA1 hA2 hA3 hA4 hA5 hint hM z
  have hle : max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
      (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- **Joint-Hypothesis Non-Vacuity Witness for Theorem 4.1 (`main.tex:728-758`)**:
on `Λ = volume.restrict (Icc (0 : ℝ) 1)`, the centered unit-rate Poisson count
`F μ = (∫ x, (Icc (0 : ℝ) 1).indicator 1 x ∂μ) - 1` with `K = F`, `k = 1`, and `M = 1` satisfies
all hypotheses of `theorem_4_1`. -/
theorem exists_theorem_4_1_witness :
    let Λ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let F : Measure ℝ → ℝ := fun μ ↦ (∫ x, (Icc (0 : ℝ) 1).indicator 1 x ∂μ) - 1
    InPoissonSobolev Λ F ∧
      ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧
      Var[F; Λ.poissonLaw] = 1 ∧
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) F ∧
      poissonSecondOrderA1ENN Λ F ≠ ⊤ ∧
      poissonSecondOrderA2ENN Λ F ≠ ⊤ ∧
      poissonSecondOrderA3ENN Λ F ≠ ⊤ ∧
      poissonSecondOrderA4ENN Λ F ≠ ⊤ ∧
      poissonSecondOrderA5ENN Λ F ≠ ⊤ ∧
      Integrable (fun μ ↦ F μ ^ (2 * 1)) Λ.poissonLaw ∧
      ∫ μ, F μ ^ (2 * 1) ∂Λ.poissonLaw ≤ 1 := by
  intro Λ F
  obtain ⟨hF, hmean, hvar, _, hA1, hA2, hA3, hA4, hA5, _, _, _, _, _, hdiv, _⟩ :=
    exists_poisson_secondOrderPoincare_unit_witness_real
  have hint : Integrable (fun μ ↦ F μ ^ (2 * 1)) Λ.poissonLaw := by
    dsimp only [Λ, F]
    rw [mul_one]
    exact hF.memLp.integrable_sq
  have hM : ∫ μ, F μ ^ (2 * 1) ∂Λ.poissonLaw ≤ 1 := by
    have hsq : ∫ μ, F μ ^ 2 ∂Λ.poissonLaw = 1 := by
      dsimp only [Λ, F]
      have hv := variance_eq_sub hF.memLp
      rw [hvar, hmean] at hv
      dsimp only [Pi.pow_apply] at hv
      linarith
    rw [mul_one]
    exact hsq.le
  exact ⟨hF, hmean, hvar, hdiv,
    by dsimp only [Λ, F]; rw [hA1]; exact ENNReal.zero_ne_top,
    by dsimp only [Λ, F]; rw [hA2]; exact ENNReal.zero_ne_top,
    by dsimp only [Λ, F]; rw [hA3]; norm_num,
    by dsimp only [Λ, F]; rw [hA4]; exact ENNReal.zero_ne_top,
    by dsimp only [Λ, F]; rw [hA5]; exact ENNReal.zero_ne_top,
    hint, hM⟩

/-- **Existential Form of Theorem 4.3 (`\label{Rademachermain2}`, `main.tex:790`)**:
for every `k : ℕ` and `M : ℝ`, there exists `C > 0` such that every centered unit-variance
Rademacher functional `F ∈ InRademacherSobolev p` with
`∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M` and finite second-order quantities `B₁..B₅`
satisfies the non-uniform Berry–Esseen bound with prefactor `C / (1 + |z|) ^ k`. -/
theorem theorem_4_3_exists (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {p : ℕ → ℝ}, (∀ j, p j ∈ Set.Ioo 0 1) →
      ∀ (F K : (ℕ → ℝ) → ℝ), InRademacherSobolev p F →
        ∫ x, F x ∂(rademacherSeqLaw p) = 0 →
        Var[F; rademacherSeqLaw p] = 1 →
        HasRademacherDiv p
          (fun j x ↦ (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
            |rademacherGrad p j (rademacherPseudoInvOU p F) x|) K →
        rademacherSecondOrderB1ENN p F ≠ ⊤ →
        rademacherSecondOrderB2ENN p F ≠ ⊤ →
        rademacherSecondOrderB3ENN p F ≠ ⊤ →
        rademacherSecondOrderB4ENN p F ≠ ⊤ →
        rademacherSecondOrderB5ENN p F ≠ ⊤ →
        Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p) →
        ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ M →
        ∀ z : ℝ, |(rademacherSeqLaw p).real {x | F x ≤ z} - cdf (gaussianReal 0 1) z| ≤
          (C / (1 + |z|) ^ k) *
            ((Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p F) +
              (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p F) +
              2 * Real.sqrt (rademacherSecondOrderB3 p F) +
              2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p F) +
              2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p F)) := by
  let C := max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) + 1
  have hC_pos : 0 < C := by
    have := steinIndicatorDerivMomentConst_nonneg k M
    have hle : steinIndicatorDerivMomentConst k M ≤
        max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) :=
      le_max_left _ _
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun hp F K hF hmean hvar hdiv hB1 hB2 hB3 hB4 hB5 hint hM z ↦ ?_⟩
  have hbase := theorem_4_3_combined hp hF hmean hvar hdiv hB1 hB2 hB3 hB4 hB5 hint hM z
  have hle : max (steinIndicatorDerivMomentConst k M) (steinIndicatorFactorMomentConst k M) /
      (1 + |z|) ^ k ≤ C / (1 + |z|) ^ k :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- **Joint-Hypothesis Non-Vacuity Witness for Theorem 4.3 (`main.tex:774-812`)**:
for `p ≡ 1 / 2` and `F = rademacherStdCoord p 0`, `F ^ (2 * k) = 1` almost everywhere under
`rademacherSeqLaw p`, so `F` satisfies all hypotheses of `theorem_4_3` across every `k : ℕ` with
`M = 1`. -/
theorem exists_theorem_4_3_witness :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
    let u : ℕ → (ℕ → ℝ) → ℝ := fun j x ↦
      (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
        |rademacherGrad p j (rademacherPseudoInvOU p F) x|
    let K : (ℕ → ℝ) → ℝ := rademacherDiv p u
    (∀ j, p j ∈ Set.Ioo 0 1) ∧
      InRademacherSobolev p F ∧
      ∫ x, F x ∂(rademacherSeqLaw p) = 0 ∧
      Var[F; rademacherSeqLaw p] = 1 ∧
      HasRademacherDiv p u K ∧
      rademacherSecondOrderB1ENN p F ≠ ⊤ ∧
      rademacherSecondOrderB2ENN p F ≠ ⊤ ∧
      rademacherSecondOrderB3ENN p F ≠ ⊤ ∧
      rademacherSecondOrderB4ENN p F ≠ ⊤ ∧
      rademacherSecondOrderB5ENN p F ≠ ⊤ ∧
      ∀ k : ℕ, Integrable (fun x ↦ F x ^ (2 * k)) (rademacherSeqLaw p) ∧
        ∫ x, F x ^ (2 * k) ∂(rademacherSeqLaw p) ≤ 1 := by
  dsimp only
  let p : ℕ → ℝ := fun _ ↦ 1 / 2
  let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
  let u : ℕ → (ℕ → ℝ) → ℝ := fun j x ↦
    (Real.sqrt (p j * (1 - p j)))⁻¹ * rademacherGrad p j F x *
      |rademacherGrad p j (rademacherPseudoInvOU p F) x|
  let K : (ℕ → ℝ) → ℝ := rademacherDiv p u
  obtain ⟨hp, hF, hmean, hvar, hB1, hB2, hB3, hB4, hB5, _, _, _, _, _, _, _, hdiv, _⟩ :=
    rademacherSecondOrder_stdCoord_witness
  have : IsProbabilityMeasure (rademacherSeqLaw p) :=
    isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hae_sq : (fun x ↦ F x ^ 2) =ᵐ[rademacherSeqLaw p] fun _ ↦ (1 : ℝ) := by
    have hcoord := ae_coord_eq_one_or_neg_one_rademacherSeqMeasure
      (fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩) 0
    filter_upwards [hcoord] with x hx
    have hFx : F x = x 0 := by
      dsimp only [F]
      rw [rademacherStdCoord_apply]
      have hden : 2 * Real.sqrt ((1 - p 0) * p 0) = 1 := by
        rw [show (1 - p 0) * p 0 = (1 / 2 : ℝ) ^ 2 by norm_num [p],
          Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hden]; norm_num [p]
    rcases hx with hx1 | hx1 <;> simp [hFx, hx1]
  refine ⟨hp, hF, hmean, hvar, hdiv, ?_, ?_, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [hB1]; exact ENNReal.zero_ne_top
  · rw [hB2]; exact ENNReal.zero_ne_top
  · rw [hB3]; norm_num
  · rw [hB4]; exact ENNReal.zero_ne_top
  · rw [hB5]; exact ENNReal.zero_ne_top
  · have hae_pow : (fun x ↦ F x ^ (2 * k)) =ᵐ[rademacherSeqLaw p] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae_sq] with x hx
      rw [pow_mul, hx, one_pow]
    refine ⟨(integrable_const (1 : ℝ)).congr hae_pow.symm, ?_⟩
    rw [integral_congr_ae hae_pow, integral_const, probReal_univ, one_smul]

end Papers.arxiv_2409_09439

end
