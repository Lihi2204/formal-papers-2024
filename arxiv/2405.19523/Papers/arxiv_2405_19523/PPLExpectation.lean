module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v1), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.PredictionAndThinning
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Point Process Learning: Expectation Theory, Sharp Characterization, and Weight Bounds

This module formalizes Section 2.4.3 and Theorem 1 (`\label{thm:ExpectationPredErrs}`) of
Jansson and Cronie (`arXiv:2405.19523v1`), including the marked Georgii–Nguyen–Zessin relation
`IsMarkedPapangelouGNZ`, the pull-out compensator identity for marked and independent-thinning PPL
weights, the expectation formula for prediction errors, the sharp iff characterization of zero-mean
prediction errors via a countable generating $\pi$-system on `PointConfig S`, and the attractive,
repulsive, Poisson, and locally stable PPL-weight bounds.

## Main declarations

- `Papers.«arxiv-2405.19523».IsMarkedPapangelouGNZ`,
  `Papers.«arxiv-2405.19523».isMarkedPapangelouGNZ_of_indepFun_poisson`: marked validation GNZ
  predicate and non-vacuity witness for independent Poisson thinnings.
- `Papers.«arxiv-2405.19523».markedPPLWeight_mul_ae_eq_condExp`,
  `Papers.«arxiv-2405.19523».pplCompensator_ae_eq_condExp`: pull-out identification of the PPL
  compensator with conditional expectation given `X_T`.
- `Papers.«arxiv-2405.19523».integral_predictionError_eq`: expectation identity for
  $\mathbb{E}[\mathcal{I}_\xi^h(A; X^V, X^T)]$ (Theorem 1, part 1).
- `Papers.«arxiv-2405.19523».integral_testFun_mul_sub_eq_zero_of_ae_eq_condExp`,
  `Papers.«arxiv-2405.19523».integral_predictionError_eq_zero_of_ae_eq_condExp`: sufficiency of
  the conditional-expectation compensator for zero-mean prediction errors.
- `Papers.«arxiv-2405.19523».integral_predictionError_eq_zero_iff_ae_eq_condExp`,
  `Papers.«arxiv-2405.19523».integral_predictionError_eq_zero_iff_markedPPLWeight`,
  `Papers.«arxiv-2405.19523».integral_predictionError_eq_zero_iff_pplCompensator`: sharp iff
  characterizations of zero-mean prediction errors across all admissible test functions (Theorem 1,
  part 2).
- `Papers.«arxiv-2405.19523».markedPPLWeight_eq_pplWeight_of_indepThinning`,
  `Papers.«arxiv-2405.19523».pplWeight_eq_of_const_condIntensity`,
  `Papers.«arxiv-2405.19523».le_pplWeight_of_isAttractiveModel`,
  `Papers.«arxiv-2405.19523».pplWeight_le_of_isRepulsiveModel`,
  `Papers.«arxiv-2405.19523».condExp_le_of_isLocallyStableModel`,
  `Papers.«arxiv-2405.19523».pplCompensator_le_of_isLocallyStableModel`: Poisson, attractive,
  repulsive, and locally stable weight/compensator bounds.

## Source correspondence

- `main.tex` (`arXiv:2405.19523v1`), Section 2.4.3 (`\label{s:PPL}`),
  Theorem 1 (`\label{thm:ExpectationPredErrs}`, `\label{e:ExpectationInnovation}`,
  `\label{eq:theta0}`, `\label{eq:xi_Vlambda}`, `\label{e:PPLweights}`,
  `\label{e:PPLweightsIndThin}`).

## Formalization notes

- `main.tex:548,562` (Theorem 1) writes $\mathcal{I}_{\xi_\theta}^{h_\theta}(A; X^T, X^V)$
  instead of $\mathcal{I}_{\xi_\theta}^{h_\theta}(A; X^V, X^T)$, and the `iff` at `main.tex:562`
  omits universal quantification over test functions (for a single test function such as `h = 1`,
  compensators matching only the unconditional mean have zero expected prediction error; see
  `ErrataExamples.lean` and `README.md` under `## Formalization Notes`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

section MarkedGNZDef

variable {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] [MeasurableSpace S]

/-- **Marked validation Georgii–Nguyen–Zessin (GNZ) equation** for a training–validation pair
`(X_T, X_V)` with marked conditional intensity $\breve{\lambda}((u, 1) \mid \breve{X})$:
$\mathbb{E}[\sum_{x \in X^V \cap A} h(x; X^T)] =
\int_A \mathbb{E}[h(u; X^T)\breve{\lambda}((u, 1) \mid \breve{X})] \, \mathrm{d}\mu(u)$
for every bounded measurable window `A ⊆ S` and measurable integrable test function `h`. -/
def IsMarkedPapangelouGNZ (P : Measure Ω) (μ : Measure S)
    (X_T X_V : Ω → PointConfig S) (lamMarked : S → Ω → ℝ) : Prop :=
  ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
    ∀ ⦃h : S → PointConfig S → ℝ⦄,
      Measurable (Function.uncurry h) →
      Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P →
      Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P →
      Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * lamMarked u ω)
        (P.prod (μ.restrict A)) →
      ∫ ω, configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω)) ∂P =
        ∫ u in A, (∫ ω, h u (X_T ω) * lamMarked u ω ∂P) ∂μ

/-- Defining equation for `IsMarkedPapangelouGNZ`. -/
theorem isMarkedPapangelouGNZ_def (P : Measure Ω) (μ : Measure S)
    (X_T X_V : Ω → PointConfig S) (lamMarked : S → Ω → ℝ) :
    IsMarkedPapangelouGNZ P μ X_T X_V lamMarked =
      ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
        ∀ ⦃h : S → PointConfig S → ℝ⦄,
          Measurable (Function.uncurry h) →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P →
          Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * lamMarked u ω)
            (P.prod (μ.restrict A)) →
          ∫ ω, configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω)) ∂P =
            ∫ u in A, (∫ ω, h u (X_T ω) * lamMarked u ω ∂P) ∂μ := (rfl)

/-- Unfolding equivalence for `IsMarkedPapangelouGNZ`. -/
@[simp, grind =]
theorem isMarkedPapangelouGNZ_iff {P : Measure Ω} {μ : Measure S}
    {X_T X_V : Ω → PointConfig S} {lamMarked : S → Ω → ℝ} :
    IsMarkedPapangelouGNZ P μ X_T X_V lamMarked ↔
      ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
        ∀ ⦃h : S → PointConfig S → ℝ⦄,
          Measurable (Function.uncurry h) →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P →
          Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * lamMarked u ω)
            (P.prod (μ.restrict A)) →
          ∫ ω, configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω)) ∂P =
            ∫ u in A, (∫ ω, h u (X_T ω) * lamMarked u ω ∂P) ∂μ := Iff.rfl

end MarkedGNZDef

section MarkedGNZWitness

private lemma measurable_configWindowSum_comp_prod {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    {h : S → PointConfig S → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable fun q : PointConfig S × PointConfig S ↦
      configWindowSum A q.2 (fun u ↦ h u q.1) := by
  let F : PointConfig S × S → ℝ := fun p ↦ h p.2 p.1
  have hF : Measurable F := hh.comp measurable_swap
  have mk (g : PointConfig S × S → ℝ) (hg : Measurable g) :
      Measurable fun q : PointConfig S × PointConfig S ↦
        (∑' y : ↑(q.2.pts ∩ A), ENNReal.ofReal (g (q.1, y.1))).toReal :=
    ENNReal.measurable_toReal.comp
      (measurable_tsum_window_prod hAb hAm (ENNReal.measurable_ofReal.comp hg))
  rw [show (fun q : PointConfig S × PointConfig S ↦ configWindowSum A q.2 (fun u ↦ h u q.1)) =
      fun q ↦ (∑' y : ↑(q.2.pts ∩ A), ENNReal.ofReal (F (q.1, y.1))).toReal -
        (∑' y : ↑(q.2.pts ∩ A), ENNReal.ofReal (-F (q.1, y.1))).toReal from by
    ext ⟨xT, xV⟩
    have _ : Fintype ↑(xV.pts ∩ A) := (xV.finite_inter hAb).fintype
    rw [configWindowSum_def, tsum_fintype, tsum_fintype, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      exact (max_zero_sub_max_neg_zero_eq_self (F (xT, y.1))).symm]
  exact (mk F hF).sub (mk (-F) hF.neg)

/-- **Non-vacuity Poisson witness for `IsMarkedPapangelouGNZ`**: whenever `(X_T, X_V)` are
independent and `X_V` has law `poissonConfigMeasure zV μ` for a locally finite diffuse measure `μ`,
`(X_T, X_V)` satisfies `IsMarkedPapangelouGNZ` with constant marked conditional intensity
`(zV : ℝ)`. -/
theorem isMarkedPapangelouGNZ_of_indepFun_poisson {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S)
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ] (zV : ℝ≥0)
    {X_T X_V : Ω → PointConfig S} (hXT : Measurable X_T) (hXV : Measurable X_V)
    (hIndep : IndepFun X_T X_V P)
    (hLawV : HasLaw X_V (poissonConfigMeasure zV μ) P) :
    IsMarkedPapangelouGNZ P μ X_T X_V (fun _ _ ↦ (zV : ℝ)) := by
  rw [isMarkedPapangelouGNZ_iff]
  intro A hAb hAm h hhMeas hSumInt hSumAbsInt hProdMarked
  let νT : Measure (PointConfig S) := P.map X_T
  let νV : Measure (PointConfig S) := poissonConfigMeasure zV μ
  have _ : IsProbabilityMeasure νT :=
    (Measure.isProbabilityMeasure_map_iff hXT.aemeasurable).mpr inferInstance
  have hMapPair : P.map (fun ω ↦ (X_T ω, X_V ω)) = νT.prod νV := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXT.aemeasurable hXV.aemeasurable).mp hIndep,
      hLawV.map_eq]
  let G : PointConfig S × PointConfig S → ℝ := fun q ↦ configWindowSum A q.2 (fun u ↦ h u q.1)
  let G_abs : PointConfig S × PointConfig S → ℝ :=
    fun q ↦ configWindowSum A q.2 (fun u ↦ |h u q.1|)
  have hGm : Measurable G := measurable_configWindowSum_comp_prod hAb hAm hhMeas
  have hGabs_m : Measurable G_abs := measurable_configWindowSum_comp_prod (h := fun u x ↦ |h u x|)
    hAb hAm (continuous_abs.measurable.comp hhMeas)
  have hG_int : Integrable G (νT.prod νV) := by
    rw [← hMapPair]
    exact (integrable_map_measure hGm.aestronglyMeasurable
      (hXT.prodMk hXV).aemeasurable).mpr hSumInt
  have hGabs_int : Integrable G_abs (νT.prod νV) := by
    rw [← hMapPair]
    exact (integrable_map_measure hGabs_m.aestronglyMeasurable
      (hXT.prodMk hXV).aemeasurable).mpr hSumAbsInt
  have hMapTS : (P.prod (μ.restrict A)).map (Prod.map X_T id) = νT.prod (μ.restrict A) :=
    (Measure.map_prod_map P (μ.restrict A) hXT measurable_id).symm.trans (by rw [Measure.map_id])
  let K : PointConfig S × S → ℝ := fun p ↦ h p.2 p.1 * (zV : ℝ)
  have hKm : Measurable K := (hhMeas.comp measurable_swap).mul measurable_const
  have hK_int : Integrable K (νT.prod (μ.restrict A)) := by
    rw [← hMapTS]
    exact (integrable_map_measure hKm.aestronglyMeasurable
      ((hXT.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr hProdMarked
  have hK_abs_int : Integrable (fun p ↦ |K p|) (νT.prod (μ.restrict A)) := hK_int.abs
  have hGNZ_V := isPapangelouGNZ_iff.mp (isPapangelouGNZ_poissonConfigMeasure zV μ)
  have hae_xT : ∀ᵐ xT ∂νT,
      ∫ xV, G (xT, xV) ∂νV = ∫ u in A, h u xT * (zV : ℝ) ∂μ := by
    filter_upwards [hG_int.prod_right_ae, hGabs_int.prod_right_ae,
      hK_int.prod_right_ae, hK_abs_int.prod_right_ae] with xT hxG hxGabs hxK hxKabs
    have hconst_int : Integrable (fun _ : PointConfig S ↦ ∫ u in A, h u xT * (zV : ℝ) ∂μ) νV :=
      integrable_const _
    have hconst_abs_int :
        Integrable (fun _ : PointConfig S ↦ ∫ u in A, |h u xT * (zV : ℝ)| ∂μ) νV :=
      integrable_const _
    have heq := hGNZ_V hAb hAm (h := fun u _ ↦ h u xT)
      ((hhMeas.comp (measurable_id.prodMk measurable_const)).comp measurable_fst)
      hxG hxGabs hconst_int hconst_abs_int
    simpa [G, integral_const] using heq
  have hLHS : ∫ ω, configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω)) ∂P =
      ∫ xT, (∫ u in A, h u xT * (zV : ℝ) ∂μ) ∂νT := by
    calc ∫ ω, configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω)) ∂P
        = ∫ q, G q ∂(P.map (fun ω ↦ (X_T ω, X_V ω))) :=
          (integral_map (hXT.prodMk hXV).aemeasurable hGm.aestronglyMeasurable).symm
      _ = ∫ q, G q ∂(νT.prod νV) := by rw [hMapPair]
      _ = ∫ xT, ∫ xV, G (xT, xV) ∂νV ∂νT := integral_prod G hG_int
      _ = ∫ xT, (∫ u in A, h u xT * (zV : ℝ) ∂μ) ∂νT := integral_congr_ae hae_xT
  have hRHS : ∫ u in A, (∫ ω, h u (X_T ω) * (zV : ℝ) ∂P) ∂μ =
      ∫ xT, (∫ u in A, h u xT * (zV : ℝ) ∂μ) ∂νT := by
    calc ∫ u in A, (∫ ω, h u (X_T ω) * (zV : ℝ) ∂P) ∂μ
        = ∫ ω, (∫ u in A, h u (X_T ω) * (zV : ℝ) ∂μ) ∂P :=
          (integral_integral_swap hProdMarked).symm
      _ = ∫ xT, (∫ u in A, h u xT * (zV : ℝ) ∂μ) ∂νT := by
          have hm : StronglyMeasurable fun xT : PointConfig S ↦ ∫ u in A, h u xT * (zV : ℝ) ∂μ :=
            hKm.stronglyMeasurable.integral_prod_right
          exact (integral_map hXT.aemeasurable hm.aestronglyMeasurable).symm
  exact hLHS.trans hRHS.symm

end MarkedGNZWitness

section PointProcessLearning

variable {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] [MeasurableSpace S]

/-- Pull-out identity for general marked PPL weights: whenever $\lambda(u \mid X^T) = 0$ implies
$\breve{\lambda}((u, 1) \mid \breve{X}) = 0$, the product
$V_\theta(u, X^T, X^V) \lambda_\theta(u \mid X^T)$ agrees $P$-a.e. with
$\mathbb{E}[\breve{\lambda}((u, 1) \mid \breve{X}) \mid X^T]$. -/
theorem markedPPLWeight_mul_ae_eq_condExp (P : Measure Ω) (lamMarked : S → Ω → ℝ)
    (lam : S → PointConfig S → ℝ) (X_T : Ω → PointConfig S) (u : S)
    (hlamT : Measurable fun x : PointConfig S ↦ lam u x)
    (hQuotInt : Integrable (fun ω ↦ lamMarked u ω / lam u (X_T ω)) P)
    (hFullInt : Integrable (lamMarked u) P)
    (hzero : ∀ ω, lam u (X_T ω) = 0 → lamMarked u ω = 0) :
    (fun ω ↦ markedPPLWeight P lamMarked lam X_T u ω * lam u (X_T ω)) =ᵐ[P]
      P[lamMarked u | trainSigma X_T] := by
  have hcancel :
      ((fun ω ↦ lamMarked u ω / lam u (X_T ω)) * fun ω ↦ lam u (X_T ω)) = lamMarked u := by
    ext ω
    change (lamMarked u ω / lam u (X_T ω)) * lam u (X_T ω) = lamMarked u ω
    by_cases h0 : lam u (X_T ω) = 0
    · rw [h0, mul_zero, hzero ω h0]
    · exact div_mul_cancel₀ _ h0
  have hsm : StronglyMeasurable[trainSigma X_T] (fun ω ↦ lam u (X_T ω)) :=
    stronglyMeasurable_trainSigma_comp X_T hlamT
  have hProdInt :
      Integrable ((fun ω ↦ lamMarked u ω / lam u (X_T ω)) * fun ω ↦ lam u (X_T ω)) P := by
    rwa [hcancel]
  have hpull := condExp_mul_of_stronglyMeasurable_right (μ := P) hsm hProdInt hQuotInt
  rw [hcancel] at hpull
  filter_upwards [hpull] with ω hω
  rw [markedPPLWeight_def]
  exact hω.symm

/-- By the pull-out property of conditional expectation, whenever $\lambda_\theta(u \mid X^T) = 0$
implies $\lambda_\theta(u \mid X^T \cup X^V) = 0$, the PPL compensator density
$V_\theta(u) \lambda_\theta(u \mid X^T)$ is $P$-almost surely equal to
$p(u) \mathbb{E}[\lambda_\theta(u \mid X^T \cup X^V) \mid X^T]$. -/
theorem pplCompensator_ae_eq_condExp (P : Measure Ω) (lam : S → PointConfig S → ℝ) (p : S → ℝ)
    (X_T X_V : Ω → PointConfig S) (u : S)
    (hlamT : Measurable fun x : PointConfig S ↦ lam u x)
    (hQuotInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) P)
    (hFullInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω))) P)
    (hzero : ∀ ω, lam u (X_T ω) = 0 → lam u ((X_T ω).union (X_V ω)) = 0) :
    (fun ω ↦ pplCompensator P lam p X_T X_V u ω) =ᵐ[P]
      fun ω ↦ p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω := by
  have hcancel :
      ((fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) * fun ω ↦ lam u (X_T ω)) =
        fun ω ↦ lam u ((X_T ω).union (X_V ω)) := by
    ext ω
    change (lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) * lam u (X_T ω) = _
    by_cases h0 : lam u (X_T ω) = 0
    · rw [h0, mul_zero, hzero ω h0]
    · exact div_mul_cancel₀ _ h0
  have hsm : StronglyMeasurable[trainSigma X_T] (fun ω ↦ lam u (X_T ω)) :=
    stronglyMeasurable_trainSigma_comp X_T hlamT
  have hProdInt :
      Integrable ((fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) *
        fun ω ↦ lam u (X_T ω)) P := by
    rwa [hcancel]
  have hpull := condExp_mul_of_stronglyMeasurable_right (μ := P) hsm hProdInt hQuotInt
  rw [hcancel] at hpull
  filter_upwards [hpull] with ω hω
  rw [pplCompensator_def, pplWeight_def, mul_assoc]
  exact congrArg (p u * ·) hω.symm

/-- **Expectation of PPL prediction errors** (Theorem 1, part 1): given a training–validation split
$(X^V, X^T)$ whose validation points satisfy the marked Georgii–Nguyen–Zessin relation
`IsMarkedPapangelouGNZ` with $\breve{\lambda}((u, 1) \mid \breve{X})$ and whose marked and
compensator integrands are jointly integrable on `Ω × A`,
$\mathbb{E}[\mathcal{I}_{\xi_\theta}^{h_\theta}(A; X^V, X^T)] =
\int_A \mathbb{E}[h_\theta(u; X^T)(\breve{\lambda}_{\theta_0}((u, 1) \mid \breve{X}) -
\xi_\theta(u; X^T))] \, \mathrm{d}\mu(u)$. -/
theorem integral_predictionError_eq (P : Measure Ω) [SFinite P]
    (μ : Measure S) [SFinite μ]
    (X_T X_V : Ω → PointConfig S) (lamMarked : S → Ω → ℝ)
    (ξ h : S → PointConfig S → ℝ) (A : Set S)
    (hDisj : ∀ᵐ ω ∂P, Disjoint (X_V ω).pts (X_T ω).pts)
    (hMarkedGNZ : IsMarkedPapangelouGNZ P μ X_T X_V lamMarked)
    (hAb : IsBounded A) (hAm : MeasurableSet A)
    (hhMeas : Measurable (Function.uncurry h))
    (hSumInt : Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P)
    (hSumAbsInt : Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P)
    (hProdMarked :
      Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * lamMarked u ω)
        (P.prod (μ.restrict A)))
    (hProdInt :
      Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * ξ u (X_T ω))
        (P.prod (μ.restrict A))) :
    ∫ ω, predictionError μ ξ h A (X_V ω) (X_T ω) ∂P =
      ∫ u in A, (∫ ω, h u (X_T ω) * (lamMarked u ω - ξ u (X_T ω)) ∂P) ∂μ := by
  have hpred : (fun ω ↦ predictionError μ ξ h A (X_V ω) (X_T ω)) =ᵐ[P]
      fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω)) -
        ∫ u in A, h u (X_T ω) * ξ u (X_T ω) ∂μ :=
    hDisj.mono fun ω hω ↦ predictionError_of_disjoint μ ξ h A hω
  have hIntComp : Integrable (fun ω ↦ ∫ u in A, h u (X_T ω) * ξ u (X_T ω) ∂μ) P :=
    hProdInt.integral_prod_left
  have hOuterCompInt : IntegrableOn (fun u ↦ ∫ ω, h u (X_T ω) * ξ u (X_T ω) ∂P) A μ :=
    hProdInt.integral_prod_right
  have hOuterMarkedInt : IntegrableOn (fun u ↦ ∫ ω, h u (X_T ω) * lamMarked u ω ∂P) A μ :=
    hProdMarked.integral_prod_right
  have hFubini :
      ∫ ω, (∫ u in A, h u (X_T ω) * ξ u (X_T ω) ∂μ) ∂P =
        ∫ u in A, (∫ ω, h u (X_T ω) * ξ u (X_T ω) ∂P) ∂μ :=
    integral_integral_swap hProdInt
  have hGNZ := (isMarkedPapangelouGNZ_iff.mp hMarkedGNZ)
    hAb hAm hhMeas hSumInt hSumAbsInt hProdMarked
  have hCompAe : ∀ᵐ u ∂μ.restrict A, Integrable (fun ω ↦ h u (X_T ω) * ξ u (X_T ω)) P :=
    hProdInt.prod_left_ae
  have hMarkedAe : ∀ᵐ u ∂μ.restrict A, Integrable (fun ω ↦ h u (X_T ω) * lamMarked u ω) P :=
    hProdMarked.prod_left_ae
  rw [integral_congr_ae hpred, integral_sub hSumInt hIntComp, hGNZ, hFubini,
    ← integral_sub hOuterMarkedInt hOuterCompInt]
  refine integral_congr_ae ?_
  filter_upwards [hMarkedAe, hCompAe] with u hMarked_u hComp_u
  rw [← integral_sub hMarked_u hComp_u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  ring

/-- **Pointwise conditional expectation vanishing**: if the compensator density $\xi(u; X^T)$
is $P$-a.e. equal to the conditional expectation
$\mathbb{E}[\breve{\lambda}((u, 1) \mid \breve{X}) \mid X^T]$, then
$\mathbb{E}[h(u; X^T)(\breve{\lambda}((u, 1) \mid \breve{X}) - \xi(u; X^T))] = 0$ for every
measurable test function $h(u; \cdot)$ satisfying the product integrability conditions. -/
theorem integral_testFun_mul_sub_eq_zero_of_ae_eq_condExp (P : Measure Ω) [IsFiniteMeasure P]
    {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (lamMarked : S → Ω → ℝ) (ξ h : S → PointConfig S → ℝ) (u : S)
    (hξ : (fun ω ↦ ξ u (X_T ω)) =ᵐ[P] P[lamMarked u | trainSigma X_T])
    (hhMeas : Measurable (fun x : PointConfig S ↦ h u x))
    (hLamInt : Integrable (lamMarked u) P)
    (hMulLamInt : Integrable (fun ω ↦ h u (X_T ω) * lamMarked u ω) P)
    (hMulCompInt : Integrable (fun ω ↦ h u (X_T ω) * ξ u (X_T ω)) P) :
    ∫ ω, h u (X_T ω) * (lamMarked u ω - ξ u (X_T ω)) ∂P = 0 := by
  have hsm : StronglyMeasurable[trainSigma X_T] (fun ω ↦ h u (X_T ω)) :=
    stronglyMeasurable_trainSigma_comp X_T hhMeas
  have hae_mul : (fun ω ↦ h u (X_T ω) * ξ u (X_T ω)) =ᵐ[P]
      fun ω ↦ h u (X_T ω) * P[lamMarked u | trainSigma X_T] ω := by
    filter_upwards [hξ] with ω hω
    rw [hω]
  have hMulCondInt : Integrable (fun ω ↦ h u (X_T ω) * P[lamMarked u | trainSigma X_T] ω) P :=
    hMulCompInt.congr hae_mul
  have hae : (fun ω ↦ h u (X_T ω) * (lamMarked u ω - ξ u (X_T ω))) =ᵐ[P]
      fun ω ↦ h u (X_T ω) * lamMarked u ω - h u (X_T ω) * P[lamMarked u | trainSigma X_T] ω := by
    filter_upwards [hξ] with ω hω
    rw [hω, mul_sub]
  rw [integral_congr_ae hae, integral_sub hMulLamInt hMulCondInt, sub_eq_zero]
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hsm hMulLamInt hLamInt
  calc ∫ ω, h u (X_T ω) * lamMarked u ω ∂P
      = ∫ ω, P[fun ω' ↦ h u (X_T ω') * lamMarked u ω' | trainSigma X_T] ω ∂P :=
        (integral_condExp (trainSigma_le hXT)).symm
    _ = ∫ ω, h u (X_T ω) * P[lamMarked u | trainSigma X_T] ω ∂P :=
        integral_congr_ae hpull

/-- **Zero-mean property of PPL prediction errors**: if $\xi(u; X^T) =
\mathbb{E}[\breve{\lambda}((u, 1) \mid \breve{X}) \mid X^T]$ $P$-a.s. for $\mu$-a.e. $u \in A$,
then $\mathbb{E}[\mathcal{I}_\xi^h(A; X^V, X^T)] = 0$. -/
theorem integral_predictionError_eq_zero_of_ae_eq_condExp (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Measure S) [SFinite μ] {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) (lamMarked : S → Ω → ℝ)
    (ξ h : S → PointConfig S → ℝ) (A : Set S)
    (hDisj : ∀ᵐ ω ∂P, Disjoint (X_V ω).pts (X_T ω).pts)
    (hMarkedGNZ : IsMarkedPapangelouGNZ P μ X_T X_V lamMarked)
    (hAb : IsBounded A) (hAm : MeasurableSet A)
    (hhMeas : Measurable (Function.uncurry h))
    (hSumInt : Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P)
    (hSumAbsInt : Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P)
    (hProdMarked :
      Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * lamMarked u ω)
        (P.prod (μ.restrict A)))
    (hProdInt :
      Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * ξ u (X_T ω))
        (P.prod (μ.restrict A)))
    (hLamInt : ∀ᵐ u ∂μ.restrict A, Integrable (lamMarked u) P)
    (hξ : ∀ᵐ u ∂μ.restrict A, (fun ω ↦ ξ u (X_T ω)) =ᵐ[P] P[lamMarked u | trainSigma X_T]) :
    ∫ ω, predictionError μ ξ h A (X_V ω) (X_T ω) ∂P = 0 := by
  rw [integral_predictionError_eq P μ X_T X_V lamMarked ξ h A hDisj hMarkedGNZ hAb hAm hhMeas
    hSumInt hSumAbsInt hProdMarked hProdInt]
  have hCompAe : ∀ᵐ u ∂μ.restrict A, Integrable (fun ω ↦ h u (X_T ω) * ξ u (X_T ω)) P :=
    hProdInt.prod_left_ae
  have hMarkedAe : ∀ᵐ u ∂μ.restrict A, Integrable (fun ω ↦ h u (X_T ω) * lamMarked u ω) P :=
    hProdMarked.prod_left_ae
  have hae : (fun u ↦ ∫ ω, h u (X_T ω) * (lamMarked u ω - ξ u (X_T ω)) ∂P) =ᵐ[μ.restrict A]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hξ, hLamInt, hMarkedAe, hCompAe] with u hu hLam_u hMarked_u hComp_u
    exact integral_testFun_mul_sub_eq_zero_of_ae_eq_condExp P hXT lamMarked ξ h u hu
      (hhMeas.comp (measurable_const.prodMk measurable_id)) hLam_u hMarked_u hComp_u
  rw [integral_congr_ae hae, integral_zero]

omit [MeasurableSpace S] in
private lemma configWindowSum_const_right {A : Set S} (hAb : IsBounded A) (z : PointConfig S)
    (c : ℝ) :
    configWindowSum A z (fun _ ↦ c) = ((z.pts ∩ A).ncard : ℝ) * c := by
  rw [configWindowSum_eq_sum_windowFinset hAb, Finset.sum_const, nsmul_eq_mul,
    PointConfig.windowFinset_def, ← Set.ncard_eq_toFinset_card _ (z.finite_inter hAb)]

private lemma isPiSystem_preimage {α β : Type*} {f : α → β} {C : Set (Set β)}
    (hC : IsPiSystem C) : IsPiSystem (preimage f '' C) := by
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
  have hne' : (B₁ ∩ B₂).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨f a, ha⟩
  exact ⟨B₁ ∩ B₂, hC B₁ hB₁ B₂ hB₂ hne', rfl⟩

end PointProcessLearning

section MetricCharacterization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Sharp characterization of zero-mean PPL prediction errors** (Theorem 1, part 2): on a proper
metric Borel space `(S, μ)`, if `(X_T, X_V)` satisfies the marked GNZ identity
`IsMarkedPapangelouGNZ`, then $\mathbb{E}[\mathcal{I}_\xi^h(A; X^V, X^T)] = 0$ holds across all
admissible bounded-window $L^2$-regular test functions `(A, h)` if and only if
$\xi(u; X^T) = \mathbb{E}[\breve{\lambda}((u, 1) \mid \breve{X}) \mid X^T]$ $P$-a.e. for
$\mu$-a.e. $u \in S$. -/
theorem integral_predictionError_eq_zero_iff_ae_eq_condExp
    {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) (hXV : Measurable X_V) (lamMarked : S → Ω → ℝ)
    (ξ : S → PointConfig S → ℝ)
    (hDisj : ∀ᵐ ω ∂P, Disjoint (X_V ω).pts (X_T ω).pts)
    (hLamMeas : Measurable (Function.uncurry lamMarked))
    (hξMeas : Measurable (Function.uncurry ξ))
    (hValCountInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (fun ω ↦ (((X_V ω).pts ∩ A).ncard : ℝ)) P)
    (hLamProdInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (Function.uncurry fun ω u ↦ lamMarked u ω) (P.prod (μ.restrict A)))
    (hξProdInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (Function.uncurry fun ω u ↦ ξ u (X_T ω)) (P.prod (μ.restrict A)))
    (hLamInt : ∀ u, Integrable (lamMarked u) P)
    (hξInt : ∀ u, Integrable (fun ω ↦ ξ u (X_T ω)) P)
    (hMarkedGNZ : IsMarkedPapangelouGNZ P μ X_T X_V lamMarked) :
    (∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
        ∀ ⦃h : S → PointConfig S → ℝ⦄,
          Measurable (Function.uncurry h) →
          (∀ᵐ u ∂μ.restrict A, MemLp (fun ω ↦ h u (X_T ω)) 2 P) →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P →
          Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * lamMarked u ω)
            (P.prod (μ.restrict A)) →
          Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * ξ u (X_T ω))
            (P.prod (μ.restrict A)) →
          ∫ ω, predictionError μ ξ h A (X_V ω) (X_T ω) ∂P = 0) ↔
      ∀ᵐ u ∂μ, (fun ω ↦ ξ u (X_T ω)) =ᵐ[P] P[lamMarked u | trainSigma X_T] := by
  constructor
  · intro hZero
    obtain ⟨C, hC_count, hC_pi, hC_univ, hC_gen⟩ :=
      MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := PointConfig S)
    have hC_meas : ∀ B ∈ C, MeasurableSet B := fun B hB ↦ by
      rw [hC_gen]; exact MeasurableSpace.measurableSet_generateFrom hB
    have hStep : ∀ B ∈ C,
        ∀ᵐ u ∂μ, ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) *
          (lamMarked u ω - ξ u (X_T ω)) ∂P = 0 := by
      intro B hBC
      have hB : MeasurableSet B := hC_meas B hBC
      let h_B : S → PointConfig S → ℝ := fun _ x ↦ B.indicator (fun _ ↦ (1 : ℝ)) x
      have hhMeas : Measurable (Function.uncurry h_B) :=
        (measurable_const.indicator hB).comp measurable_snd
      have hB_ind_meas : Measurable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω)) :=
        (measurable_const.indicator hB).comp hXT
      have hg_all : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
          ∫ u in A, ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) *
            (lamMarked u ω - ξ u (X_T ω)) ∂P ∂μ = 0 := by
        intro A hAb hAm
        have hL2 : ∀ᵐ u ∂μ.restrict A, MemLp (fun ω ↦ h_B u (X_T ω)) 2 P :=
          Eventually.of_forall fun u ↦
            MemLp.of_bound hB_ind_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
              by_cases hω : X_T ω ∈ B <;> simp [h_B, hω])
        have hSum_eq : (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h_B x (X_T ω))) =
            fun ω ↦ (((X_V ω).pts ∩ A).ncard : ℝ) * B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) := by
          ext ω; exact configWindowSum_const_right hAb (X_V ω) _
        have hSumInt :
            Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h_B x (X_T ω))) P := by
          rw [hSum_eq]
          refine (hValCountInt hAb hAm).mono
            (((measurable_from_top.comp
              ((measurable_ncard_inter_of_isBounded hAb hAm).comp hXV)).mul
              hB_ind_meas).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc (((X_V ω).pts ∩ A).ncard : ℝ) * |B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω)|
              ≤ (((X_V ω).pts ∩ A).ncard : ℝ) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                by_cases hω : X_T ω ∈ B <;> simp [hω]
            _ ≤ ‖(((X_V ω).pts ∩ A).ncard : ℝ)‖ := by
              rw [mul_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hSumAbsInt :
            Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h_B x (X_T ω)|)) P := by
          have habs : (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h_B x (X_T ω)|)) =
              fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h_B x (X_T ω)) :=
            funext fun ω ↦ configWindowSum_congr fun x _ ↦
              abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          rwa [habs]
        have hProdInt : Integrable (Function.uncurry fun ω u ↦ h_B u (X_T ω) * ξ u (X_T ω))
            (P.prod (μ.restrict A)) := by
          refine (hξProdInt hAb hAm).mono ?_ (Eventually.of_forall fun p ↦ ?_)
          · exact ((hB_ind_meas.comp measurable_fst).mul
              (hξMeas.comp (measurable_snd.prodMk (hXT.comp measurable_fst)))).aestronglyMeasurable
          · simp only [Function.uncurry, h_B, Real.norm_eq_abs, abs_mul]
            calc |B.indicator (fun _ ↦ (1 : ℝ)) (X_T p.1)| * |ξ p.2 (X_T p.1)|
                ≤ 1 * |ξ p.2 (X_T p.1)| := by
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  by_cases hω : X_T p.1 ∈ B <;> simp [hω]
              _ = |ξ p.2 (X_T p.1)| := one_mul _
        have hProdMarked : Integrable
            (Function.uncurry fun ω u ↦ h_B u (X_T ω) * lamMarked u ω)
            (P.prod (μ.restrict A)) := by
          refine (hLamProdInt hAb hAm).mono ?_ (Eventually.of_forall fun p ↦ ?_)
          · exact ((hB_ind_meas.comp measurable_fst).mul
              (hLamMeas.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
          · simp only [Function.uncurry, h_B, Real.norm_eq_abs, abs_mul]
            calc |B.indicator (fun _ ↦ (1 : ℝ)) (X_T p.1)| * |lamMarked p.2 p.1|
                ≤ 1 * |lamMarked p.2 p.1| := by
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  by_cases hω : X_T p.1 ∈ B <;> simp [hω]
              _ = |lamMarked p.2 p.1| := one_mul _
        have hZ_B := hZero hAb hAm hhMeas hL2 hSumInt hSumAbsInt hProdMarked hProdInt
        have hEq := integral_predictionError_eq P μ X_T X_V lamMarked ξ h_B A hDisj hMarkedGNZ
          hAb hAm hhMeas hSumInt hSumAbsInt hProdMarked hProdInt
        rw [hZ_B] at hEq
        exact hEq.symm
      by_cases hneS : Nonempty S
      · obtain ⟨x₀⟩ := hneS
        have hRestr : ∀ n : ℕ,
            (fun u ↦ ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) *
              (lamMarked u ω - ξ u (X_T ω)) ∂P) =ᵐ[μ.restrict (Metric.closedBall x₀ n)]
              fun _ ↦ (0 : ℝ) := by
          intro n
          have hKb : IsBounded (Metric.closedBall x₀ n) := Metric.isBounded_closedBall
          have hKm : MeasurableSet (Metric.closedBall x₀ n) := measurableSet_closedBall
          have : IsFiniteMeasure (μ.restrict (Metric.closedBall x₀ n)) :=
            ⟨by simpa [Measure.restrict_apply_univ] using hKb.measure_lt_top⟩
          have hDiffProd : Integrable (Function.uncurry fun ω u ↦
              B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) * (lamMarked u ω - ξ u (X_T ω)))
              (P.prod (μ.restrict (Metric.closedBall x₀ n))) := by
            refine ((hLamProdInt hKb hKm).sub (hξProdInt hKb hKm)).mono ?_
              (Eventually.of_forall fun p ↦ ?_)
            · exact ((hB_ind_meas.comp measurable_fst).mul
                ((hLamMeas.comp (measurable_snd.prodMk measurable_fst)).sub
                  (hξMeas.comp (measurable_snd.prodMk
                    (hXT.comp measurable_fst))))).aestronglyMeasurable
            · simp only [Function.uncurry, Pi.sub_apply, Real.norm_eq_abs, abs_mul]
              calc |B.indicator (fun _ ↦ (1 : ℝ)) (X_T p.1)| * |lamMarked p.2 p.1 - ξ p.2 (X_T p.1)|
                  ≤ 1 * |lamMarked p.2 p.1 - ξ p.2 (X_T p.1)| := by
                    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                    by_cases hω : X_T p.1 ∈ B <;> simp [hω]
                _ = |lamMarked p.2 p.1 - ξ p.2 (X_T p.1)| := one_mul _
          have hOuterInt : Integrable (fun u ↦ ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) *
              (lamMarked u ω - ξ u (X_T ω)) ∂P) (μ.restrict (Metric.closedBall x₀ n)) :=
            hDiffProd.integral_prod_right
          refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
            (fun s _ _ ↦ hOuterInt.integrableOn) (fun s hs _ ↦ ?_)
          rw [Measure.restrict_restrict hs,
            hg_all (hKb.subset inter_subset_right) (hs.inter hKm)]
        rw [ae_iff]
        have huniv : {u | ¬ ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) *
            (lamMarked u ω - ξ u (X_T ω)) ∂P = 0} =
            ⋃ n : ℕ, {u | ¬ ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) *
              (lamMarked u ω - ξ u (X_T ω)) ∂P = 0} ∩ Metric.closedBall x₀ n := by
          rw [← Set.inter_iUnion, Metric.iUnion_closedBall_nat, Set.inter_univ]
        change μ {u | ¬ ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) *
          (lamMarked u ω - ξ u (X_T ω)) ∂P = 0} = 0
        rw [huniv, measure_iUnion_null_iff]
        intro n
        have hrn := hRestr n
        rw [EventuallyEq, ae_iff, Measure.restrict_apply₀'] at hrn
        · exact hrn
        · exact measurableSet_closedBall.nullMeasurableSet
      · have : IsEmpty S := not_nonempty_iff.mp hneS
        exact Eventually.of_forall fun u ↦ IsEmpty.elim this u
    have hAll : ∀ᵐ u ∂μ, ∀ B ∈ C,
        ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) * (lamMarked u ω - ξ u (X_T ω)) ∂P = 0 :=
      (ae_ball_iff hC_count).mpr hStep
    filter_upwards [hAll] with u hu
    have hIntDiff : Integrable (fun ω ↦ lamMarked u ω - ξ u (X_T ω)) P :=
      (hLamInt u).sub (hξInt u)
    have hSetInt_pi : ∀ s ∈ (preimage X_T '' C),
        ∫ ω in s, (lamMarked u ω - ξ u (X_T ω)) ∂P = 0 := by
      rintro _ ⟨B, hBC, rfl⟩
      have hB : MeasurableSet B := hC_meas B hBC
      have hXT_B : MeasurableSet (X_T ⁻¹' B) := hXT hB
      rw [← integral_indicator hXT_B]
      have hind : (X_T ⁻¹' B).indicator (fun ω ↦ lamMarked u ω - ξ u (X_T ω)) =
          fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X_T ω) * (lamMarked u ω - ξ u (X_T ω)) := by
        ext ω
        by_cases hω : X_T ω ∈ B <;> simp [hω]
      rw [hind]
      exact hu B hBC
    have hSetInt_all : ∀ (s : Set Ω), MeasurableSet[trainSigma X_T] s →
        ∫ ω in s, (lamMarked u ω - ξ u (X_T ω)) ∂P = 0 := by
      have hm_eq : trainSigma X_T = MeasurableSpace.generateFrom (preimage X_T '' C) := by
        rw [trainSigma_def, hC_gen, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.induction_on_inter hm_eq (isPiSystem_preimage hC_pi)
        (by simp) (fun s hs ↦ hSetInt_pi s hs) ?_ ?_
      · intro s hs hInt_s
        have hsm : MeasurableSet s := trainSigma_le hXT s hs
        have hUnivInt : ∫ ω in Set.univ, (lamMarked u ω - ξ u (X_T ω)) ∂P = 0 :=
          hSetInt_pi Set.univ ⟨Set.univ, hC_univ, rfl⟩
        rw [setIntegral_compl hsm hIntDiff, ← setIntegral_univ, hUnivInt, hInt_s, sub_self]
      · intro f hf_disj hf_m hf_int
        have hf_m0 : ∀ i, MeasurableSet (f i) := fun i ↦ trainSigma_le hXT (f i) (hf_m i)
        rw [integral_iUnion hf_m0 hf_disj hIntDiff.integrableOn]
        simp [hf_int]
    have hξu_meas : Measurable (fun x : PointConfig S ↦ ξ u x) :=
      hξMeas.comp (measurable_const.prodMk measurable_id)
    exact ae_eq_condExp_of_forall_setIntegral_eq (trainSigma_le hXT) (hLamInt u)
      (fun s _ _ ↦ (hξInt u).integrableOn)
      (fun s hs _ ↦ by
        have h0 := hSetInt_all s hs
        rw [integral_sub (hLamInt u).integrableOn (hξInt u).integrableOn, sub_eq_zero] at h0
        exact h0.symm)
      (stronglyMeasurable_trainSigma_comp X_T hξu_meas).aestronglyMeasurable
  · intro hξ A hAb hAm h hhMeas _ hSumInt hSumAbsInt hProdMarked hProdInt
    exact integral_predictionError_eq_zero_of_ae_eq_condExp P μ hXT X_V lamMarked ξ h A hDisj
      hMarkedGNZ hAb hAm hhMeas hSumInt hSumAbsInt hProdMarked hProdInt
      (ae_restrict_of_ae (Eventually.of_forall hLamInt)) (ae_restrict_of_ae hξ)

/-- **Sharp characterization in terms of `markedPPLWeight`** (Theorem 1, eq. `eq:theta0`):
whenever $\lambda(u \mid X^T) = 0 \implies \breve{\lambda}((u,1) \mid \breve{X}) = 0$ and the
ratio $\breve{\lambda}((u,1) \mid \breve{X}) / \lambda(u \mid X^T)$ is $P$-integrable, zero-mean
prediction errors hold for all admissible `(A, h)` iff
$\xi(u; X^T) = V(u) \lambda(u \mid X^T)$ $P$-a.e. for $\mu$-a.e. $u \in S$. -/
theorem integral_predictionError_eq_zero_iff_markedPPLWeight
    {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) (hXV : Measurable X_V) (lamMarked : S → Ω → ℝ)
    (lam ξ : S → PointConfig S → ℝ)
    (hDisj : ∀ᵐ ω ∂P, Disjoint (X_V ω).pts (X_T ω).pts)
    (hLamMeas : Measurable (Function.uncurry lamMarked))
    (hLamTMeas : ∀ u, Measurable fun x : PointConfig S ↦ lam u x)
    (hξMeas : Measurable (Function.uncurry ξ))
    (hValCountInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (fun ω ↦ (((X_V ω).pts ∩ A).ncard : ℝ)) P)
    (hLamProdInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (Function.uncurry fun ω u ↦ lamMarked u ω) (P.prod (μ.restrict A)))
    (hξProdInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (Function.uncurry fun ω u ↦ ξ u (X_T ω)) (P.prod (μ.restrict A)))
    (hLamInt : ∀ u, Integrable (lamMarked u) P)
    (hQuotInt : ∀ u, Integrable (fun ω ↦ lamMarked u ω / lam u (X_T ω)) P)
    (hzero : ∀ u ω, lam u (X_T ω) = 0 → lamMarked u ω = 0)
    (hξInt : ∀ u, Integrable (fun ω ↦ ξ u (X_T ω)) P)
    (hMarkedGNZ : IsMarkedPapangelouGNZ P μ X_T X_V lamMarked) :
    (∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
        ∀ ⦃h : S → PointConfig S → ℝ⦄,
          Measurable (Function.uncurry h) →
          (∀ᵐ u ∂μ.restrict A, MemLp (fun ω ↦ h u (X_T ω)) 2 P) →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P →
          Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * lamMarked u ω)
            (P.prod (μ.restrict A)) →
          Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * ξ u (X_T ω))
            (P.prod (μ.restrict A)) →
          ∫ ω, predictionError μ ξ h A (X_V ω) (X_T ω) ∂P = 0) ↔
      ∀ᵐ u ∂μ, (fun ω ↦ ξ u (X_T ω)) =ᵐ[P]
        fun ω ↦ markedPPLWeight P lamMarked lam X_T u ω * lam u (X_T ω) := by
  rw [integral_predictionError_eq_zero_iff_ae_eq_condExp P μ hXT X_V hXV lamMarked ξ hDisj
    hLamMeas hξMeas hValCountInt hLamProdInt hξProdInt hLamInt hξInt hMarkedGNZ]
  constructor
  · intro h
    filter_upwards [h] with u hu
    have hmul := markedPPLWeight_mul_ae_eq_condExp P lamMarked lam X_T u (hLamTMeas u)
      (hQuotInt u) (hLamInt u) (hzero u)
    exact hu.trans hmul.symm
  · intro h
    filter_upwards [h] with u hu
    have hmul := markedPPLWeight_mul_ae_eq_condExp P lamMarked lam X_T u (hLamTMeas u)
      (hQuotInt u) (hLamInt u) (hzero u)
    exact hu.trans hmul

/-- **Sharp characterization under independent thinning** in terms of `pplCompensator`
(Theorem 1, eqs. `eq:theta0` and `e:PPLweightsIndThin`). -/
theorem integral_predictionError_eq_zero_iff_pplCompensator
    {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) (hXV : Measurable X_V)
    (lam ξ : S → PointConfig S → ℝ) (p : S → ℝ)
    (hDisj : ∀ᵐ ω ∂P, Disjoint (X_V ω).pts (X_T ω).pts)
    (hLamPMeas :
      Measurable (Function.uncurry fun u ω ↦ p u * lam u ((X_T ω).union (X_V ω))))
    (hLamTMeas : ∀ u, Measurable fun x : PointConfig S ↦ lam u x)
    (hξMeas : Measurable (Function.uncurry ξ))
    (hValCountInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (fun ω ↦ (((X_V ω).pts ∩ A).ncard : ℝ)) P)
    (hLamProdInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (Function.uncurry fun ω u ↦ p u * lam u ((X_T ω).union (X_V ω)))
        (P.prod (μ.restrict A)))
    (hξProdInt : ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
      Integrable (Function.uncurry fun ω u ↦ ξ u (X_T ω)) (P.prod (μ.restrict A)))
    (hLamInt : ∀ u, Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω))) P)
    (hQuotInt : ∀ u, Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) P)
    (hzero : ∀ u ω, lam u (X_T ω) = 0 → lam u ((X_T ω).union (X_V ω)) = 0)
    (hξInt : ∀ u, Integrable (fun ω ↦ ξ u (X_T ω)) P)
    (hMarkedGNZ :
      IsMarkedPapangelouGNZ P μ X_T X_V (fun u ω ↦ p u * lam u ((X_T ω).union (X_V ω)))) :
    (∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
        ∀ ⦃h : S → PointConfig S → ℝ⦄,
          Measurable (Function.uncurry h) →
          (∀ᵐ u ∂μ.restrict A, MemLp (fun ω ↦ h u (X_T ω)) 2 P) →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ h x (X_T ω))) P →
          Integrable (fun ω ↦ configWindowSum A (X_V ω) (fun x ↦ |h x (X_T ω)|)) P →
          Integrable (Function.uncurry fun ω u ↦
            h u (X_T ω) * (p u * lam u ((X_T ω).union (X_V ω)))) (P.prod (μ.restrict A)) →
          Integrable (Function.uncurry fun ω u ↦ h u (X_T ω) * ξ u (X_T ω))
            (P.prod (μ.restrict A)) →
          ∫ ω, predictionError μ ξ h A (X_V ω) (X_T ω) ∂P = 0) ↔
      ∀ᵐ u ∂μ, (fun ω ↦ ξ u (X_T ω)) =ᵐ[P] fun ω ↦ pplCompensator P lam p X_T X_V u ω := by
  let lamMarked : S → Ω → ℝ := fun u ω ↦ p u * lam u ((X_T ω).union (X_V ω))
  rw [integral_predictionError_eq_zero_iff_ae_eq_condExp P μ hXT X_V hXV lamMarked ξ hDisj
    hLamPMeas hξMeas hValCountInt hLamProdInt hξProdInt
    (fun u ↦ (hLamInt u).const_mul (p u)) hξInt hMarkedGNZ]
  constructor
  · intro h
    filter_upwards [h] with u hu
    have hcomp := pplCompensator_ae_eq_condExp P lam p X_T X_V u (hLamTMeas u)
      (hQuotInt u) (hLamInt u) (hzero u)
    have hsmul : P[lamMarked u | trainSigma X_T] =ᵐ[P]
        fun ω ↦ p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω := by
      change P[p u • fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] =ᵐ[P]
        p u • P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T]
      exact condExp_smul (p u) (fun ω' ↦ lam u ((X_T ω').union (X_V ω'))) (trainSigma X_T)
    exact hu.trans (hcomp.trans hsmul.symm).symm
  · intro h
    filter_upwards [h] with u hu
    have hcomp := pplCompensator_ae_eq_condExp P lam p X_T X_V u (hLamTMeas u)
      (hQuotInt u) (hLamInt u) (hzero u)
    have hsmul : P[lamMarked u | trainSigma X_T] =ᵐ[P]
        fun ω ↦ p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω := by
      change P[p u • fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] =ᵐ[P]
        p u • P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T]
      exact condExp_smul (p u) (fun ω' ↦ lam u ((X_T ω').union (X_V ω'))) (trainSigma X_T)
    exact hu.trans (hcomp.trans hsmul.symm)

end MetricCharacterization

section WeightBounds

variable {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] [MeasurableSpace S]

/-- **PPL unbiasedness under independent thinning**: when
$\breve{\lambda}((u, 1) \mid \breve{X}) = p(u) \lambda(u \mid X^T \cup X^V)$, the general marked
PPL-weight `markedPPLWeight` coincides with the independent-thinning PPL-weight `pplWeight`. -/
theorem markedPPLWeight_eq_pplWeight_of_indepThinning (P : Measure Ω)
    (lam : S → PointConfig S → ℝ) (p : S → ℝ) (X_T X_V : Ω → PointConfig S) (u : S) :
    (fun ω ↦ markedPPLWeight P (fun v ω' ↦ p v * lam v ((X_T ω').union (X_V ω'))) lam X_T u ω)
      =ᵐ[P] fun ω ↦ pplWeight P lam p X_T X_V u ω := by
  have hfun : (fun ω' ↦ (p u * lam u ((X_T ω').union (X_V ω'))) / lam u (X_T ω')) =
      p u • fun ω' ↦ lam u ((X_T ω').union (X_V ω')) / lam u (X_T ω') := by
    ext ω'; exact mul_div_assoc (p u) _ _
  simp only [markedPPLWeight_def, pplWeight_def, hfun]
  exact condExp_smul (p u) _ (trainSigma X_T)

/-- **Poisson / homogeneous-intensity PPL-weight**: when the conditional intensity
$\lambda(u \mid \mathbf{x}) = \rho(u) \ne 0$ depends only on location $u$, the
independent-thinning PPL-weight `pplWeight` is identically equal to the retention probability
$p(u)$. -/
theorem pplWeight_eq_of_const_condIntensity (P : Measure Ω) [IsProbabilityMeasure P]
    {ρ : S → ℝ} (p : S → ℝ) {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) {u : S} (hρ : ρ u ≠ 0) :
    (fun ω ↦ pplWeight P (fun v _ ↦ ρ v) p X_T X_V u ω) = fun _ ↦ p u := by
  have hdiv : (fun _ : Ω ↦ ρ u / ρ u) = fun _ ↦ (1 : ℝ) := by
    ext _; exact div_self hρ
  ext ω
  simp only [pplWeight_def, hdiv, condExp_const (trainSigma_le hXT) (1 : ℝ), mul_one]

/-- **Lower bound on PPL-weight for attractive models**: if `lam` is an attractive point process
model with $\lambda(u \mid X^T) > 0$ and $p(u) \ge 0$, then $p(u) \le V_\theta(u, X^T, X^V)$
$P$-almost surely. -/
theorem le_pplWeight_of_isAttractiveModel (P : Measure Ω) [IsProbabilityMeasure P]
    {lam : S → PointConfig S → ℝ} (hAttr : IsAttractiveModel lam)
    {p : S → ℝ} {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) {u : S} (hp : 0 ≤ p u)
    (hpos : ∀ ω, 0 < lam u (X_T ω))
    (hInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) P) :
    ∀ᵐ ω ∂P, p u ≤ pplWeight P lam p X_T X_V u ω := by
  have hle : (fun _ : Ω ↦ (1 : ℝ)) ≤ᵐ[P]
      fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only
    rw [one_le_div (hpos ω)]
    have hsub : (X_T ω).pts ⊆ ((X_T ω).union (X_V ω)).pts := by
      rw [PointConfig.pts_union]; exact subset_union_left
    exact isAttractiveModel_iff.mp hAttr u hsub
  have hcond := condExp_mono (m := trainSigma X_T) (integrable_const (1 : ℝ)) hInt hle
  rw [condExp_const (trainSigma_le hXT) (1 : ℝ)] at hcond
  filter_upwards [hcond] with ω h2
  rw [pplWeight_def]
  calc p u = p u * 1 := (mul_one _).symm
    _ ≤ p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) / lam u (X_T ω') | trainSigma X_T] ω :=
      mul_le_mul_of_nonneg_left h2 hp

/-- **Upper bound on PPL-weight for repulsive models**: if `lam` is a repulsive point process model
with $\lambda(u \mid X^T) \ge 0$ and $p(u) \ge 0$, then $V_\theta(u, X^T, X^V) \le p(u)$
$P$-almost surely. -/
theorem pplWeight_le_of_isRepulsiveModel (P : Measure Ω) [IsProbabilityMeasure P]
    {lam : S → PointConfig S → ℝ} (hRep : IsRepulsiveModel lam)
    {p : S → ℝ} {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) {u : S} (hp : 0 ≤ p u)
    (hnonneg : ∀ ω, 0 ≤ lam u (X_T ω))
    (hInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) P) :
    ∀ᵐ ω ∂P, pplWeight P lam p X_T X_V u ω ≤ p u := by
  have hle : (fun ω : Ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) ≤ᵐ[P]
      fun _ ↦ (1 : ℝ) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only
    by_cases h0 : lam u (X_T ω) = 0
    · rw [h0, div_zero]; exact zero_le_one
    · have hpos : 0 < lam u (X_T ω) := lt_of_le_of_ne (hnonneg ω) (Ne.symm h0)
      rw [div_le_one hpos]
      have hsub : (X_T ω).pts ⊆ ((X_T ω).union (X_V ω)).pts := by
        rw [PointConfig.pts_union]; exact subset_union_left
      exact isRepulsiveModel_iff.mp hRep u hsub
  have hcond := condExp_mono (m := trainSigma X_T) hInt (integrable_const (1 : ℝ)) hle
  rw [condExp_const (trainSigma_le hXT) (1 : ℝ)] at hcond
  filter_upwards [hcond] with ω h2
  rw [pplWeight_def]
  calc p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) / lam u (X_T ω') | trainSigma X_T] ω
      ≤ p u * 1 := mul_le_mul_of_nonneg_left h2 hp
    _ = p u := mul_one _

/-- **Upper bound under local stability**: if `lam` is locally stable with stability bound `φ` and
$p(u) \ge 0$, then the conditional expectation
$p(u) \mathbb{E}[\lambda(u \mid X^T \cup X^V) \mid X^T]$ is bounded above $P$-almost surely by
$p(u) \varphi(u)$. -/
theorem condExp_le_of_isLocallyStableModel (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure S} {lam : S → PointConfig S → ℝ} {φ : S → ℝ}
    (hStab : IsLocallyStableModel μ lam φ)
    {p : S → ℝ} {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) {u : S} (hp : 0 ≤ p u)
    (hInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω))) P) :
    ∀ᵐ ω ∂P,
      p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) | trainSigma X_T] ω ≤ p u * φ u := by
  have hle : (fun ω : Ω ↦ lam u ((X_T ω).union (X_V ω))) ≤ᵐ[P] fun _ ↦ φ u :=
    Filter.Eventually.of_forall fun ω ↦
      (isLocallyStableModel_iff.mp hStab).2 u ((X_T ω).union (X_V ω))
  have hcond := condExp_mono (m := trainSigma X_T) hInt (integrable_const (φ u)) hle
  rw [condExp_const (trainSigma_le hXT) (φ u)] at hcond
  filter_upwards [hcond] with ω h2
  exact mul_le_mul_of_nonneg_left h2 hp

/-- **Local stability bound on `pplCompensator`** (Theorem 1): if `lam` is locally stable with
bound `φ`, $p(u) \ge 0$, and $\lambda(u \mid X^T) = 0 \implies \lambda(u \mid X^T \cup X^V) = 0$,
then `pplCompensator P lam p X_T X_V u ω ≤ p u * φ u` $P$-almost surely. -/
theorem pplCompensator_le_of_isLocallyStableModel (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Measure S} {lam : S → PointConfig S → ℝ} {φ : S → ℝ}
    (hStab : IsLocallyStableModel μ lam φ)
    {p : S → ℝ} {X_T : Ω → PointConfig S} (hXT : Measurable X_T)
    (X_V : Ω → PointConfig S) {u : S} (hp : 0 ≤ p u)
    (hlamT : Measurable fun x : PointConfig S ↦ lam u x)
    (hQuotInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) P)
    (hFullInt : Integrable (fun ω ↦ lam u ((X_T ω).union (X_V ω))) P)
    (hzero : ∀ ω, lam u (X_T ω) = 0 → lam u ((X_T ω).union (X_V ω)) = 0) :
    ∀ᵐ ω ∂P, pplCompensator P lam p X_T X_V u ω ≤ p u * φ u := by
  have hcomp := pplCompensator_ae_eq_condExp P lam p X_T X_V u hlamT hQuotInt hFullInt hzero
  have hbound := condExp_le_of_isLocallyStableModel P hStab hXT X_V hp hFullInt
  filter_upwards [hcomp, hbound] with ω h1 h2
  exact h1 ▸ h2

end WeightBounds

end Papers.arxiv_2405_19523
