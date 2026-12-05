module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum J. R. Murphy-Barltrop, Reetam
   Majumder, Jordan Richards, "Deep Learning of Multivariate Extremes via a Geometric
   Representation", arXiv:2406.19936, https://arxiv.org/abs/2406.19936. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.AngularDependence
public import Papers.arxiv_2406_19936.AngularRadial
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic


/-!
# Counterexamples to Proposition 2.6 (`prop:wads_tawn_exp_laplace`)

Formal disproofs of Proposition 2.6 (`prop:wads_tawn_exp_laplace` in `main_JASA.tex`, lines
264–269 and Appendix B.5, lines 719–734 of `arXiv:2406.19936v1`) on genuine probability spaces
satisfying every standing assumption of the paper:

1. **Counterexample 1 (`prop_2_6_counterexample_iid_exp`)**: Independent standard exponential
   vector $X_{E,1} \sim \mathrm{Exp}(1)^2$ and its Laplace transform $X_1$. Both coordinate
   marginals are exact $\mathrm{Exp}(1)$ / $\mathrm{Laplace}(0, 1)$, the joint Laplace density is
   `productLaplaceDensity` (with `HasGaugeConvergence` to `l1Gauge`), and $X_{E,1}$ satisfies
   `HasAngularDependence` with $\lambda(w) = w_0 + w_1$ and $L(w, \cdot) \equiv 1$, yet at
   $w_0 = (1/\sqrt{2}, 1/\sqrt{2})$ the Laplace tail ratio equals $1/4 \ne 1$ for all $u \ge 0$.
2. **Counterexample 2 (`prop_2_6_counterexample_double_tent`)**: Continuous strictly positive
   double-tent perturbation $f_2$ of `productLaplaceDensity` on $\mathbb{R}^2$. It has total mass
   $1$, exact $\mathrm{Laplace}(0, 1)$ (and $\mathrm{Exp}(1)$) marginals, full-sphere
   `HasGaugeConvergence` to `l1Gauge`, and exact `HasAngularDependence` for $X_{E,2}$ on every
   $w' \in \mathcal{S}_+^1$ with $L(w', \cdot) \equiv 1$, yet at $w^* = (3/5, 4/5)$ no slowly
   varying $L'$ and exponent $\lambda'$ can describe the Laplace joint tail.

## Main declarations

- `Papers.«arxiv-2406.19936».prop_2_1_and_remark_1_witness_iid_exp`: concrete `d = 2` non-vacuity
  witness simultaneously instantiating `prop_gauge_exp_laplace`,
  `prop_gauge_exp_laplace_of_exp_marginals`, `remark_gauge_exp_laplace_unitLevelSet`, and
  `remark_exp_adf_transfers_to_laplace_gauge` on `(P₁, X_E1, X₁, f_E1, productLaplaceDensity)`.
- `Papers.«arxiv-2406.19936».prop_2_6_counterexample_iid_exp`: exact disproof of the literal
  $L(e^u; w)$-reusing formula in Proposition 2.6 via independent standard exponential variables.
- `Papers.«arxiv-2406.19936».prop_2_6_counterexample_double_tent`: disproof showing that even
  replacing $L(e^u; w)$ by an arbitrary slowly varying function $L'(e^u)$ and exponent $\lambda'$
  fails at $w^* = (3/5, 4/5)$ under every standing assumption of the paper.

## Source correspondence

`main_JASA.tex` (`arXiv:2406.19936v1`):
- Proposition 2.1 (`\label{prop:gauge_exp_laplace}`) and Remark 1 (2D non-vacuity witness):
  `hasPosGaugeConvergence_f_E1`, `prop_2_1_and_remark_1_witness_iid_exp`.
- Proposition 2.6 (`\label{prop:wads_tawn_exp_laplace}`, lines 264–269) and Appendix B.5
  (`\label{proof:prop:wads_tawn_exp_laplace}`, lines 719–734): `prop_2_6_counterexample_iid_exp`,
  `not_exists_slowlyVarying_prop_2_6_at_wStar`, `prop_2_6_counterexample_double_tent`.

## Formalization notes

Documents the discrepancy in Proposition 2.6 (`\label{prop:wads_tawn_exp_laplace}`); see
`README.md#formalization-notes` and the repaired statements in
`Papers/arxiv-2406.19936/ExtendedADF.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2406_19936

/-! ### Shared 2D Lebesgue Bridge and Product Densities -/

section TwoDimBridge

/-- Measurable equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
def euclTwoEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))

/-- Forward evaluation of `euclTwoEquiv`. -/
@[simp]
theorem euclTwoEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) : euclTwoEquiv x = (x 0, x 1) := rfl

/-- Coordinate evaluation of `euclTwoEquiv.symm`. -/
@[simp]
theorem euclTwoEquiv_symm_zero (p : ℝ × ℝ) : euclTwoEquiv.symm p 0 = p.1 := rfl

/-- Second coordinate evaluation of `euclTwoEquiv.symm`. -/
@[simp]
theorem euclTwoEquiv_symm_one (p : ℝ × ℝ) : euclTwoEquiv.symm p 1 = p.2 := rfl

/-- `euclTwoEquiv` preserves Lebesgue volume. -/
theorem volumePreserving_euclTwoEquiv : MeasurePreserving euclTwoEquiv volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

/-- `euclTwoEquiv.symm` preserves Lebesgue volume. -/
theorem volumePreserving_euclTwoEquiv_symm : MeasurePreserving euclTwoEquiv.symm volume volume :=
  volumePreserving_euclTwoEquiv.symm

private lemma integrable_euclTwo_mul {f₀ f₁ : ℝ → ℝ} (hf₀ : Integrable f₀)
    (hf₁ : Integrable f₁) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀ (x 0) * f₁ (x 1)) := by
  refine (volumePreserving_euclTwoEquiv_symm.integrable_comp_emb
    euclTwoEquiv.symm.measurableEmbedding).mp ?_
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f₀ p.1 * f₁ p.2) (volume.prod volume) :=
    hf₀.mul_prod hf₁
  rw [← Measure.volume_eq_prod] at hprod
  simpa [Function.comp_def] using hprod

private lemma setIntegral_euclTwo_mul (f₀ f₁ : ℝ → ℝ) (s t : Set ℝ) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ t}, f₀ (x 0) * f₁ (x 1) =
      (∫ y in s, f₀ y) * (∫ y in t, f₁ y) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ s ∧ x 1 ∈ t}
  have hpre : euclTwoEquiv.symm ⁻¹' S = s ×ˢ t := by ext p; simp [S]
  have h1 := volumePreserving_euclTwoEquiv_symm.setIntegral_preimage_emb
    euclTwoEquiv.symm.measurableEmbedding (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀ (x 0) * f₁ (x 1)) S
  rw [hpre] at h1
  rw [← h1, Measure.volume_eq_prod]
  simpa using setIntegral_prod_mul f₀ f₁ s t

private lemma integral_euclTwo_mul (f₀ f₁ : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f₀ (x 0) * f₁ (x 1) = (∫ y, f₀ y) * (∫ y, f₁ y) := by
  simpa using setIntegral_euclTwo_mul f₀ f₁ Set.univ Set.univ

private lemma l1Gauge_two_eq (x : EuclideanSpace ℝ (Fin 2)) : l1Gauge x = |x 0| + |x 1| := by
  change ∑ i : Fin 2, |x i| = |x 0| + |x 1|
  exact Fin.sum_univ_two fun i ↦ |x i|

private lemma productLaplaceDensity_two_eq (x : EuclideanSpace ℝ (Fin 2)) :
    productLaplaceDensity x =
      TauCeti.Probability.laplacePDFReal 0 1 (x 0) *
        TauCeti.Probability.laplacePDFReal 0 1 (x 1) := by
  have h0 : productLaplaceDensity x = (2 : ℝ)⁻¹ ^ 2 * Real.exp (-l1Gauge x) := rfl
  rw [h0, l1Gauge_two_eq, TauCeti.Probability.laplacePDFReal_of_pos one_pos,
    TauCeti.Probability.laplacePDFReal_of_pos one_pos]
  simp only [sub_zero, div_one, mul_one, neg_add, Real.exp_add]
  ring

private lemma productLaplaceDensity_two_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < productLaplaceDensity x := by
  rw [productLaplaceDensity_two_eq]
  exact mul_pos (TauCeti.Probability.laplacePDFReal_pos one_pos 0 (x 0))
    (TauCeti.Probability.laplacePDFReal_pos one_pos 0 (x 1))

private lemma continuous_productLaplaceDensity_two :
    Continuous (productLaplaceDensity (d := 2)) := by
  have hfn : (productLaplaceDensity (d := 2)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)⁻¹ ^ 2 * Real.exp (-(|x 0| + |x 1|)) := by
    ext x; exact (show productLaplaceDensity x = (2 : ℝ)⁻¹ ^ 2 * Real.exp (-l1Gauge x) from rfl)
      |> fun h ↦ by rw [h, l1Gauge_two_eq]
  rw [hfn]; fun_prop

private lemma integrable_productLaplaceDensity_two :
    Integrable (productLaplaceDensity (d := 2)) := by
  rw [show (productLaplaceDensity (d := 2)) = _ from funext productLaplaceDensity_two_eq]
  exact integrable_euclTwo_mul (TauCeti.Probability.integrable_laplacePDFReal 0)
    (TauCeti.Probability.integrable_laplacePDFReal 0)

private lemma integral_productLaplaceDensity_two :
    ∫ x : EuclideanSpace ℝ (Fin 2), productLaplaceDensity x = 1 := by
  rw [show (productLaplaceDensity (d := 2)) = _ from funext productLaplaceDensity_two_eq,
    integral_euclTwo_mul, TauCeti.Probability.integral_laplacePDFReal one_pos 0, mul_one]

private lemma prod_laplaceMeasure_map_euclTwo :
    ((TauCeti.Probability.laplaceMeasure 0 1).prod
        (TauCeti.Probability.laplaceMeasure 0 1)).map euclTwoEquiv.symm =
      volume.withDensity (fun x ↦ ENNReal.ofReal (productLaplaceDensity x)) := by
  have hl : TauCeti.Probability.laplaceMeasure 0 1 =
      volume.withDensity (fun y ↦ ENNReal.ofReal (TauCeti.Probability.laplacePDFReal 0 1 y)) := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    congr 1 with y; exact TauCeti.Probability.laplacePDF_eq_ofReal 0 1 y
  rw [hl, prod_withDensity (TauCeti.Probability.measurable_laplacePDFReal 0 1).ennreal_ofReal
    (TauCeti.Probability.measurable_laplacePDFReal 0 1).ennreal_ofReal,
    MeasurableEquiv.map_withDensity, ← Measure.volume_eq_prod,
    volumePreserving_euclTwoEquiv_symm.map_eq]
  congr 1 with x
  have h0 := TauCeti.Probability.laplacePDFReal_nonneg 0 1 (x 0)
  simp only [MeasurableEquiv.symm_symm, euclTwoEquiv_apply]
  rw [← ENNReal.ofReal_mul h0, ← productLaplaceDensity_two_eq]

end TwoDimBridge

/-! ### Counterexample 1: Independent Standard Exponential / Laplace Margins -/

section CounterexampleOne

/-- Product probability measure `Exp(1) × Exp(1)` on `ℝ × ℝ`. -/
def P₁ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)

/-- `P₁` is a probability measure. -/
instance instIsProbabilityMeasureP₁ : IsProbabilityMeasure P₁ := by
  dsimp only [P₁]
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  infer_instance

/-- Exponential-margin random vector `X_E1 : ℝ × ℝ → ℝ^2`. -/
def X_E1 (ω : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ω.1 else ω.2)

/-- First coordinate of `X_E1`. -/
@[simp] theorem X_E1_zero (ω : ℝ × ℝ) : X_E1 ω 0 = ω.1 := rfl

/-- Second coordinate of `X_E1`. -/
@[simp] theorem X_E1_one (ω : ℝ × ℝ) : X_E1 ω 1 = ω.2 := rfl

private lemma X_E1_eq_euclTwoEquiv_symm : X_E1 = euclTwoEquiv.symm := by
  ext ω i; fin_cases i <;> rfl

/-- Borel measurability of `X_E1`. -/
@[fun_prop]
theorem measurable_X_E1 : Measurable X_E1 := by
  rw [X_E1_eq_euclTwoEquiv_symm]; exact euclTwoEquiv.symm.measurable

/-- Laplace-margin random vector `X₁ = expToLaplaceVec ∘ X_E1`. -/
def X₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := expToLaplaceVec ∘ X_E1

/-- Joint exponential product density `f_E1` on `ℝ^2`. -/
def f_E1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  exponentialPDFReal 1 (x 0) * exponentialPDFReal 1 (x 1)

/-- Nonnegativity of `f_E1`. -/
theorem f_E1_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ f_E1 x :=
  mul_nonneg (exponentialPDFReal_nonneg one_pos (x 0))
    (exponentialPDFReal_nonneg one_pos (x 1))

/-- Explicit exponential formula for `f_E1` on the positive quadrant. -/
theorem f_E1_eq_of_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ i : Fin 2, 0 < x i) :
    f_E1 x = Real.exp (-(x 0 + x 1)) := by
  have hpdf (t : ℝ) (ht : 0 ≤ t) : exponentialPDFReal 1 t = Real.exp (-t) := by
    rw [exponentialPDFReal, gammaPDFReal]; simp [ht]
  rw [f_E1, hpdf (x 0) (hx 0).le, hpdf (x 1) (hx 1).le, ← Real.exp_add]
  congr 1; ring

/-- `f_E1` is continuous on the strictly positive quadrant `{x | ∀ i, 0 < x i}`. -/
theorem continuousOn_f_E1 :
    ContinuousOn f_E1 {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i} :=
  (show Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(x 0 + x 1)) by
    fun_prop).continuousOn.congr fun _ hx ↦ f_E1_eq_of_pos hx

/-- Both coordinates of `X_E1` have exact unit exponential law `expMeasure 1`. -/
theorem hasLaw_X_E1_coord (i : Fin 2) : HasLaw (fun ω ↦ X_E1 ω i) (expMeasure 1) P₁ := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨(PiLp.continuous_apply 2 _ i).measurable.comp measurable_X_E1 |>.aemeasurable, ?_⟩
  fin_cases i
  · change P₁.map Prod.fst = expMeasure 1
    rw [P₁, Measure.map_fst_prod, measure_univ, one_smul]
  · change P₁.map Prod.snd = expMeasure 1
    rw [P₁, Measure.map_snd_prod, measure_univ, one_smul]

/-- Both coordinates of `X₁` have exact standard Laplace law `laplaceMeasure 0 1`. -/
theorem hasLaw_X₁_coord (i : Fin 2) :
    HasLaw (fun ω ↦ X₁ ω i) (TauCeti.Probability.laplaceMeasure 0 1) P₁ :=
  hasLaw_marginal_laplace_of_exp hasLaw_X_E1_coord (ae_of_all _ fun _ ↦ rfl) i

/-- `X_E1` has joint density `f_E1` with respect to Lebesgue measure on `ℝ^2`. -/
theorem map_X_E1_eq_withDensity :
    P₁.map X_E1 = volume.withDensity (fun x ↦ ENNReal.ofReal (f_E1 x)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have he : expMeasure 1 =
      volume.withDensity (fun y ↦ ENNReal.ofReal (exponentialPDFReal 1 y)) := rfl
  rw [X_E1_eq_euclTwoEquiv_symm, P₁, he,
    prod_withDensity (measurable_exponentialPDFReal 1).ennreal_ofReal
      (measurable_exponentialPDFReal 1).ennreal_ofReal,
    MeasurableEquiv.map_withDensity, ← Measure.volume_eq_prod,
    volumePreserving_euclTwoEquiv_symm.map_eq]
  congr 1 with x
  simp only [MeasurableEquiv.symm_symm, euclTwoEquiv_apply]
  rw [← ENNReal.ofReal_mul (exponentialPDFReal_nonneg one_pos _)]
  rfl

/-- `X₁` has joint density `productLaplaceDensity` with respect to Lebesgue measure on `ℝ^2`. -/
theorem map_X₁_eq_withDensity :
    P₁.map X₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (productLaplaceDensity x)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcomp : X₁ = euclTwoEquiv.symm ∘ Prod.map expToLaplace expToLaplace := by
    ext ω i; fin_cases i <;> rfl
  rw [hcomp, ← Measure.map_map euclTwoEquiv.symm.measurable
    (measurable_expToLaplace.prodMap measurable_expToLaplace), P₁,
    ← Measure.map_prod_map _ _ measurable_expToLaplace measurable_expToLaplace,
    map_expToLaplace_expMeasure, prod_laplaceMeasure_map_euclTwo]

/-- `f_E1` satisfies uniform gauge convergence to `l1Gauge` on `positiveUnitSphere 2`. -/
theorem tendstoUniformlyOn_f_E1_positiveUnitSphere :
    TendstoUniformlyOn
      (fun (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) ↦ -Real.log (f_E1 (t • w)) / t)
      (l1Gauge (d := 2)) atTop (positiveUnitSphere 2) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht w hw
  have hpos : ∀ i : Fin 2, 0 < (t • w) i := fun i ↦ mul_pos ht (hw.2 i)
  rw [f_E1_eq_of_pos hpos, Real.log_exp]
  have hw_l1 : l1Gauge w = w 0 + w 1 := by
    rw [l1Gauge_two_eq, abs_of_pos (hw.2 0), abs_of_pos (hw.2 1)]
  have hval : -(-(t * w 0 + t * w 1)) / t = w 0 + w 1 := by field_simp [ht.ne']
  change dist (l1Gauge w) (-(-(t * w 0 + t * w 1)) / t) < ε
  rw [hval, hw_l1, dist_self]
  exact hε

private lemma P₁_real_Ioi_prod (a b : ℝ) :
    P₁.real (Set.Ioi a ×ˢ Set.Ioi b) =
      (if 0 ≤ a then Real.exp (-a) else 1) * (if 0 ≤ b then Real.exp (-b) else 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [P₁, measureReal_prod_prod, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos a,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos b]
  simp

/-- Exact exponential-space joint survival probability for `X_E1` at `w ∈ positiveUnitSphere 2`. -/
theorem P₁_real_X_E1_tail {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ positiveUnitSphere 2)
    {u : ℝ} (hu : 0 ≤ u) :
    P₁.real {ω | ∀ i : Fin 2, u < X_E1 ω i / w i} = Real.exp (-(w 0 + w 1) * u) := by
  have hset : {ω : ℝ × ℝ | ∀ i : Fin 2, u < X_E1 ω i / w i} =
      Set.Ioi (w 0 * u) ×ˢ Set.Ioi (w 1 * u) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, Fin.forall_fin_two,
      X_E1_zero, X_E1_one]
    rw [lt_div_iff₀ (hw.2 0), lt_div_iff₀ (hw.2 1), mul_comm u (w 0), mul_comm u (w 1)]
  rw [hset, P₁_real_Ioi_prod,
    ite_eq_left_iff.mpr fun h ↦ absurd (mul_nonneg (hw.2 0).le hu) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (mul_nonneg (hw.2 1).le hu) h, ← Real.exp_add]
  congr 1; ring

/-- `X_E1` satisfies `HasAngularDependence` on `positiveUnitSphere 2` with `λ(w) = w 0 + w 1`
and `L(w, ·) ≡ 1`. -/
theorem hasAngularDependence_X_E1 :
    HasAngularDependence P₁ X_E1 (fun w ↦ w 0 + w 1) (fun _ _ ↦ 1) := by
  rw [hasAngularDependence_def]
  intro w hw
  refine ⟨Asymptotics.isSlowlyVarying_const one_pos, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [P₁_real_X_E1_tail hw hu, one_mul, div_self (Real.exp_pos _).ne']

/-- Symmetric positive unit angle `w₀ = (1/√2, 1/√2)`. -/
def w₀_ce1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- `w₀_ce1 ∈ positiveUnitSphere 2`. -/
theorem w₀_ce1_mem_positiveUnitSphere : w₀_ce1 ∈ positiveUnitSphere 2 := by
  rw [mem_positiveUnitSphere_iff, mem_sphere_zero_iff_norm]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg w₀_ce1) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w₀_ce1]; norm_num
  · fin_cases i <;> exact div_pos one_pos (Real.sqrt_pos.mpr two_pos)

private lemma mul_lt_expToLaplace_iff_of_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    c < expToLaplace x ↔ c + Real.log 2 < x := by
  constructor
  · intro hlt
    have hgt : Real.log 2 < x := by
      by_contra hle; push Not at hle
      exact absurd (lt_of_le_of_lt hc hlt) (not_lt_of_ge ((expToLaplace_nonpos_iff hx).mpr hle))
    rw [expToLaplace_of_gt hgt] at hlt; linarith
  · intro hlt
    rw [expToLaplace_of_gt (by linarith [Real.log_pos one_lt_two])]; linarith

/-- Exact Laplace-space joint survival probability for `X₁` at `w₀_ce1` for all `u ≥ 0`. -/
theorem P₁_real_X₁_tail_w₀ {u : ℝ} (hu : 0 ≤ u) :
    P₁.real {ω | ∀ i : Fin 2, u < X₁ ω i / w₀_ce1 i} =
      (1 / 4 : ℝ) * Real.exp (-(w₀_ce1 0 + w₀_ce1 1) * u) := by
  have hae : {ω : ℝ × ℝ | ∀ i : Fin 2, u < X₁ ω i / w₀_ce1 i} =ᵐ[P₁]
      (Set.Ioi (w₀_ce1 0 * u + Real.log 2) ×ˢ Set.Ioi (w₀_ce1 1 * u + Real.log 2)) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_X_E1_coord 0),
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_X_E1_coord 1)] with ω hω0 hω1
    change 0 < ω.1 at hω0
    change 0 < ω.2 at hω1
    simp only [Set.mem_prod, Set.mem_Ioi, Fin.forall_fin_two, X₁, Function.comp_apply,
      expToLaplaceVec_apply, X_E1_zero, X_E1_one]
    rw [lt_div_iff₀ (w₀_ce1_mem_positiveUnitSphere.2 0),
      lt_div_iff₀ (w₀_ce1_mem_positiveUnitSphere.2 1), mul_comm u, mul_comm u,
      mul_lt_expToLaplace_iff_of_nonneg (mul_nonneg (w₀_ce1_mem_positiveUnitSphere.2 0).le hu) hω0,
      mul_lt_expToLaplace_iff_of_nonneg (mul_nonneg (w₀_ce1_mem_positiveUnitSphere.2 1).le hu) hω1]
  rw [measureReal_congr hae, P₁_real_Ioi_prod]
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  rw [ite_eq_left_iff.mpr fun h ↦ absurd
      (add_nonneg (mul_nonneg (w₀_ce1_mem_positiveUnitSphere.2 0).le hu) hlog2) h,
    ite_eq_left_iff.mpr fun h ↦ absurd
      (add_nonneg (mul_nonneg (w₀_ce1_mem_positiveUnitSphere.2 1).le hu) hlog2) h]
  have hexp_half (a : ℝ) : Real.exp (-(a + Real.log 2)) = (1 / 2 : ℝ) * Real.exp (-a) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log two_pos]; ring
  rw [hexp_half, hexp_half, mul_mul_mul_comm, ← Real.exp_add]
  congr 1 <;> [norm_num; (congr 1; ring)]

/-- The i.i.d. standard exponential/Laplace pair `(X_E1, X₁)` on `ℝ × ℝ` satisfies `Exp(1)` and
`Laplace(0, 1)` coordinate marginals, `HasGaugeConvergence productLaplaceDensity l1Gauge`,
`HasPosGaugeConvergence f_E1 l1Gauge`, and `HasAngularDependence P₁ X_E1` with `L ≡ 1`, yet at
`w₀_ce1 = (1/√2, 1/√2)` the unshifted Laplace tail ratio equals `1/4` for all `u ≥ 0` and does not
converge to `1`. -/
theorem prop_2_6_counterexample_iid_exp :
    IsProbabilityMeasure P₁ ∧
      (∀ i : Fin 2, HasLaw (fun ω ↦ X_E1 ω i) (expMeasure 1) P₁) ∧
      (∀ i : Fin 2, HasLaw (fun ω ↦ X₁ ω i) (TauCeti.Probability.laplaceMeasure 0 1) P₁) ∧
      ContinuousOn f_E1 {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i} ∧
      Continuous (productLaplaceDensity (d := 2)) ∧
      P₁.map X_E1 = volume.withDensity (fun x ↦ ENNReal.ofReal (f_E1 x)) ∧
      P₁.map X₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (productLaplaceDensity x)) ∧
      HasGaugeConvergence (productLaplaceDensity (d := 2)) (l1Gauge (d := 2)) ∧
      HasPosGaugeConvergence f_E1 (l1Gauge (d := 2)) ∧
      HasAngularDependence P₁ X_E1 (fun w ↦ w 0 + w 1) (fun _ _ ↦ 1) ∧
      w₀_ce1 ∈ positiveUnitSphere 2 ∧
      (∀ u ≥ 0,
        P₁.real {ω | ∀ i : Fin 2, u < X₁ ω i / w₀_ce1 i} /
          (1 * Real.exp (-(w₀_ce1 0 + w₀_ce1 1) * u)) = 1 / 4) ∧
      ¬ Tendsto
        (fun u ↦ P₁.real {ω | ∀ i : Fin 2, u < X₁ ω i / w₀_ce1 i} /
          (1 * Real.exp (-(w₀_ce1 0 + w₀_ce1 1) * u)))
        atTop (𝓝 1) := by
  have hg_lap := (exists_hasGaugeConvergence_productLaplace 2).1
  have hgE1 : HasPosGaugeConvergence f_E1 (l1Gauge (d := 2)) :=
    ⟨hg_lap.continuous_gauge, hg_lap.nonneg_gauge, hg_lap.smul_pos_gauge,
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht w hw ↦
        f_E1_eq_of_pos (x := t • w) (fun i ↦ mul_pos ht (hw.2 i)) ▸ Real.exp_pos _,
      tendstoUniformlyOn_f_E1_positiveUnitSphere⟩
  have hratio : ∀ u ≥ 0,
      P₁.real {ω | ∀ i : Fin 2, u < X₁ ω i / w₀_ce1 i} /
        (1 * Real.exp (-(w₀_ce1 0 + w₀_ce1 1) * u)) = 1 / 4 := fun u hu ↦ by
    rw [P₁_real_X₁_tail_w₀ hu, one_mul, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  refine ⟨instIsProbabilityMeasureP₁, hasLaw_X_E1_coord, hasLaw_X₁_coord, continuousOn_f_E1,
    continuous_productLaplaceDensity_two, map_X_E1_eq_withDensity, map_X₁_eq_withDensity,
    hg_lap, hgE1, hasAngularDependence_X_E1, w₀_ce1_mem_positiveUnitSphere, hratio, fun htend ↦ ?_⟩
  have hlim : Tendsto
      (fun u ↦ P₁.real {ω | ∀ i : Fin 2, u < X₁ ω i / w₀_ce1 i} /
        (1 * Real.exp (-(w₀_ce1 0 + w₀_ce1 1) * u)))
      atTop (𝓝 (1 / 4 : ℝ)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ (hratio u hu).symm)
  have heq : (1 / 4 : ℝ) = 1 := tendsto_nhds_unique hlim htend
  norm_num at heq

/-- `f_E1` satisfies positive-orthant locally uniform gauge convergence toward `l1Gauge` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hasPosGaugeConvergence_f_E1 : HasPosGaugeConvergence f_E1 (l1Gauge (d := 2)) :=
  prop_2_6_counterexample_iid_exp.2.2.2.2.2.2.2.2.1

/-- Concrete `d = 2` non-vacuity witness simultaneously instantiating `prop_gauge_exp_laplace`,
`prop_gauge_exp_laplace_of_exp_marginals`, `remark_gauge_exp_laplace_unitLevelSet`, and
`remark_exp_adf_transfers_to_laplace_gauge` on `(P₁, X_E1, X₁, f_E1, productLaplaceDensity)`. -/
theorem prop_2_1_and_remark_1_witness_iid_exp :
    let g := l1Gauge (d := 2)
    (∀ w ∈ positiveUnitSphere 2, g w = g w) ∧
    (((fun w : EuclideanSpace ℝ (Fin 2) ↦ (g w)⁻¹ • w) '' positiveUnitSphere 2 =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (g w)⁻¹ • w) '' positiveUnitSphere 2) ∧
      ({x ∈ unitLevelSet g | ∀ i : Fin 2, 0 < x i} =
        {x ∈ unitLevelSet g | ∀ i : Fin 2, 0 < x i})) ∧
    (∀ w ∈ positiveUnitSphere 2, w 0 + w 1 = linftyNorm w * (rayScaleCoeff g w)⁻¹) := by
  intro g
  obtain ⟨hg_lap, hsub_lap⟩ := exists_hasGaugeConvergence_productLaplace 2
  have hae : ∀ᵐ ω ∂P₁, (∀ i : Fin 2, 0 < X_E1 ω i) ∧ X₁ ω = expToLaplaceVec (X_E1 ω) :=
    (ae_pos_of_marginal_expMeasure hasLaw_X_E1_coord).and (ae_of_all _ fun _ ↦ rfl)
  have hfE1_meas : Measurable f_E1 :=
    ((measurable_exponentialPDFReal 1).comp (PiLp.continuous_apply 2 _ 0).measurable).mul
      ((measurable_exponentialPDFReal 1).comp (PiLp.continuous_apply 2 _ 1).measurable)
  have hfE1_cont_log : ContinuousOn f_E1 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, Real.log 2 < x i} :=
    continuousOn_f_E1.mono fun _ hx i ↦ (Real.log_pos one_lt_two).trans (hx i)
  have hf_nonneg : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ productLaplaceDensity x :=
    fun x ↦ (productLaplaceDensity_two_pos x).le
  refine ⟨fun w hw ↦ prop_gauge_exp_laplace_of_exp_marginals measurable_X_E1.aemeasurable
      hasLaw_X_E1_coord (ae_of_all _ fun _ ↦ rfl) map_X_E1_eq_withDensity map_X₁_eq_withDensity
      f_E1_nonneg hf_nonneg hfE1_cont_log continuous_productLaplaceDensity_two.continuousOn
      hg_lap hasPosGaugeConvergence_f_E1 hw,
    remark_gauge_exp_laplace_unitLevelSet measurable_X_E1.aemeasurable hae
      map_X_E1_eq_withDensity map_X₁_eq_withDensity f_E1_nonneg hf_nonneg hfE1_cont_log
      continuous_productLaplaceDensity_two.continuousOn hg_lap hasPosGaugeConvergence_f_E1,
    fun w hw ↦ remark_exp_adf_transfers_to_laplace_gauge measurable_X_E1 hfE1_meas hae
      map_X_E1_eq_withDensity map_X₁_eq_withDensity f_E1_nonneg hf_nonneg hfE1_cont_log
      continuous_productLaplaceDensity_two.continuousOn hg_lap hasPosGaugeConvergence_f_E1
      (fun _ hx ↦ hsub_lap hx.1) hasAngularDependence_X_E1 hw⟩

end CounterexampleOne

/-! ### Counterexample 2: Double-Tent Perturbation Rejecting Every Slowly Varying `L'` -/

section CounterexampleTwo

/-- Scale parameter `δ = 1 / 40` for the double-tent perturbation. -/
def δ : ℝ := 1 / 40

private lemma δ_pos : 0 < δ := by norm_num [δ]

/-- Unit triangle tent function `max (1 - |s|) 0`. -/
def tentFn (s : ℝ) : ℝ := max (1 - |s|) 0

/-- Definitional unfolding of `tentFn`. -/
theorem tentFn_def (s : ℝ) : tentFn s = max (1 - |s|) 0 := rfl

private lemma tentFn_nonneg (s : ℝ) : 0 ≤ tentFn s := le_max_right _ _

private lemma tentFn_le_one (s : ℝ) : tentFn s ≤ 1 :=
  max_le (sub_le_self 1 (abs_nonneg s)) zero_le_one

private lemma tentFn_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : tentFn s = 0 :=
  max_eq_right (sub_nonpos.mpr hs)

private lemma continuous_tentFn : Continuous tentFn :=
  (continuous_const.sub continuous_abs).max continuous_const

private lemma integral_tentFn : ∫ s, tentFn s = 1 := by
  have hcompl : ∀ s, s ∉ Set.Ioc (-1 : ℝ) 1 → tentFn s = 0 := fun s hs ↦ by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    exact tentFn_eq_zero_of_one_le_abs
      (hs.elim (fun h ↦ le_trans (by linarith) (neg_le_abs s)) fun h ↦ h.le.trans (le_abs_self s))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (continuous_tentFn.intervalIntegrable (-1) 0) (continuous_tentFn.intervalIntegrable 0 1)]
  have hid : Continuous (fun s : ℝ ↦ s) := continuous_id
  have hleft : ∫ s in (-1 : ℝ)..0, tentFn s = 1 / 2 := by
    have hcongr : ∫ s in (-1 : ℝ)..0, tentFn s = ∫ s in (-1 : ℝ)..0, (1 + s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
      simp only [Set.mem_Icc] at hs
      rw [tentFn, abs_of_nonpos hs.2, sub_neg_eq_add]
      exact max_eq_left (by linarith)
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const (hid.intervalIntegrable _ _)]
    simp; norm_num
  have hright : ∫ s in (0 : ℝ)..1, tentFn s = 1 / 2 := by
    have hcongr : ∫ s in (0 : ℝ)..1, tentFn s = ∫ s in (0 : ℝ)..1, (1 - s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      simp only [Set.mem_Icc] at hs
      rw [tentFn, abs_of_nonneg hs.1]
      exact max_eq_left (by linarith)
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const (hid.intervalIntegrable _ _)]
    simp; norm_num
  linarith

/-- Odd double-tent wave `tentFn (s / δ - 1) - tentFn (s / δ + 1)`. -/
def doubleTent (s : ℝ) : ℝ := tentFn (s / δ - 1) - tentFn (s / δ + 1)

/-- Definitional unfolding of `doubleTent`. -/
theorem doubleTent_def (s : ℝ) :
    doubleTent s = tentFn (s / δ - 1) - tentFn (s / δ + 1) := rfl

/-- `doubleTent` is continuous on `ℝ`. -/
theorem continuous_doubleTent : Continuous doubleTent :=
  (continuous_tentFn.comp ((continuous_id.div_const δ).sub continuous_const)).sub
    (continuous_tentFn.comp ((continuous_id.div_const δ).add continuous_const))

private lemma tentFn_pos_shift_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    tentFn (s / δ - 1) = 0 :=
  tentFn_eq_zero_of_one_le_abs <|
    (by linarith [div_nonpos_of_nonpos_of_nonneg hs δ_pos.le] : (1 : ℝ) ≤ -(s / δ - 1)).trans
      (neg_le_abs _)

private lemma tentFn_neg_shift_zero_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    tentFn (s / δ + 1) = 0 :=
  tentFn_eq_zero_of_one_le_abs <|
    (by linarith [div_nonneg hs δ_pos.le] : (1 : ℝ) ≤ s / δ + 1).trans (le_abs_self _)

/-- `|doubleTent s| ≤ 1` everywhere on `ℝ`. -/
theorem abs_doubleTent_le_one (s : ℝ) : |doubleTent s| ≤ 1 := by
  rcases le_total s 0 with hs | hs
  · rw [doubleTent_def, tentFn_pos_shift_zero_of_nonpos hs, zero_sub, abs_neg,
      abs_of_nonneg (tentFn_nonneg _)]
    exact tentFn_le_one _
  · rw [doubleTent_def, tentFn_neg_shift_zero_of_nonneg hs, sub_zero,
      abs_of_nonneg (tentFn_nonneg _)]
    exact tentFn_le_one _

/-- `doubleTent s = 0` whenever `2 * δ ≤ |s|`. -/
theorem doubleTent_eq_zero_of_abs_ge {s : ℝ} (hs : 2 * δ ≤ |s|) : doubleTent s = 0 := by
  rw [doubleTent_def]
  rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0] at hs
    rw [tentFn_neg_shift_zero_of_nonneg hs0, sub_zero]
    exact tentFn_eq_zero_of_one_le_abs
      ((by linarith [(le_div_iff₀ δ_pos).mpr hs] : (1 : ℝ) ≤ s / δ - 1).trans (le_abs_self _))
  · rw [abs_of_nonpos hs0] at hs
    rw [tentFn_pos_shift_zero_of_nonpos hs0, zero_sub, neg_eq_zero]
    have hle : s / δ ≤ -2 := (div_le_iff₀ δ_pos).mpr (by linarith)
    exact tentFn_eq_zero_of_one_le_abs ((by linarith : (1 : ℝ) ≤ -(s / δ + 1)).trans (neg_le_abs _))

private lemma integrable_tentFn_shift (c : ℝ) :
    Integrable (fun s : ℝ ↦ tentFn (s / δ - c)) :=
  (continuous_tentFn.comp
    ((continuous_id.div_const δ).sub continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (c - 1) * δ) (b := (c + 1) * δ)) fun s hs ↦ by
      by_contra hmem
      have hnz : tentFn (s / δ - c) ≠ 0 := Function.mem_support.mp hs
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      apply hnz
      apply tentFn_eq_zero_of_one_le_abs
      rcases hmem with h | h
      · exact (by linarith [(div_lt_iff₀ δ_pos).mpr h] : (1 : ℝ) ≤ -(s / δ - c)).trans
          (neg_le_abs _)
      · exact (by linarith [(lt_div_iff₀ δ_pos).mpr h] : (1 : ℝ) ≤ s / δ - c).trans
          (le_abs_self _))

private lemma integral_tentFn_shift (c : ℝ) : ∫ s : ℝ, tentFn (s / δ - c) = δ := by
  have h1 : (fun s : ℝ ↦ tentFn (s / δ - c)) = fun s : ℝ ↦ tentFn ((s - c * δ) / δ) := by
    ext s; congr 1; field_simp [δ_pos.ne']
  rw [h1, integral_sub_right_eq_self (fun u : ℝ ↦ tentFn (u / δ)) (c * δ),
    MeasureTheory.Measure.integral_comp_div, abs_of_pos δ_pos, integral_tentFn, smul_eq_mul,
    mul_one]

/-- `doubleTent` is Lebesgue integrable on `ℝ`. -/
theorem integrable_doubleTent : Integrable doubleTent := by
  have h : doubleTent = fun s : ℝ ↦ tentFn (s / δ - 1) - tentFn (s / δ - (-1)) := by
    ext s; simp [doubleTent, sub_neg_eq_add]
  rw [h]; exact (integrable_tentFn_shift 1).sub (integrable_tentFn_shift (-1))

/-- Total integral of `doubleTent` over `ℝ` vanishes. -/
theorem integral_doubleTent : ∫ s, doubleTent s = 0 := by
  have h : doubleTent = fun s : ℝ ↦ tentFn (s / δ - 1) - tentFn (s / δ - (-1)) := by
    ext s; simp [doubleTent, sub_neg_eq_add]
  rw [h, integral_sub (integrable_tentFn_shift 1) (integrable_tentFn_shift (-1)),
    integral_tentFn_shift 1, integral_tentFn_shift (-1), sub_self]

/-- Upper-tail integral of `doubleTent` vanishes for `a ≤ -(2 * δ)`. -/
theorem setIntegral_Ioi_doubleTent_eq_zero_of_le {a : ℝ} (ha : a ≤ -(2 * δ)) :
    ∫ s in Set.Ioi a, doubleTent s = 0 := by
  have hcompl : ∀ s, s ∉ Set.Ioi a → doubleTent s = 0 := fun s hs ↦
    doubleTent_eq_zero_of_abs_ge <|
      (by linarith [not_lt.mp (Set.mem_Ioi.not.mp hs)] : 2 * δ ≤ -s).trans (neg_le_abs s)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_doubleTent]

/-- Upper-tail integral of `doubleTent` vanishes for `2 * δ ≤ a`. -/
theorem setIntegral_Ioi_doubleTent_eq_zero_of_ge {a : ℝ} (ha : 2 * δ ≤ a) :
    ∫ s in Set.Ioi a, doubleTent s = 0 := by
  have hzero : Set.EqOn doubleTent 0 (Set.Ioi a) := fun s hs ↦
    doubleTent_eq_zero_of_abs_ge ((ha.trans (Set.mem_Ioi.mp hs).le).trans (le_abs_self s))
  simp [setIntegral_congr_fun measurableSet_Ioi hzero]

/-- Upper-tail integral of `doubleTent` over `(0, ∞)` equals `δ`. -/
theorem setIntegral_Ioi_zero_doubleTent : ∫ s in Set.Ioi (0 : ℝ), doubleTent s = δ := by
  have hcongr : Set.EqOn doubleTent (fun s ↦ tentFn (s / δ - 1)) (Set.Ioi 0) := fun s hs ↦ by
    rw [doubleTent_def, tentFn_neg_shift_zero_of_nonneg (Set.mem_Ioi.mp hs).le, sub_zero]
  have hcompl : ∀ s, s ∉ Set.Ioi (0 : ℝ) → tentFn (s / δ - 1) = 0 := fun s hs ↦
    tentFn_pos_shift_zero_of_nonpos (not_lt.mp (Set.mem_Ioi.not.mp hs))
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_tentFn_shift 1]

private lemma integral_abs_doubleTent_le : ∫ s, |doubleTent s| ≤ 2 * δ := by
  have hle : ∀ s, |doubleTent s| ≤ tentFn (s / δ - 1) + tentFn (s / δ - (-1)) := fun s ↦ by
    rw [doubleTent_def, sub_neg_eq_add]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (tentFn_nonneg _), abs_of_nonneg (tentFn_nonneg _)])
  calc ∫ s, |doubleTent s|
      ≤ ∫ s, (tentFn (s / δ - 1) + tentFn (s / δ - (-1))) :=
        integral_mono integrable_doubleTent.abs
          ((integrable_tentFn_shift 1).add (integrable_tentFn_shift (-1))) hle
    _ = 2 * δ := by
        rw [integral_add (integrable_tentFn_shift 1) (integrable_tentFn_shift (-1)),
          integral_tentFn_shift 1, integral_tentFn_shift (-1)]; ring

/-- Amplitude sequence for the `k`-th double-tent bump (`0` at `k = 0`). -/
def bumpAmp (k : ℕ) : ℝ :=
  if k = 0 then 0 else (1 / 8 : ℝ) * Real.exp (-35 * (k : ℝ) - 1 / 10)

private lemma bumpAmp_nonneg (k : ℕ) : 0 ≤ bumpAmp k := by
  dsimp only [bumpAmp]; split_ifs <;> positivity

private lemma summable_bumpAmp : Summable bumpAmp := by
  have hle : ∀ k : ℕ, bumpAmp k ≤ ((1 / 8 : ℝ) * Real.exp (-1 / 10)) * (Real.exp (-35)) ^ k := by
    intro k; dsimp only [bumpAmp]; split_ifs
    · positivity
    · rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      exact le_of_eq (by congr 2; ring)
  have hgeom : Summable (fun k : ℕ ↦ ((1 / 8 : ℝ) * Real.exp (-1 / 10)) * (Real.exp (-35)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  exact hgeom.of_nonneg_of_le bumpAmp_nonneg hle

/-- `k`-th double-tent perturbation term on `EuclideanSpace ℝ (Fin 2)`. -/
def pertTerm (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bumpAmp k * doubleTent (x 0 - 15 * (k : ℝ)) * doubleTent (x 1 - 20 * (k : ℝ))

/-- Double-tent density perturbation on `EuclideanSpace ℝ (Fin 2)`. -/
def pertDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑' k : ℕ, pertTerm k x

private lemma pertTerm_norm_le_bumpAmp (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖pertTerm k x‖ ≤ bumpAmp k := by
  dsimp only [pertTerm]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bumpAmp_nonneg k)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_doubleTent_le_one _) (bumpAmp_nonneg k))
    (abs_doubleTent_le_one _) (abs_nonneg _)
    (mul_nonneg (bumpAmp_nonneg k) zero_le_one)).trans_eq (by ring)

private lemma continuous_pertTerm (k : ℕ) : Continuous (pertTerm k) :=
  (continuous_const.mul
    (continuous_doubleTent.comp ((PiLp.continuous_apply 2 _ 0).sub continuous_const))).mul
    (continuous_doubleTent.comp ((PiLp.continuous_apply 2 _ 1).sub continuous_const))

/-- `pertDensity` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_pertDensity : Continuous pertDensity :=
  continuous_tsum continuous_pertTerm summable_bumpAmp pertTerm_norm_le_bumpAmp

private lemma pertTerm_eq_zero_of_abs_gt {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : 2 * δ ≤ |x 0 - 15 * (k : ℝ)| ∨ 2 * δ ≤ |x 1 - 20 * (k : ℝ)|) :
    pertTerm k x = 0 := by
  dsimp only [pertTerm]
  rcases h with h0 | h1
  · rw [doubleTent_eq_zero_of_abs_ge h0, mul_zero, zero_mul]
  · rw [doubleTent_eq_zero_of_abs_ge h1, mul_zero]

private lemma pertTerm_disjoint {k m : ℕ} (hkm : k ≠ m) {x : EuclideanSpace ℝ (Fin 2)}
    (hk : |x 0 - 15 * (k : ℝ)| < 2 * δ) : pertTerm m x = 0 := by
  refine pertTerm_eq_zero_of_abs_gt (Or.inl ?_)
  have hk_ne : (k : ℤ) ≠ m := by exact_mod_cast hkm
  have habs : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(k : ℤ) - (m : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hk_ne)
    exact_mod_cast h1
  have hdiff : (15 : ℝ) ≤ |15 * (k : ℝ) - 15 * (m : ℝ)| := by
    calc (15 : ℝ) ≤ 15 * |(k : ℝ) - (m : ℝ)| := by linarith
      _ = |15 * (k : ℝ) - 15 * (m : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15)]
  have htri : |15 * (k : ℝ) - 15 * (m : ℝ)| ≤ |x 0 - 15 * (k : ℝ)| + |x 0 - 15 * (m : ℝ)| := by
    have h := abs_sub_le (15 * (k : ℝ)) (x 0) (15 * (m : ℝ))
    rwa [abs_sub_comm (15 * (k : ℝ)) (x 0)] at h
  have hδ : 4 * δ ≤ 15 := by norm_num [δ]
  linarith

/-- Uniform pointwise bound `|pertDensity x| ≤ (1 / 2) * productLaplaceDensity x`. -/
theorem abs_pertDensity_le (x : EuclideanSpace ℝ (Fin 2)) :
    |pertDensity x| ≤ (1 / 2 : ℝ) * productLaplaceDensity x := by
  by_cases hex : ∃ k : ℕ, |x 0 - 15 * (k : ℝ)| < 2 * δ ∧ |x 1 - 20 * (k : ℝ)| < 2 * δ
  · obtain ⟨k, hk0, _⟩ := hex
    have hsum : pertDensity x = pertTerm k x := by
      rw [pertDensity, tsum_eq_single k (fun m hm ↦ pertTerm_disjoint hm.symm hk0)]
    rw [hsum]
    by_cases hk_zero : k = 0
    · subst hk_zero; simp only [pertTerm, bumpAmp, ↓reduceIte, zero_mul, abs_zero]
      exact mul_nonneg (by norm_num) (productLaplaceDensity_two_pos x).le
    · have hl1 : l1Gauge x ≤ 35 * (k : ℝ) + 1 / 10 := by
        rw [l1Gauge_two_eq]
        have hx0 := abs_sub_abs_le_abs_sub (x 0) (15 * (k : ℝ))
        have hx1 := abs_sub_abs_le_abs_sub (x 1) (20 * (k : ℝ))
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 15 * (k : ℝ))] at hx0
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 20 * (k : ℝ))] at hx1
        have hδ : 2 * δ + 2 * δ = 1 / 10 := by norm_num [δ]
        linarith
      have hprod_ge : (1 / 4 : ℝ) * Real.exp (-35 * (k : ℝ) - 1 / 10) ≤
          productLaplaceDensity x := by
        have hp : productLaplaceDensity x = (2 : ℝ)⁻¹ ^ 2 * Real.exp (-l1Gauge x) := rfl
        rw [hp]
        nlinarith [Real.exp_le_exp.mpr (by linarith : -35 * (k : ℝ) - 1 / 10 ≤ -l1Gauge x),
          show ((2 : ℝ)⁻¹ ^ 2 : ℝ) = 1 / 4 by norm_num]
      have hterm_le : |pertTerm k x| ≤ bumpAmp k := by
        simpa [Real.norm_eq_abs] using pertTerm_norm_le_bumpAmp k x
      have hamp_eq : bumpAmp k = (1 / 8 : ℝ) * Real.exp (-35 * (k : ℝ) - 1 / 10) := by
        rw [bumpAmp, ite_eq_right_iff.mpr fun h ↦ absurd h hk_zero]
      linarith
  · push Not at hex
    have hzero : ∀ k : ℕ, pertTerm k x = 0 := fun k ↦ pertTerm_eq_zero_of_abs_gt <| by
      by_cases h0 : |x 0 - 15 * (k : ℝ)| < 2 * δ
      · exact Or.inr (hex k h0)
      · exact Or.inl (not_lt.mp h0)
    rw [pertDensity]
    simp only [hzero, tsum_zero, abs_zero]
    exact mul_nonneg (by norm_num) (productLaplaceDensity_two_pos x).le

/-- `pertDensity` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_pertDensity : Integrable pertDensity :=
  integrable_productLaplaceDensity_two.const_mul (1 / 2) |>.mono'
    continuous_pertDensity.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_pertDensity_le x)

private lemma integrable_pertTerm (k : ℕ) : Integrable (pertTerm k) := by
  have hfn : pertTerm k = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (bumpAmp k * doubleTent (x 0 - 15 * (k : ℝ))) * doubleTent (x 1 - 20 * (k : ℝ)) := by
    ext x; simp [pertTerm, mul_assoc]
  rw [hfn]
  exact integrable_euclTwo_mul
    ((integrable_doubleTent.comp_sub_right (15 * (k : ℝ))).const_mul (bumpAmp k))
    (integrable_doubleTent.comp_sub_right (20 * (k : ℝ)))

private lemma integral_norm_pertTerm_le (k : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖pertTerm k x‖ ≤ bumpAmp k := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖pertTerm k x‖) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (bumpAmp k * |doubleTent (x 0 - 15 * (k : ℝ))|) * |doubleTent (x 1 - 20 * (k : ℝ))| := by
    ext x
    simp only [pertTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpAmp_nonneg k)]
  rw [hfn, integral_euclTwo_mul (fun u ↦ bumpAmp k * |doubleTent (u - 15 * (k : ℝ))|)
      (fun v ↦ |doubleTent (v - 20 * (k : ℝ))|),
    integral_const_mul,
    integral_sub_right_eq_self (fun s ↦ |doubleTent s|) (15 * (k : ℝ)),
    integral_sub_right_eq_self (fun t ↦ |doubleTent t|) (20 * (k : ℝ))]
  have hdt_nn : 0 ≤ ∫ s, |doubleTent s| := integral_nonneg fun _ ↦ abs_nonneg _
  have hdt_le1 : ∫ s, |doubleTent s| ≤ 1 := integral_abs_doubleTent_le.trans (by norm_num [δ])
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hdt_le1 (bumpAmp_nonneg k)) hdt_le1 hdt_nn
    ((bumpAmp_nonneg k).trans_eq (mul_one _).symm)).trans_eq (by ring)

private lemma setIntegral_pertDensity_eq_tsum {S : Set (EuclideanSpace ℝ (Fin 2))}
    (_hS : MeasurableSet S) :
    ∫ x in S, pertDensity x = ∑' k : ℕ, ∫ x in S, pertTerm k x := by
  have h_sum : Summable (fun k : ℕ ↦ ∫ x in S, ‖pertTerm k x‖) :=
    summable_bumpAmp.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦
      (setIntegral_le_integral (integrable_pertTerm k).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)).trans (integral_norm_pertTerm_le k)
  have hpd : pertDensity = fun x ↦ ∑' k : ℕ, pertTerm k x := rfl
  rw [hpd]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun k ↦ (integrable_pertTerm k).integrableOn) h_sum).symm

/-- Total integral of `pertDensity` over `ℝ^2` is `0`. -/
theorem integral_pertDensity : ∫ x : EuclideanSpace ℝ (Fin 2), pertDensity x = 0 := by
  rw [← setIntegral_univ, setIntegral_pertDensity_eq_tsum MeasurableSet.univ]
  have hzero : ∀ k : ℕ, ∫ x in (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), pertTerm k x = 0 := by
    intro k
    have hfn : pertTerm k = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (bumpAmp k * doubleTent (x 0 - 15 * (k : ℝ))) * doubleTent (x 1 - 20 * (k : ℝ)) := by
      ext x; simp [pertTerm, mul_assoc]
    rw [setIntegral_univ, hfn, integral_euclTwo_mul
        (fun u ↦ bumpAmp k * doubleTent (u - 15 * (k : ℝ)))
        (fun v ↦ doubleTent (v - 20 * (k : ℝ))),
      integral_sub_right_eq_self doubleTent (20 * (k : ℝ)), integral_doubleTent, mul_zero]
  simp_rw [hzero, tsum_zero]

private lemma setIntegral_pertDensity_rect_eq_tsum (s t : Set ℝ) (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ t}, pertDensity x =
      ∑' k : ℕ, bumpAmp k * (∫ u in s, doubleTent (u - 15 * (k : ℝ))) *
        (∫ v in t, doubleTent (v - 20 * (k : ℝ))) := by
  have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 ∈ t} :=
    ((PiLp.continuous_apply 2 _ 0).measurable hs).inter
      ((PiLp.continuous_apply 2 _ 1).measurable ht)
  rw [setIntegral_pertDensity_eq_tsum hS]
  congr 1 with k
  have hfn : pertTerm k = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (bumpAmp k * doubleTent (x 0 - 15 * (k : ℝ))) * doubleTent (x 1 - 20 * (k : ℝ)) := rfl
  rw [hfn, setIntegral_euclTwo_mul
      (fun u ↦ bumpAmp k * doubleTent (u - 15 * (k : ℝ)))
      (fun v ↦ doubleTent (v - 20 * (k : ℝ))) s t,
    integral_const_mul, mul_assoc]

/-- Full Laplace-space joint density `f₂ = productLaplaceDensity + pertDensity`. -/
def f₂ (x : EuclideanSpace ℝ (Fin 2)) : ℝ := productLaplaceDensity x + pertDensity x

/-- Continuity of `f₂` on `ℝ^2`. -/
theorem continuous_f₂ : Continuous f₂ :=
  continuous_productLaplaceDensity_two.add continuous_pertDensity

/-- Pointwise lower bound `(1 / 2) * productLaplaceDensity x ≤ f₂ x`. -/
theorem f₂_lower_bound (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * productLaplaceDensity x ≤ f₂ x := by
  have := (abs_le.mp (abs_pertDensity_le x)).1; dsimp only [f₂]; linarith

/-- Pointwise upper bound `f₂ x ≤ (3 / 2) * productLaplaceDensity x`. -/
theorem f₂_upper_bound (x : EuclideanSpace ℝ (Fin 2)) :
    f₂ x ≤ (3 / 2 : ℝ) * productLaplaceDensity x := by
  have := (abs_le.mp (abs_pertDensity_le x)).2; dsimp only [f₂]; linarith

/-- Strict positivity of `f₂` everywhere on `ℝ^2`. -/
theorem f₂_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < f₂ x :=
  lt_of_lt_of_le (mul_pos (by norm_num) (productLaplaceDensity_two_pos x)) (f₂_lower_bound x)

/-- `f₂` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_f₂ : Integrable f₂ :=
  integrable_productLaplaceDensity_two.add integrable_pertDensity

/-- `f₂` integrates to `1` over `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_f₂ : ∫ x : EuclideanSpace ℝ (Fin 2), f₂ x = 1 := by
  have hfn : f₂ = fun x ↦ productLaplaceDensity x + pertDensity x := rfl
  rw [hfn, integral_add integrable_productLaplaceDensity_two integrable_pertDensity,
    integral_productLaplaceDensity_two, integral_pertDensity, add_zero]

/-- Probability measure `P₂` with Laplace-space density `f₂`. -/
def P₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))

/-- `P₂` is a probability measure. -/
instance instIsProbabilityMeasureP₂ : IsProbabilityMeasure P₂ := by
  constructor
  rw [P₂, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_f₂ (ae_of_all _ fun x ↦ (f₂_pos x).le),
    integral_f₂, ENNReal.ofReal_one]

/-- Identity random vector `X₂ = id` in Laplace space. -/
def X₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id

/-- Exponential-margin random vector `X_E2 = laplaceToExpVec` on `P₂`. -/
def X_E2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := laplaceToExpVec

private lemma P₂_real_eq_setIntegral {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    P₂.real S = ∫ x in S, f₂ x := by
  rw [measureReal_def, P₂, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal integrable_f₂.integrableOn
      (ae_of_all _ fun x ↦ (f₂_pos x).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ ↦ (f₂_pos x).le)]

/-- Every coordinate marginal of `X₂` under `P₂` has exact standard Laplace law. -/
theorem hasLaw_X₂_coord (i : Fin 2) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ X₂ x i)
      (TauCeti.Probability.laplaceMeasure 0 1) P₂ := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ X₂ x i) :=
    (PiLp.continuous_apply 2 _ i).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have _ : IsProbabilityMeasure (P₂.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ X₂ x i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr instIsProbabilityMeasureP₂
  apply Measure.eq_of_cdf
  ext a
  rw [cdf_eq_real, cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi,
    measureReal_compl measurableSet_Ioi, probReal_univ, probReal_univ,
    map_measureReal_apply hm measurableSet_Ioi]
  congr 1
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | a < x i} :=
    (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ioi
  change P₂.real {x : EuclideanSpace ℝ (Fin 2) | a < x i} = _
  rw [P₂_real_eq_setIntegral hS_meas,
    show f₂ = fun x ↦ productLaplaceDensity x + pertDensity x from rfl,
    integral_add integrable_productLaplaceDensity_two.integrableOn
      integrable_pertDensity.integrableOn]
  have hlap_tail : (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi a) =
      ∫ y in Set.Ioi a, TauCeti.Probability.laplacePDFReal 0 1 y := by
    have hdens : TauCeti.Probability.laplacePDF 0 1 =
        fun y ↦ ENNReal.ofReal (TauCeti.Probability.laplacePDFReal 0 1 y) := by
      ext y; exact TauCeti.Probability.laplacePDF_eq_ofReal 0 1 y
    rw [measureReal_def, TauCeti.Probability.laplaceMeasure_eq_withDensity, hdens,
      withDensity_apply _ measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
        TauCeti.Probability.integrableOn_laplacePDFReal_Ioi
        (ae_of_all _ (TauCeti.Probability.laplacePDFReal_nonneg 0 1)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        TauCeti.Probability.laplacePDFReal_nonneg 0 1 _)]
  have hfn : (productLaplaceDensity (d := 2)) = fun x : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.Probability.laplacePDFReal 0 1 (x 0) *
        TauCeti.Probability.laplacePDFReal 0 1 (x 1) :=
    funext productLaplaceDensity_two_eq
  rw [hlap_tail]
  fin_cases i
  · change (∫ x in {x : EuclideanSpace ℝ (Fin 2) | a < x 0}, productLaplaceDensity x) +
        (∫ x in {x : EuclideanSpace ℝ (Fin 2) | a < x 0}, pertDensity x) = _
    have hset : {x : EuclideanSpace ℝ (Fin 2) | a < x 0} =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioi a ∧ x 1 ∈ Set.univ} := by ext x; simp
    rw [hset, setIntegral_pertDensity_rect_eq_tsum (Set.Ioi a) Set.univ measurableSet_Ioi
        MeasurableSet.univ, hfn, setIntegral_euclTwo_mul, setIntegral_univ,
      TauCeti.Probability.integral_laplacePDFReal one_pos 0, mul_one]
    simp [integral_sub_right_eq_self doubleTent, integral_doubleTent]
  · change (∫ x in {x : EuclideanSpace ℝ (Fin 2) | a < x 1}, productLaplaceDensity x) +
        (∫ x in {x : EuclideanSpace ℝ (Fin 2) | a < x 1}, pertDensity x) = _
    have hset : {x : EuclideanSpace ℝ (Fin 2) | a < x 1} =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.univ ∧ x 1 ∈ Set.Ioi a} := by ext x; simp
    rw [hset, setIntegral_pertDensity_rect_eq_tsum Set.univ (Set.Ioi a) MeasurableSet.univ
        measurableSet_Ioi, hfn, setIntegral_euclTwo_mul, setIntegral_univ,
      TauCeti.Probability.integral_laplacePDFReal one_pos 0, one_mul]
    simp [integral_sub_right_eq_self doubleTent, integral_doubleTent]

/-- Every coordinate marginal of `X_E2` under `P₂` has exact unit exponential law `expMeasure 1`. -/
theorem hasLaw_X_E2_coord (i : Fin 2) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ X_E2 x i) (expMeasure 1) P₂ :=
  hasLaw_laplaceToExp (hasLaw_X₂_coord i)

private lemma abs_log_div_le_log_two {p q : ℝ} (hp : 0 < p) (hlo : (1 / 2 : ℝ) * p ≤ q)
    (hhi : q ≤ (3 / 2 : ℝ) * p) : |Real.log (q / p)| ≤ Real.log 2 := by
  have hr_lo : (1 / 2 : ℝ) ≤ q / p := (le_div_iff₀ hp).mpr hlo
  have hr_hi : q / p ≤ 2 := (div_le_iff₀ hp).mpr (hhi.trans (by nlinarith))
  have hr_pos : 0 < q / p := lt_of_lt_of_le (by norm_num) hr_lo
  rw [abs_le]
  refine ⟨?_, Real.log_le_log hr_pos hr_hi⟩
  calc -Real.log 2 = Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]
    _ ≤ Real.log (q / p) := Real.log_le_log (by norm_num) hr_lo

/-- `f₂` satisfies full-sphere `HasGaugeConvergence` to `l1Gauge`. -/
theorem hasGaugeConvergence_f₂ : HasGaugeConvergence f₂ (l1Gauge (d := 2)) := by
  have hbase := (exists_hasGaugeConvergence_productLaplace 2).1
  refine ⟨hbase.continuous_gauge, hbase.nonneg_gauge, hbase.smul_pos_gauge,
    Eventually.of_forall fun t w _ ↦ f₂_pos (t • w), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbase_unif := Metric.tendstoUniformlyOn_iff.mp hbase.tendstoUniformlyOn_sphere
    (ε / 2) (half_pos hε)
  let T : ℝ := Real.log 2 / (ε / 2)
  filter_upwards [hbase_unif, eventually_gt_atTop (max T 0)] with t ht_unif ht w hw
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht_T : T < t := lt_of_le_of_lt (le_max_left _ _) ht
  let p : ℝ := productLaplaceDensity (t • w)
  let q : ℝ := f₂ (t • w)
  have hp_pos : 0 < p := productLaplaceDensity_two_pos (t • w)
  have h2 : dist (-Real.log p / t) (-Real.log q / t) < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm,
      show -Real.log q / t - -Real.log p / t = -Real.log (q / p) / t by
        rw [Real.log_div (f₂_pos (t • w)).ne' hp_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos ht_pos]
    calc |Real.log (q / p)| / t ≤ Real.log 2 / t :=
          div_le_div_of_nonneg_right
            (abs_log_div_le_log_two hp_pos (f₂_lower_bound _) (f₂_upper_bound _)) ht_pos.le
      _ < ε / 2 := (div_lt_iff₀ ht_pos).mpr (by linarith [(div_lt_iff₀ (half_pos hε)).mp ht_T])
  exact (dist_triangle _ (-Real.log p / t) _).trans_lt
    ((add_lt_add (ht_unif w hw) h2).trans_eq (add_halves ε))

/-- Joint density `f_E2` of `X_E2` under `P₂` with respect to Lebesgue measure on `ℝ^2`. -/
def f_E2 (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f_E1 y * (f₂ (expToLaplaceVec y) / productLaplaceDensity (expToLaplaceVec y))

private lemma continuousOn_expToLaplace_Ioi : ContinuousOn expToLaplace (Set.Ioi 0) := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  let g₁ : ℝ → ℝ := fun y ↦ Real.log (1 - Real.exp (-y)) + Real.log 2
  let g₂ : ℝ → ℝ := fun y ↦ y - Real.log 2
  have hg₁_at : ∀ y > 0, ContinuousAt g₁ y := fun y hy ↦
    ((continuousAt_const.sub (continuous_exp.continuousAt.comp continuous_neg.continuousAt)).log
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))).ne').add continuousAt_const
  rcases lt_trichotomy y₀ (Real.log 2) with hy_lt | rfl | hy_gt
  · refine (hg₁_at y₀ hy₀).congr ?_
    filter_upwards [Iio_mem_nhds hy_lt] with y hy using (expToLaplace_of_le hy.le).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp
      (hg₁_at (Real.log 2) (Real.log_pos one_lt_two)) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
      (continuous_id.continuousAt.sub continuousAt_const : ContinuousAt g₂ (Real.log 2)) ε hε
    have hg₁_val : g₁ (Real.log 2) = 0 := by
      dsimp only [g₁]; rw [Real.exp_neg, Real.exp_log two_pos]
      norm_num; rw [one_div, Real.log_inv, neg_add_cancel]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy ↦ ?_⟩
    rw [expToLaplace_of_le le_rfl]; change dist (expToLaplace y) (g₁ (Real.log 2)) < ε
    rw [hg₁_val]
    by_cases hle : y ≤ Real.log 2
    · rw [expToLaplace_of_le hle, ← hg₁_val]; exact hb₁ (lt_of_lt_of_le hy (min_le_left _ _))
    · rw [expToLaplace_of_gt (lt_of_not_ge hle), ← sub_self (Real.log 2)]
      exact hb₂ (lt_of_lt_of_le hy (min_le_right _ _))
  · refine (continuous_id.continuousAt.sub continuousAt_const : ContinuousAt g₂ y₀).congr ?_
    filter_upwards [Ioi_mem_nhds hy_gt] with y hy using (expToLaplace_of_gt hy).symm

/-- `f_E2` is continuous on `{y | ∀ i, 0 < y i}` (and in particular on `(log 2, ∞)^2`). -/
theorem continuousOn_f_E2 :
    ContinuousOn f_E2 {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < y i} := by
  have hcomp_cont :
      ContinuousOn expToLaplaceVec {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < y i} :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn <|
      continuousOn_pi.mpr fun i ↦ continuousOn_expToLaplace_Ioi.comp
        (PiLp.continuous_apply 2 _ i).continuousOn fun _ hy ↦ hy i
  exact continuousOn_f_E1.mul
    ((continuous_f₂.comp_continuousOn hcomp_cont).div
      (continuous_productLaplaceDensity_two.comp_continuousOn hcomp_cont)
      fun _ _ ↦ (productLaplaceDensity_two_pos _).ne')

/-- On `(log 2, ∞)^2`, `f_E2 y = f₂ (y - (log 2) • onesVec)`. -/
theorem f_E2_eq_of_log_two_lt {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ i : Fin 2, Real.log 2 < y i) :
    f_E2 y = f₂ (y - (Real.log 2) • onesVec) := by
  have hy_pos : ∀ i : Fin 2, 0 < y i := fun i ↦ lt_trans (Real.log_pos one_lt_two) (hy i)
  have hpd_eq : productLaplaceDensity (y - (Real.log 2) • (onesVec (d := 2))) = f_E1 y := by
    have hp : productLaplaceDensity (y - (Real.log 2) • (onesVec (d := 2))) =
        (2 : ℝ)⁻¹ ^ 2 * Real.exp (-l1Gauge (y - (Real.log 2) • (onesVec (d := 2)))) := rfl
    rw [hp, l1Gauge_two_eq, f_E1_eq_of_pos hy_pos]
    have hc0 : (y - (Real.log 2) • (onesVec (d := 2))) 0 = y 0 - Real.log 2 := by simp
    have hc1 : (y - (Real.log 2) • (onesVec (d := 2))) 1 = y 1 - Real.log 2 := by simp
    rw [hc0, hc1, abs_of_pos (sub_pos.mpr (hy 0)), abs_of_pos (sub_pos.mpr (hy 1)),
      show -((y 0 - Real.log 2) + (y 1 - Real.log 2)) =
        -(y 0 + y 1) + (Real.log 2 + Real.log 2) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log two_pos]
    ring
  rw [f_E2, expToLaplaceVec_of_log_two_lt hy, hpd_eq,
    mul_div_cancel₀ _ (f_E1_eq_of_pos hy_pos ▸ Real.exp_pos _).ne']

/-- `X_E2` has exact joint density `f_E2` with respect to Lebesgue measure on `ℝ^2`. -/
theorem map_X_E2_eq_withDensity :
    P₂.map X_E2 = volume.withDensity (fun y ↦ ENNReal.ofReal (f_E2 y)) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let r : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (f₂ x / productLaplaceDensity x)
  have hr_meas : Measurable r :=
    (continuous_f₂.measurable.div continuous_productLaplaceDensity_two.measurable).ennreal_ofReal
  have hP₂_eq : P₂ =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (productLaplaceDensity x))).withDensity r := by
    rw [P₂, ← withDensity_mul _
      continuous_productLaplaceDensity_two.measurable.ennreal_ofReal hr_meas]
    congr 1 with x
    have hp_pos := productLaplaceDensity_two_pos x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']
  have hcomp_r : r = (r ∘ expToLaplaceVec) ∘ laplaceToExpVec := by
    ext x; simp [Function.comp_apply, rightInvOn_laplaceToExpVec (Set.mem_univ _)]
  have hmap₀ : (volume.withDensity (fun x ↦ ENNReal.ofReal (productLaplaceDensity x))).map
      laplaceToExpVec = volume.withDensity (fun y ↦ ENNReal.ofReal (f_E1 y)) := by
    have hcomp_l : (laplaceToExpVec (d := 2)) ∘ euclTwoEquiv.symm =
        euclTwoEquiv.symm ∘ Prod.map laplaceToExp laplaceToExp := by
      ext p i; fin_cases i <;> rfl
    rw [← prod_laplaceMeasure_map_euclTwo,
      Measure.map_map measurable_laplaceToExpVec euclTwoEquiv.symm.measurable, hcomp_l,
      ← Measure.map_map euclTwoEquiv.symm.measurable
        (measurable_laplaceToExp.prodMap measurable_laplaceToExp),
      ← Measure.map_prod_map _ _ measurable_laplaceToExp measurable_laplaceToExp,
      map_laplaceToExp_laplaceMeasure]
    have he : expMeasure 1 =
        volume.withDensity (fun y ↦ ENNReal.ofReal (exponentialPDFReal 1 y)) := rfl
    rw [he, prod_withDensity (measurable_exponentialPDFReal 1).ennreal_ofReal
      (measurable_exponentialPDFReal 1).ennreal_ofReal,
      MeasurableEquiv.map_withDensity, ← Measure.volume_eq_prod,
      volumePreserving_euclTwoEquiv_symm.map_eq]
    congr 1 with y
    simp only [MeasurableEquiv.symm_symm, euclTwoEquiv_apply]
    rw [← ENNReal.ofReal_mul (exponentialPDFReal_nonneg one_pos _)]
    rfl
  have hfE1_m : Measurable f_E1 :=
    ((measurable_exponentialPDFReal 1).comp (PiLp.continuous_apply 2 _ 0).measurable).mul
      ((measurable_exponentialPDFReal 1).comp (PiLp.continuous_apply 2 _ 1).measurable)
  rw [show X_E2 = laplaceToExpVec from rfl, hP₂_eq, hcomp_r,
    Measure.map_withDensity_comp measurable_laplaceToExpVec
      (hr_meas.comp measurable_expToLaplaceVec), hmap₀,
    ← withDensity_mul _ hfE1_m.ennreal_ofReal (hr_meas.comp measurable_expToLaplaceVec)]
  congr 1 with y
  rw [Pi.mul_apply]
  dsimp only [Function.comp_apply, r]
  rw [← ENNReal.ofReal_mul (f_E1_nonneg y)]
  rfl

/-- `f_E2` satisfies uniform gauge convergence to `l1Gauge` on `positiveUnitSphere 2`. -/
theorem tendstoUniformlyOn_f_E2_positiveUnitSphere :
    TendstoUniformlyOn
      (fun (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) ↦ -Real.log (f_E2 (t • w)) / t)
      (l1Gauge (d := 2)) atTop (positiveUnitSphere 2) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbase_unif := Metric.tendstoUniformlyOn_iff.mp
    tendstoUniformlyOn_f_E1_positiveUnitSphere (ε / 2) (half_pos hε)
  let T : ℝ := Real.log 2 / (ε / 2)
  filter_upwards [hbase_unif, eventually_gt_atTop (max T 0)] with t ht_unif ht w hw
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht_T : T < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hf1_pos : 0 < f_E1 (t • w) := by
    rw [f_E1_eq_of_pos fun i ↦ mul_pos ht_pos (hw.2 i)]; exact Real.exp_pos _
  let z := expToLaplaceVec (t • w)
  let r : ℝ := f₂ z / productLaplaceDensity z
  have hr_pos : 0 < r := div_pos (f₂_pos z) (productLaplaceDensity_two_pos z)
  have h2 : dist (-Real.log (f_E1 (t • w)) / t) (-Real.log (f_E2 (t • w)) / t) < ε / 2 := by
    rw [Real.dist_eq, abs_sub_comm, show f_E2 (t • w) = f_E1 (t • w) * r from rfl,
      Real.log_mul hf1_pos.ne' hr_pos.ne',
      show -(Real.log (f_E1 (t • w)) + Real.log r) / t - -Real.log (f_E1 (t • w)) / t =
        -Real.log r / t by ring,
      abs_div, abs_neg, abs_of_pos ht_pos]
    calc |Real.log r| / t ≤ Real.log 2 / t :=
          div_le_div_of_nonneg_right
            (abs_log_div_le_log_two (productLaplaceDensity_two_pos z)
              (f₂_lower_bound z) (f₂_upper_bound z)) ht_pos.le
      _ < ε / 2 := (div_lt_iff₀ ht_pos).mpr (by linarith [(div_lt_iff₀ (half_pos hε)).mp ht_T])
  exact (dist_triangle _ (-Real.log (f_E1 (t • w)) / t) _).trans_lt
    ((add_lt_add (ht_unif w hw) h2).trans_eq (add_halves ε))

private lemma lt_laplaceToExp_iff_of_log_two_lt {c y : ℝ} (hc : Real.log 2 < c) :
    c < laplaceToExp y ↔ c - Real.log 2 < y := by
  have h1 := strictMonoOn_expToLaplace.lt_iff_lt
    (lt_trans (Real.log_pos one_lt_two) hc) (laplaceToExp_pos y)
  rw [rightInvOn_laplaceToExp (Set.mem_univ y), expToLaplace_of_gt hc] at h1
  exact h1.symm

private lemma setIntegral_Ioi_doubleTent_sub (a c : ℝ) :
    ∫ u in Set.Ioi a, doubleTent (u - c) = ∫ s in Set.Ioi (a - c), doubleTent s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self (fun s ↦ (Set.Ioi (a - c)).indicator doubleTent s) c]
  congr 1 with u
  by_cases hu : a < u <;> simp [hu, sub_lt_sub_iff_right]

private lemma P₂_real_rect_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P₂.real {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ b < x 1} =
      (1 / 4 : ℝ) * Real.exp (-(a + b)) +
        ∑' k : ℕ, bumpAmp k * (∫ s in Set.Ioi (a - 15 * (k : ℝ)), doubleTent s) *
          (∫ t in Set.Ioi (b - 20 * (k : ℝ)), doubleTent t) := by
  have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ b < x 1} :=
    ((PiLp.continuous_apply 2 _ 0).measurable measurableSet_Ioi).inter
      ((PiLp.continuous_apply 2 _ 1).measurable measurableSet_Ioi)
  rw [P₂_real_eq_setIntegral hS,
    show f₂ = fun x ↦ productLaplaceDensity x + pertDensity x from rfl,
    integral_add integrable_productLaplaceDensity_two.integrableOn
      integrable_pertDensity.integrableOn]
  have hfn : (productLaplaceDensity (d := 2)) = fun x : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.Probability.laplacePDFReal 0 1 (x 0) *
        TauCeti.Probability.laplacePDFReal 0 1 (x 1) :=
    funext productLaplaceDensity_two_eq
  have hprod : ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioi a ∧ x 1 ∈ Set.Ioi b},
      productLaplaceDensity x = (1 / 4 : ℝ) * Real.exp (-(a + b)) := by
    rw [hfn, setIntegral_euclTwo_mul,
      TauCeti.Probability.integral_laplacePDFReal_Ioi one_pos ha,
      TauCeti.Probability.integral_laplacePDFReal_Ioi one_pos hb]
    simp only [sub_zero, div_one, neg_add, Real.exp_add]; ring
  change (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioi a ∧ x 1 ∈ Set.Ioi b},
      productLaplaceDensity x) +
    (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioi a ∧ x 1 ∈ Set.Ioi b},
      pertDensity x) = _
  rw [hprod, setIntegral_pertDensity_rect_eq_tsum (Set.Ioi a) (Set.Ioi b)
    measurableSet_Ioi measurableSet_Ioi]
  congr 2 with k
  rw [setIntegral_Ioi_doubleTent_sub, setIntegral_Ioi_doubleTent_sub]

/-- For EVERY `w' ∈ positiveUnitSphere 2`, eventually as `u → ∞`,
`P₂.real {x | ∀ i, u < X_E2 x i / w' i} = Real.exp (-(w' 0 + w' 1) * u)` identically. -/
theorem P₂_real_X_E2_tail_eventually {w' : EuclideanSpace ℝ (Fin 2)}
    (hw' : w' ∈ positiveUnitSphere 2) :
    ∀ᶠ u : ℝ in atTop,
      P₂.real {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, u < X_E2 x i / w' i} =
        Real.exp (-(w' 0 + w' 1) * u) := by
  let U₀ : ℝ := max (Real.log 2 / min (w' 0) (w' 1))
    (if 4 * w' 0 - 3 * w' 1 = 0 then 0 else (Real.log 2 + 7 / 20) / |4 * w' 0 - 3 * w' 1|)
  filter_upwards [eventually_gt_atTop U₀] with u hu
  have hmin_pos : 0 < min (w' 0) (w' 1) := lt_min (hw'.2 0) (hw'.2 1)
  have hu_log : Real.log 2 / min (w' 0) (w' 1) < u := lt_of_le_of_lt (le_max_left _ _) hu
  have hu_pos : 0 < u := lt_of_le_of_lt (by positivity) hu_log
  have hwu0 : Real.log 2 < w' 0 * u := by
    have := (div_lt_iff₀ hmin_pos).mp hu_log
    linarith [mul_le_mul_of_nonneg_right (min_le_left (w' 0) (w' 1)) hu_pos.le]
  have hwu1 : Real.log 2 < w' 1 * u := by
    have := (div_lt_iff₀ hmin_pos).mp hu_log
    linarith [mul_le_mul_of_nonneg_right (min_le_right (w' 0) (w' 1)) hu_pos.le]
  let a₀ : ℝ := w' 0 * u - Real.log 2
  let a₁ : ℝ := w' 1 * u - Real.log 2
  have ha₀ : 0 ≤ a₀ := (sub_pos.mpr hwu0).le
  have ha₁ : 0 ≤ a₁ := (sub_pos.mpr hwu1).le
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, u < X_E2 x i / w' i} =
      {x : EuclideanSpace ℝ (Fin 2) | a₀ < x 0 ∧ a₁ < x 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, X_E2, laplaceToExpVec_apply]
    rw [lt_div_iff₀ (hw'.2 0), lt_div_iff₀ (hw'.2 1), mul_comm u (w' 0), mul_comm u (w' 1),
      lt_laplaceToExp_iff_of_log_two_lt hwu0, lt_laplaceToExp_iff_of_log_two_lt hwu1]
  rw [hset, P₂_real_rect_of_nonneg ha₀ ha₁]
  have hpert_zero : ∀ k : ℕ,
      bumpAmp k * (∫ s in Set.Ioi (a₀ - 15 * (k : ℝ)), doubleTent s) *
        (∫ t in Set.Ioi (a₁ - 20 * (k : ℝ)), doubleTent t) = 0 := by
    intro k
    by_cases hk : a₀ - 15 * (k : ℝ) ≤ -(2 * δ) ∨ 2 * δ ≤ a₀ - 15 * (k : ℝ)
    · rcases hk with hle | hge
      · rw [setIntegral_Ioi_doubleTent_eq_zero_of_le hle, mul_zero, zero_mul]
      · rw [setIntegral_Ioi_doubleTent_eq_zero_of_ge hge, mul_zero, zero_mul]
    · by_cases hk1 : a₁ - 20 * (k : ℝ) ≤ -(2 * δ) ∨ 2 * δ ≤ a₁ - 20 * (k : ℝ)
      · rcases hk1 with hle | hge
        · rw [setIntegral_Ioi_doubleTent_eq_zero_of_le hle, mul_zero]
        · rw [setIntegral_Ioi_doubleTent_eq_zero_of_ge hge, mul_zero]
      · exfalso
        rw [not_or, not_le, not_le] at hk hk1
        have hcomb : |4 * a₀ - 3 * a₁| < 7 / 20 := by
          rw [show 4 * a₀ - 3 * a₁ = 4 * (a₀ - 15 * (k : ℝ)) - 3 * (a₁ - 20 * (k : ℝ)) by ring]
          calc |4 * (a₀ - 15 * (k : ℝ)) - 3 * (a₁ - 20 * (k : ℝ))|
              ≤ |4 * (a₀ - 15 * (k : ℝ))| + |3 * (a₁ - 20 * (k : ℝ))| := abs_sub _ _
            _ = 4 * |a₀ - 15 * (k : ℝ)| + 3 * |a₁ - 20 * (k : ℝ)| := by
                rw [abs_mul (4 : ℝ), abs_mul (3 : ℝ),
                  abs_of_pos (by norm_num : (0 : ℝ) < 4),
                  abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            _ < 4 * (2 * δ) + 3 * (2 * δ) := by linarith [abs_lt.mpr hk, abs_lt.mpr hk1]
            _ = 7 / 20 := by norm_num [δ]
        rw [show 4 * a₀ - 3 * a₁ = (4 * w' 0 - 3 * w' 1) * u - Real.log 2 by
          dsimp only [a₀, a₁]; ring] at hcomb
        by_cases hslope : 4 * w' 0 - 3 * w' 1 = 0
        · rw [hslope, zero_mul, zero_sub, abs_neg, abs_of_pos (Real.log_pos one_lt_two)] at hcomb
          linarith [Real.log_two_gt_d9]
        · have hu_slope : (Real.log 2 + 7 / 20) / |4 * w' 0 - 3 * w' 1| < u := by
            simpa [hslope] using lt_of_le_of_lt (le_max_right _ _) hu
          have hmul : Real.log 2 + 7 / 20 < |4 * w' 0 - 3 * w' 1| * u := by
            rw [mul_comm]; exact (div_lt_iff₀ (abs_pos.mpr hslope)).mp hu_slope
          have htri := abs_sub_abs_le_abs_sub ((4 * w' 0 - 3 * w' 1) * u) (Real.log 2)
          rw [abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.log_pos one_lt_two)] at htri
          linarith
  simp_rw [hpert_zero, tsum_zero, add_zero]
  have ha_eq : -(a₀ + a₁) = -(w' 0 + w' 1) * u + (Real.log 2 + Real.log 2) := by
    dsimp only [a₀, a₁]; ring
  rw [ha_eq, Real.exp_add, Real.exp_add, Real.exp_log two_pos]
  ring

/-- `X_E2` satisfies `HasAngularDependence` on all of `positiveUnitSphere 2` with
`λ(w') = w' 0 + w' 1` and `L(w', ·) ≡ 1`. -/
theorem hasAngularDependence_X_E2 :
    HasAngularDependence P₂ X_E2 (fun w' ↦ w' 0 + w' 1) (fun _ _ ↦ 1) := by
  rw [hasAngularDependence_def]
  intro w' hw'
  refine ⟨Asymptotics.isSlowlyVarying_const one_pos, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [P₂_real_X_E2_tail_eventually hw'] with u hu
  rw [hu, one_mul, div_self (Real.exp_pos _).ne']

/-- Counterexample angle `w* = (3 / 5, 4 / 5) ∈ positiveUnitSphere 2`. -/
def wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]

/-- `wStar ∈ positiveUnitSphere 2`. -/
theorem wStar_mem_positiveUnitSphere : wStar ∈ positiveUnitSphere 2 := by
  rw [mem_positiveUnitSphere_iff, mem_sphere_zero_iff_norm]
  refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [wStar]⟩
  rw [← sq_eq_sq₀ (norm_nonneg wStar) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [wStar]; norm_num

private lemma P₂_real_X₂_tail_wStar {u : ℝ} (hu : 0 ≤ u) :
    P₂.real {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, u < X₂ x i / wStar i} =
      (1 / 4 : ℝ) * Real.exp (-(7 / 5 : ℝ) * u) +
        ∑' k : ℕ, bumpAmp k * (∫ s in Set.Ioi ((3 / 5 : ℝ) * u - 15 * (k : ℝ)), doubleTent s) *
          (∫ t in Set.Ioi ((4 / 5 : ℝ) * u - 20 * (k : ℝ)), doubleTent t) := by
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, u < X₂ x i / wStar i} =
      {x : EuclideanSpace ℝ (Fin 2) | (3 / 5 : ℝ) * u < x 0 ∧ (4 / 5 : ℝ) * u < x 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, X₂, id_eq]
    rw [lt_div_iff₀ (wStar_mem_positiveUnitSphere.2 0),
      lt_div_iff₀ (wStar_mem_positiveUnitSphere.2 1),
      show wStar 0 = 3 / 5 from rfl, show wStar 1 = 4 / 5 from rfl, mul_comm u, mul_comm u]
  rw [hset, P₂_real_rect_of_nonneg (by linarith) (by linarith),
    show (3 / 5 : ℝ) * u + (4 / 5 : ℝ) * u = (7 / 5 : ℝ) * u by ring, neg_mul]

private lemma P₂_real_X₂_tail_u (k : ℕ) (hk : 1 ≤ k) :
    P₂.real {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, (25 * (k : ℝ)) < X₂ x i / wStar i} =
      ((1 / 4 : ℝ) + δ ^ 2 * Real.exp (-1 / 10) / 8) *
        Real.exp (-(7 / 5 : ℝ) * (25 * (k : ℝ))) := by
  rw [P₂_real_X₂_tail_wStar (by positivity)]
  have htsum : (∑' m : ℕ,
      bumpAmp m * (∫ s in Set.Ioi ((3 / 5 : ℝ) * (25 * (k : ℝ)) - 15 * (m : ℝ)), doubleTent s) *
        (∫ t in Set.Ioi ((4 / 5 : ℝ) * (25 * (k : ℝ)) - 20 * (m : ℝ)), doubleTent t)) =
      bumpAmp k * δ * δ := by
    rw [tsum_eq_single k]
    · rw [show (3 / 5 : ℝ) * (25 * (k : ℝ)) - 15 * (k : ℝ) = 0 by ring,
        show (4 / 5 : ℝ) * (25 * (k : ℝ)) - 20 * (k : ℝ) = 0 by ring,
        setIntegral_Ioi_zero_doubleTent]
    · intro m hm
      rw [show (3 / 5 : ℝ) * (25 * (k : ℝ)) - 15 * (m : ℝ) = 15 * ((k : ℝ) - m) by ring]
      rcases lt_or_gt_of_ne hm with hm_lt | hm_gt
      · have h1 : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hm_lt
        push_cast at h1
        rw [setIntegral_Ioi_doubleTent_eq_zero_of_ge (by norm_num [δ]; linarith),
          mul_zero, zero_mul]
      · have h1 : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm_gt
        push_cast at h1
        rw [setIntegral_Ioi_doubleTent_eq_zero_of_le (by norm_num [δ]; linarith),
          mul_zero, zero_mul]
  have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hamp : bumpAmp k = (1 / 8 : ℝ) * Real.exp (-35 * (k : ℝ) - 1 / 10) := by
    rw [bumpAmp, ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]
  rw [htsum, hamp, show -35 * (k : ℝ) - 1 / 10 = -1 / 10 + -(7 / 5 : ℝ) * (25 * (k : ℝ)) by ring,
    Real.exp_add]
  ring

private lemma P₂_real_X₂_tail_shift_zero (k : ℕ) {c : ℝ} (hc0 : 2 * δ ≤ (3 / 5 : ℝ) * c)
    (hc1 : (3 / 5 : ℝ) * c ≤ 15 - 2 * δ) :
    P₂.real {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, (25 * (k : ℝ) + c) < X₂ x i / wStar i} =
      (1 / 4 : ℝ) * Real.exp (-(7 / 5 : ℝ) * (25 * (k : ℝ) + c)) := by
  have hc_nn : 0 ≤ c := by linarith [δ_pos]
  rw [P₂_real_X₂_tail_wStar (by positivity)]
  have hzero : ∀ m : ℕ,
      bumpAmp m * (∫ s in Set.Ioi ((3 / 5 : ℝ) * (25 * (k : ℝ) + c) - 15 * (m : ℝ)), doubleTent s) *
        (∫ t in Set.Ioi ((4 / 5 : ℝ) * (25 * (k : ℝ) + c) - 20 * (m : ℝ)), doubleTent t) = 0 := by
    intro m
    rw [show (3 / 5 : ℝ) * (25 * (k : ℝ) + c) - 15 * (m : ℝ) =
      15 * ((k : ℝ) - m) + (3 / 5 : ℝ) * c by ring]
    rcases le_or_gt m k with hmk | hmk
    · have hm_le : (m : ℝ) ≤ k := by exact_mod_cast hmk
      rw [setIntegral_Ioi_doubleTent_eq_zero_of_ge (by nlinarith), mul_zero, zero_mul]
    · have hm_ge : (k : ℝ) + 1 ≤ m := by exact_mod_cast (hmk : k + 1 ≤ m)
      rw [setIntegral_Ioi_doubleTent_eq_zero_of_le (by nlinarith), mul_zero, zero_mul]
  simp_rw [hzero, tsum_zero, add_zero]

private lemma ratio_shift_alg {L' : ℝ → ℝ} {lam' a b p₁ p₂ c₁ c₂ : ℝ}
    (haL : L' (Real.exp a) ≠ 0) (hbL : L' (Real.exp b) ≠ 0) (hba : b - a = 1)
    (hp₁ : p₁ = c₁ * Real.exp (-(7 / 5 : ℝ) * a))
    (hp₂ : p₂ = c₂ * Real.exp (-(7 / 5 : ℝ) * b)) :
    (p₂ / (L' (Real.exp b) * Real.exp (-lam' * b))) /
        (p₁ / (L' (Real.exp a) * Real.exp (-lam' * a))) *
        (L' (Real.exp b) / L' (Real.exp a)) =
      (c₂ / c₁) * Real.exp (lam' - 7 / 5) := by
  rw [hp₁, hp₂]
  have hexp : Real.exp (-(7 / 5 : ℝ) * b) / Real.exp (-(7 / 5 : ℝ) * a) *
      (Real.exp (-lam' * a) / Real.exp (-lam' * b)) = Real.exp (lam' - 7 / 5) := by
    rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    have : -(7 / 5 : ℝ) * b - -(7 / 5 : ℝ) * a + (-lam' * a - -lam' * b) =
        (lam' - 7 / 5) * (b - a) := by ring
    rw [this, hba, mul_one]
  calc (c₂ * Real.exp (-(7 / 5 : ℝ) * b) / (L' (Real.exp b) * Real.exp (-lam' * b))) /
        (c₁ * Real.exp (-(7 / 5 : ℝ) * a) / (L' (Real.exp a) * Real.exp (-lam' * a))) *
        (L' (Real.exp b) / L' (Real.exp a))
      = (c₂ / c₁) * (Real.exp (-(7 / 5 : ℝ) * b) / Real.exp (-(7 / 5 : ℝ) * a) *
          (Real.exp (-lam' * a) / Real.exp (-lam' * b))) := by
        field_simp [haL, hbL, (Real.exp_pos _).ne']
    _ = (c₂ / c₁) * Real.exp (lam' - 7 / 5) := by rw [hexp]

/-- At `wStar = (3/5, 4/5)`, no exponent `lam'` and slowly varying function `L'` satisfy
`P₂.real {∀ i, u < X₂_i / wStar_i} / (L' (exp u) * exp (-lam' * u)) → 1` as `u → ∞`. -/
theorem not_exists_slowlyVarying_prop_2_6_at_wStar :
    ¬ ∃ (lam' : ℝ) (L' : ℝ → ℝ),
      Asymptotics.IsSlowlyVarying L' ∧
      Tendsto
        (fun u ↦ P₂.real {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, u < X₂ x i / wStar i} /
          (L' (Real.exp u) * Real.exp (-lam' * u)))
        atTop (𝓝 1) := by
  rintro ⟨lam', L', hL', htend⟩
  let R : ℝ → ℝ := fun u ↦
    P₂.real {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, u < X₂ x i / wStar i} /
      (L' (Real.exp u) * Real.exp (-lam' * u))
  let c : ℝ := δ ^ 2 * Real.exp (-1 / 10) / 8
  have hc_pos : 0 < c := by dsimp only [c]; have := δ_pos; positivity
  let u_seq : ℕ → ℝ := fun k ↦ 25 * (k : ℝ)
  let v₁_seq : ℕ → ℝ := fun k ↦ 25 * (k : ℝ) + 1
  let v₂_seq : ℕ → ℝ := fun k ↦ 25 * (k : ℝ) + 2
  have hu_top : Tendsto u_seq atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 25)
  have hv₁_top : Tendsto v₁_seq atTop atTop := hu_top.atTop_add tendsto_const_nhds
  have hv₂_top : Tendsto v₂_seq atTop atTop := hu_top.atTop_add tendsto_const_nhds
  have hL_ratio (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
      Tendsto (fun k : ℕ ↦ L' (Real.exp (s k + 1)) / L' (Real.exp (s k))) atTop (𝓝 1) := by
    refine ((hL'.tendsto_div (Real.exp_pos 1)).comp (Real.tendsto_exp_atTop.comp hs)).congr
      fun k ↦ ?_
    dsimp only [Function.comp_apply]; rw [add_comm (s k) 1, Real.exp_add]
  have hL_pos_u := (Real.tendsto_exp_atTop.comp hu_top).eventually hL'.eventually_pos
  have hL_pos_v₁ := (Real.tendsto_exp_atTop.comp hv₁_top).eventually hL'.eventually_pos
  have hL_pos_v₂ := (Real.tendsto_exp_atTop.comp hv₂_top).eventually hL'.eventually_pos
  have hlam_lim : Tendsto (fun _k : ℕ ↦ ((1 / 4 : ℝ) / (1 / 4 : ℝ)) * Real.exp (lam' - 7 / 5))
      atTop (𝓝 1) := by
    have hprod :=
      ((htend.comp hv₂_top).div (htend.comp hv₁_top) one_ne_zero).mul (hL_ratio v₁_seq hv₁_top)
    rw [div_one, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hL_pos_v₁, hL_pos_v₂] with k hL₁ hL₂
    change (R (v₂_seq k) / R (v₁_seq k)) *
        (L' (Real.exp (v₁_seq k + 1)) / L' (Real.exp (v₁_seq k))) = _
    rw [show v₁_seq k + 1 = v₂_seq k by dsimp only [v₁_seq, v₂_seq]; ring]
    exact ratio_shift_alg hL₁.ne' hL₂.ne' (by dsimp only [v₁_seq, v₂_seq]; ring)
      (P₂_real_X₂_tail_shift_zero k (by norm_num [δ]) (by norm_num [δ]))
      (P₂_real_X₂_tail_shift_zero k (by norm_num [δ]) (by norm_num [δ]))
  have hlam_eq : lam' = 7 / 5 := by
    have heq : Real.exp (lam' - 7 / 5) = 1 := by
      simpa using tendsto_nhds_unique tendsto_const_nhds hlam_lim
    have hlog := congrArg Real.log heq
    simp only [Real.log_exp, Real.log_one] at hlog
    linarith
  have hc_lim :
      Tendsto (fun _k : ℕ ↦ ((1 / 4 : ℝ) / ((1 / 4 : ℝ) + c)) * Real.exp (lam' - 7 / 5))
        atTop (𝓝 1) := by
    have hprod :=
      ((htend.comp hv₁_top).div (htend.comp hu_top) one_ne_zero).mul (hL_ratio u_seq hu_top)
    rw [div_one, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hL_pos_u, hL_pos_v₁] with k hk hLu hLv₁
    change (R (v₁_seq k) / R (u_seq k)) *
        (L' (Real.exp (u_seq k + 1)) / L' (Real.exp (u_seq k))) = _
    rw [show u_seq k + 1 = v₁_seq k by rfl]
    exact ratio_shift_alg hLu.ne' hLv₁.ne' (by dsimp only [u_seq, v₁_seq]; ring)
      (P₂_real_X₂_tail_u k hk)
      (P₂_real_X₂_tail_shift_zero k (by norm_num [δ]) (by norm_num [δ]))
  have hc_eq : ((1 / 4 : ℝ) / ((1 / 4 : ℝ) + c)) * Real.exp (lam' - 7 / 5) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds hc_lim
  rw [hlam_eq, sub_self, Real.exp_zero, mul_one, div_eq_one_iff_eq (by linarith)] at hc_eq
  linarith

/-- The continuous strictly positive double-tent density `f₂` on `ℝ^2` satisfies exact
`Laplace(0, 1)` and `Exp(1)` coordinate marginals, `HasGaugeConvergence f₂ l1Gauge`,
`HasPosGaugeConvergence f_E2 l1Gauge`, and `HasAngularDependence P₂ X_E2` on `positiveUnitSphere 2`,
yet at `wStar = (3/5, 4/5)` no slowly varying `L'` and exponent `lam'` capture the Laplace joint
tail of `X₂`. -/
theorem prop_2_6_counterexample_double_tent :
    IsProbabilityMeasure P₂ ∧
      Continuous f₂ ∧
      (∀ x, (1 / 2 : ℝ) * productLaplaceDensity x ≤ f₂ x) ∧
      (∀ x, 0 < f₂ x) ∧
      ∫ x, f₂ x = 1 ∧
      (∀ i : Fin 2, HasLaw (fun x ↦ X₂ x i) (TauCeti.Probability.laplaceMeasure 0 1) P₂) ∧
      (∀ i : Fin 2, HasLaw (fun x ↦ X_E2 x i) (expMeasure 1) P₂) ∧
      HasGaugeConvergence f₂ (l1Gauge (d := 2)) ∧
      ContinuousOn f_E2 {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < y i} ∧
      P₂.map X_E2 = volume.withDensity (fun y ↦ ENNReal.ofReal (f_E2 y)) ∧
      HasPosGaugeConvergence f_E2 (l1Gauge (d := 2)) ∧
      HasAngularDependence P₂ X_E2 (fun w' ↦ w' 0 + w' 1) (fun _ _ ↦ 1) ∧
      wStar ∈ positiveUnitSphere 2 ∧
      ¬ ∃ (lam' : ℝ) (L' : ℝ → ℝ),
        Asymptotics.IsSlowlyVarying L' ∧
        Tendsto
          (fun u ↦ P₂.real {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, u < X₂ x i / wStar i} /
            (L' (Real.exp u) * Real.exp (-lam' * u)))
          atTop (𝓝 1) := by
  have hgE2 : HasPosGaugeConvergence f_E2 (l1Gauge (d := 2)) :=
    ⟨hasGaugeConvergence_f₂.continuous_gauge, hasGaugeConvergence_f₂.nonneg_gauge,
      hasGaugeConvergence_f₂.smul_pos_gauge,
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht w hw ↦ mul_pos
        (f_E1_eq_of_pos (x := t • w) (fun i ↦ mul_pos ht (hw.2 i)) ▸ Real.exp_pos _)
        (div_pos (f₂_pos _) (productLaplaceDensity_two_pos _)),
      tendstoUniformlyOn_f_E2_positiveUnitSphere⟩
  exact ⟨instIsProbabilityMeasureP₂, continuous_f₂, f₂_lower_bound, f₂_pos, integral_f₂,
    hasLaw_X₂_coord, hasLaw_X_E2_coord, hasGaugeConvergence_f₂, continuousOn_f_E2,
    map_X_E2_eq_withDensity, hgE2, hasAngularDependence_X_E2, wStar_mem_positiveUnitSphere,
    not_exists_slowlyVarying_prop_2_6_at_wStar⟩

end CounterexampleTwo

end Papers.arxiv_2406_19936
