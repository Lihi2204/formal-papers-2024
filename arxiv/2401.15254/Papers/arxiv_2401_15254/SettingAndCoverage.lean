module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Eugene Ndiaye,
   "Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary
   Predictors", arXiv:2401.15254 (v1), https://arxiv.org/abs/2401.15254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15254.BinomialDominance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Conditional

/-!
# Problem Setting, Residual Intervals, and Finite-Sample Coverage Guarantees

This module formalizes the linear regression model, conditional quantile balance assumptions,
residual intervals, single-point coverage, finite-sample confidence region coverage guarantees,
and predictor independence conditions, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15254.linearResponse`, `Papers.arxiv_2401_15254.residualInterval`:
  linear response model and residual intervals between observed and predicted responses.
* `Papers.arxiv_2401_15254.condQuantileBalance`,
  `Papers.arxiv_2401_15254.noiseQuantileBalance`: conditional quantile balance `d_ε(x)` and its
  measurability, integrability, expectation bound, and multiplicative scaling stability.
* `Papers.arxiv_2401_15254.ae_condDistrib_mem_residualInterval`,
  `Papers.arxiv_2401_15254.conformal_window_of_expectation`,
  `Papers.arxiv_2401_15254.conformal_window_of_forall`,
  `Papers.arxiv_2401_15254.conformal_window`: single-point residual interval coverage bounds.
* `Papers.arxiv_2401_15254.coverageCount`, `Papers.arxiv_2401_15254.confidenceRegion`,
  `Papers.arxiv_2401_15254.riiConfidenceRegion`,
  `Papers.arxiv_2401_15254.riiConfidenceRegionPos`,
  `Papers.arxiv_2401_15254.CondIndepNoise`: coverage counts, confidence regions, and conditional
  noise independence.
* `Papers.arxiv_2401_15254.coverage_guarantee_of_expectation`,
  `Papers.arxiv_2401_15254.coverage_guarantee_of_forall`,
  `Papers.arxiv_2401_15254.coverage_guarantee`,
  `Papers.arxiv_2401_15254.riiConfidenceRegion_coverage`,
  `Papers.arxiv_2401_15254.riiConfidenceRegionPos_coverage`,
  `Papers.arxiv_2401_15254.condIndepFun_of_indep_train`,
  `Papers.arxiv_2401_15254.condIndepFun_of_deterministic_pred`: finite-sample coverage
  guarantees and training-sample independence criteria.

## Source correspondence

* `linearResponse` and `residualInterval` formalize Eqs. (1) and (6) of Guille-Escuret and Ndiaye
  (`arXiv:2401.15254v1`, Sections 3 and 4.1).
* `condQuantileBalance` and `noiseQuantileBalance` formalize $d_\varepsilon(X)$ together with
  Assumptions 2 and 3 (Eqs. (2)–(3)) and the multiplicative noise stability property (Section 3.1).
* `ae_condDistrib_mem_residualInterval` and `conformal_window` formalize Lemma 1 / Eq. (7)
  (Section 4.1 and Appendix A.1).
* `CondIndepNoise` formalizes Assumption 1 (Section 3.1) in the form required for product
  disintegration across test coordinates.
* `coverageCount`, `confidenceRegion`, `riiConfidenceRegion`, `riiConfidenceRegionPos`,
  `coverage_guarantee`, `riiConfidenceRegion_coverage`, `riiConfidenceRegionPos_coverage`,
  `condIndepFun_of_indep_train`, and `condIndepFun_of_deterministic_pred` formalize Eqs. (5) and
  (8)–(10), Theorem 1, Proposition 1, and Remark 1 (Section 4.2 and Appendix A.2–A.3).

## Formalization Notes

* In Eq. (9) of `arXiv:2401.15254v1`, the threshold $k_{n_{\mathrm{te}}}(\alpha, b)$ ranges
  over $\{1, \dots, n_{\mathrm{te}}\}$, which is empty when $(1 - b)^{n_{\mathrm{te}}} > \alpha$.
  Accordingly, `riiConfidenceRegion` uses the zero-inclusive threshold `kThreshold` (valid for
  all $\alpha \ge 0$), while `riiConfidenceRegionPos` uses `kThresholdPositive` and matches
  `riiConfidenceRegion` under $(1 - b)^{n_{\mathrm{te}}} \le \alpha$ and $n_{\mathrm{te}} \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2401_15254

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal InnerProductSpace ProbabilityTheory

attribute [local instance] Classical.propDecidable

private lemma measurable_inner_const {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) => ⟪θ, x⟫_ℝ) :=
  (innerSL ℝ θ).continuous.measurable

private lemma probReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

/-! ### Linear Model and Residual Intervals -/

/-- Linear response `⟪θ, x⟫_ℝ + e` for parameter `θ`, feature vector `x`, and noise `e`. -/
noncomputable def linearResponse {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) (e : ℝ) : ℝ :=
  ⟪θ, x⟫_ℝ + e

/-- Definitional unfolding lemma for `linearResponse`. -/
@[simp] theorem linearResponse_def {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) (e : ℝ) :
    linearResponse θ x e = ⟪θ, x⟫_ℝ + e := rfl

/-- Closed residual interval `[min y yhat, max y yhat]` between response `y` and prediction
`yhat`. -/
def residualInterval (y yhat : ℝ) : Set ℝ := Set.Icc (min y yhat) (max y yhat)

/-- Definitional unfolding lemma for `residualInterval`. -/
theorem residualInterval_def (y yhat : ℝ) :
    residualInterval y yhat = Set.Icc (min y yhat) (max y yhat) := rfl

/-- Membership characterization for `residualInterval`. -/
@[simp] theorem mem_residualInterval_iff (z y yhat : ℝ) :
    z ∈ residualInterval y yhat ↔ min y yhat ≤ z ∧ z ≤ max y yhat := Iff.rfl

/-- `residualInterval y yhat` coincides with the unordered closed interval `Set.uIcc y yhat`. -/
theorem residualInterval_eq_uIcc (y yhat : ℝ) : residualInterval y yhat = Set.uIcc y yhat := rfl

/-- Symmetry of `residualInterval` in its two endpoints. -/
theorem residualInterval_comm (y yhat : ℝ) : residualInterval y yhat = residualInterval yhat y := by
  rw [residualInterval_def, residualInterval_def, min_comm, max_comm]

/-- Every residual interval is Borel measurable. -/
@[simp] theorem measurableSet_residualInterval (y yhat : ℝ) :
    MeasurableSet (residualInterval y yhat) := measurableSet_Icc

/-- The left endpoint `y` belongs to `residualInterval y yhat`. -/
theorem self_mem_residualInterval_left (y yhat : ℝ) : y ∈ residualInterval y yhat :=
  ⟨min_le_left y yhat, le_max_left y yhat⟩

/-- The right endpoint `yhat` belongs to `residualInterval y yhat`. -/
theorem self_mem_residualInterval_right (y yhat : ℝ) : yhat ∈ residualInterval y yhat :=
  ⟨min_le_right y yhat, le_max_right y yhat⟩

private lemma mem_residualInterval_of_le_of_nonpos {z yhat e : ℝ} (hzy : z ≤ yhat) (he : e ≤ 0) :
    z ∈ residualInterval (z + e) yhat :=
  ⟨(min_le_left (z + e) yhat).trans (by linarith), hzy.trans (le_max_right (z + e) yhat)⟩

private lemma mem_residualInterval_of_ge_of_nonneg {z yhat e : ℝ} (hyz : yhat ≤ z) (he : 0 ≤ e) :
    z ∈ residualInterval (z + e) yhat :=
  ⟨(min_le_right (z + e) yhat).trans hyz, (by linarith : z ≤ z + e).trans (le_max_left _ _)⟩

private lemma measurableSet_residualInterval_prod (z : ℝ) :
    MeasurableSet {p : ℝ × ℝ | z ∈ residualInterval p.1 p.2} := by
  rw [show {p : ℝ × ℝ | z ∈ residualInterval p.1 p.2} =
      {p : ℝ × ℝ | min p.1 p.2 ≤ z} ∩ {p : ℝ × ℝ | z ≤ max p.1 p.2} from
    Set.ext fun p => by simp [mem_residualInterval_iff]]
  exact (measurableSet_le (measurable_fst.min measurable_snd) measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.max measurable_snd))

private lemma measurableSet_inner_mem_residualInterval {α : Type*} [MeasurableSpace α] {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (φ : α → EuclideanSpace ℝ (Fin d)) (hφ : Measurable φ) :
    MeasurableSet {q : α × (ℝ × ℝ) | ⟪θ, φ q.1⟫_ℝ ∈ residualInterval q.2.1 q.2.2} := by
  have hinner : Measurable (fun q : α × (ℝ × ℝ) => ⟪θ, φ q.1⟫_ℝ) :=
    (measurable_inner_const θ).comp (hφ.comp measurable_fst)
  rw [show {q : α × (ℝ × ℝ) | ⟪θ, φ q.1⟫_ℝ ∈ residualInterval q.2.1 q.2.2} =
      {q : α × (ℝ × ℝ) | min q.2.1 q.2.2 ≤ ⟪θ, φ q.1⟫_ℝ} ∩
        {q : α × (ℝ × ℝ) | ⟪θ, φ q.1⟫_ℝ ≤ max q.2.1 q.2.2} from
    Set.ext fun q => by simp [mem_residualInterval_iff]]
  exact (measurableSet_le (measurable_snd.fst.min measurable_snd.snd) hinner).inter
    (measurableSet_le hinner (measurable_snd.fst.max measurable_snd.snd))

/-! ### Conditional Quantile Balance and Noise Assumptions -/

/-- Conditional quantile balance `min ((κ x).real (Iic 0)) ((κ x).real (Ici 0))` of a Markov
kernel `κ` at `x`. -/
noncomputable def condQuantileBalance {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) (x : α) : ℝ :=
  min ((κ x).real (Set.Iic 0)) ((κ x).real (Set.Ici 0))

/-- Definitional unfolding lemma for `condQuantileBalance`. -/
theorem condQuantileBalance_def {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) (x : α) :
    condQuantileBalance κ x = min ((κ x).real (Set.Iic 0)) ((κ x).real (Set.Ici 0)) := rfl

/-- Conditional quantile balance `d_ε(x)` of noise `ε` given covariates `X` under `P`. -/
noncomputable def noiseQuantileBalance {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (P : Measure Ω) [IsFiniteMeasure P] (x : α) : ℝ :=
  condQuantileBalance (ProbabilityTheory.condDistrib ε X P) x

/-- Definitional unfolding lemma for `noiseQuantileBalance`. -/
theorem noiseQuantileBalance_def {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (P : Measure Ω) [IsFiniteMeasure P] (x : α) :
    noiseQuantileBalance ε X P x =
      condQuantileBalance (ProbabilityTheory.condDistrib ε X P) x := rfl

/-- `condQuantileBalance κ x` is always nonnegative. -/
theorem condQuantileBalance_nonneg {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) (x : α) : 0 ≤ condQuantileBalance κ x :=
  le_min measureReal_nonneg measureReal_nonneg

/-- `noiseQuantileBalance ε X P x` is always nonnegative. -/
theorem noiseQuantileBalance_nonneg {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (P : Measure Ω) [IsFiniteMeasure P] (x : α) :
    0 ≤ noiseQuantileBalance ε X P x := condQuantileBalance_nonneg _ x

/-- For a Markov kernel `κ`, `condQuantileBalance κ x ≤ 1`. -/
theorem condQuantileBalance_le_one {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (x : α) : condQuantileBalance κ x ≤ 1 :=
  (min_le_left _ _).trans (probReal_le_one (κ x) (Set.Iic 0))

/-- `noiseQuantileBalance ε X P x ≤ 1` for every `x`. -/
theorem noiseQuantileBalance_le_one {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (P : Measure Ω) [IsFiniteMeasure P] (x : α) :
    noiseQuantileBalance ε X P x ≤ 1 := condQuantileBalance_le_one _ x

/-- Sum identity `(κ x).real (Iic 0) + (κ x).real (Ici 0) = 1 + (κ x).real {0}` for a Markov
kernel `κ`. -/
theorem condQuantileBalance_add_eq {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (x : α) :
    (κ x).real (Set.Iic 0) + (κ x).real (Set.Ici 0) = 1 + (κ x).real {0} := by
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := Set.ext fun t => by simp
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici (0 : ℝ) = {0} :=
    Set.ext fun t => by simp [le_antisymm_iff]
  have ht : MeasurableSet (Set.Ici (0 : ℝ)) := measurableSet_Ici
  have hadd := congrArg ENNReal.toReal (measure_union_add_inter (Set.Iic (0 : ℝ)) ht (μ := κ x))
  rw [hunion, hinter, measure_univ,
    ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hadd
  simpa only [measureReal_def] using hadd.symm

/-- For a Markov kernel `κ` with zero mass at `0`, `condQuantileBalance κ x ≤ 1 / 2`. -/
theorem condQuantileBalance_le_half {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (x : α) (h0 : (κ x) {0} = 0) :
    condQuantileBalance κ x ≤ 1 / 2 := by
  have hsum := condQuantileBalance_add_eq κ x
  have hreal0 : (κ x).real {0} = 0 := by simp [measureReal_def, h0]
  rw [hreal0, add_zero] at hsum; rw [condQuantileBalance_def]
  linarith [min_le_left ((κ x).real (Set.Iic 0)) ((κ x).real (Set.Ici 0)),
    min_le_right ((κ x).real (Set.Iic 0)) ((κ x).real (Set.Ici 0))]

/-- For a Markov kernel `κ` whose fiber at `x` has no point masses,
`condQuantileBalance κ x ≤ 1 / 2`. -/
theorem condQuantileBalance_le_half_of_nullSingleton {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (x : α) [NullSingletonClass (κ x)] :
    condQuantileBalance κ x ≤ 1 / 2 := condQuantileBalance_le_half κ x (measure_singleton 0)

/-- `condQuantileBalance κ` is a measurable function of `x`. -/
theorem measurable_condQuantileBalance {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) : Measurable (condQuantileBalance κ) :=
  (Kernel.measurable_coe κ measurableSet_Iic).ennreal_toReal.min
    (Kernel.measurable_coe κ measurableSet_Ici).ennreal_toReal

/-- `noiseQuantileBalance ε X P` is a measurable function of `x`. -/
theorem measurable_noiseQuantileBalance {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (noiseQuantileBalance ε X P) := measurable_condQuantileBalance _

/-- The composed map `ω ↦ noiseQuantileBalance ε X P (X ω)` is `P`-integrable. -/
theorem integrable_noiseQuantileBalance {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X) (P : Measure Ω)
    [IsFiniteMeasure P] : Integrable (fun ω => noiseQuantileBalance ε X P (X ω)) P :=
  Integrable.of_bound ((measurable_noiseQuantileBalance ε X P).comp hX).aestronglyMeasurable 1
    (ae_of_all P fun ω => by
      rw [Real.norm_of_nonneg (noiseQuantileBalance_nonneg ε X P (X ω))]
      exact noiseQuantileBalance_le_one ε X P (X ω))

/-- Pointwise a.e. lower bound on `noiseQuantileBalance ε X P (X ω)` implies the expectation lower
bound on a probability space. -/
theorem expectation_ge_of_ae_ge {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X) (P : Measure Ω)
    [IsProbabilityMeasure P] {b : ℝ} (hb : ∀ᵐ ω ∂P, b ≤ noiseQuantileBalance ε X P (X ω)) :
    b ≤ ∫ ω, noiseQuantileBalance ε X P (X ω) ∂P := by
  calc b = ∫ _, b ∂P := by simp
    _ ≤ _ := integral_mono_ae (integrable_const b) (integrable_noiseQuantileBalance ε X hX P) hb

/-- Uniform lower bound on `noiseQuantileBalance ε X P x` implies the expectation lower bound on a
probability space. -/
theorem expectation_ge_of_forall_ge {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X) (P : Measure Ω)
    [IsProbabilityMeasure P] {b : ℝ} (hb : ∀ x, b ≤ noiseQuantileBalance ε X P x) :
    b ≤ ∫ ω, noiseQuantileBalance ε X P (X ω) ∂P :=
  expectation_ge_of_ae_ge ε X hX P (ae_of_all P fun ω => hb (X ω))

private noncomputable def scaledNoiseKernel {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) (s : α → ℝ) (hs : Measurable s) :
    ProbabilityTheory.Kernel α ℝ :=
  ((ProbabilityTheory.Kernel.deterministic s hs) ×ₖ κ).map (fun p : ℝ × ℝ => p.1 * p.2)

private instance isMarkovKernel_scaledNoiseKernel {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (s : α → ℝ) (hs : Measurable s) :
    IsMarkovKernel (scaledNoiseKernel κ s hs) := Kernel.IsMarkovKernel.map _ measurable_mul

private lemma scaledNoiseKernel_apply {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (s : α → ℝ) (hs : Measurable s)
    (x : α) : scaledNoiseKernel κ s hs x = (κ x).map (fun e => s x * e) := by
  rw [scaledNoiseKernel, Kernel.map_apply _ measurable_mul, Kernel.prod_apply,
    Kernel.deterministic_apply]
  ext t ht
  rw [Measure.map_apply measurable_mul ht, Measure.map_apply (measurable_const_mul (s x)) ht,
    Measure.prod_apply (measurable_mul ht), lintegral_dirac' _
      (measurable_measure_prodMk_left (measurable_mul ht))]; rfl

private lemma condQuantileBalance_scaledNoiseKernel_ge {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (s : α → ℝ) (hs : Measurable s)
    (x : α) : condQuantileBalance κ x ≤ condQuantileBalance (scaledNoiseKernel κ s hs) x := by
  rw [condQuantileBalance_def, condQuantileBalance_def, scaledNoiseKernel_apply κ s hs x]
  have h_le : ∀ {A : Set ℝ}, MeasurableSet A →
      ((∀ e, e ≤ 0 → s x * e ∈ A) ∨ (∀ e, 0 ≤ e → s x * e ∈ A)) →
      min ((κ x).real (Set.Iic 0)) ((κ x).real (Set.Ici 0)) ≤
        ((κ x).map (fun e => s x * e)).real A := by
    intro A hA hcase
    rw [measureReal_def, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_const_mul (s x)) hA,
      ← ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rcases hcase with hneg | hpos
    · exact (min_le_left _ _).trans (measure_mono fun e he => hneg e he)
    · exact (min_le_right _ _).trans (measure_mono fun e he => hpos e he)
  refine le_min (h_le measurableSet_Iic ?_) (h_le measurableSet_Ici ?_)
  · rcases le_total 0 (s x) with hsx | hsx
    · exact Or.inl fun _ he => mul_nonpos_of_nonneg_of_nonpos hsx he
    · exact Or.inr fun _ he => mul_nonpos_of_nonpos_of_nonneg hsx he
  · rcases le_total 0 (s x) with hsx | hsx
    · exact Or.inr fun _ he => mul_nonneg hsx he
    · exact Or.inl fun _ he => mul_nonneg_of_nonpos_of_nonpos hsx he

private lemma condDistrib_mul_ae_eq {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X) (hε : Measurable ε)
    (s : α → ℝ) (hs : Measurable s) (P : Measure Ω) [IsFiniteMeasure P] :
    ProbabilityTheory.condDistrib (fun ω => s (X ω) * ε ω) X P =ᵐ[P.map X]
      scaledNoiseKernel (ProbabilityTheory.condDistrib ε X P) s hs := by
  have hmul_meas : Measurable (fun ω => s (X ω) * ε ω) := (hs.comp hX).mul hε
  refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hmul_meas.aemeasurable ?_
  let f : α × ℝ → α × ℝ := fun p => (p.1, s p.1 * p.2)
  have hf : Measurable f := measurable_fst.prodMk ((hs.comp measurable_fst).mul measurable_snd)
  have hmap1 : P.map (fun ω => (X ω, s (X ω) * ε ω)) =
      (P.map X ⊗ₘ ProbabilityTheory.condDistrib ε X P).map f := by
    rw [compProd_map_condDistrib hX.aemeasurable hε.aemeasurable,
      Measure.map_map hf (hX.prodMk hε)]; rfl
  rw [hmap1]; ext A hA
  rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA), Measure.compProd_apply hA]
  refine lintegral_congr_ae (ae_of_all _ fun a => ?_); dsimp only
  rw [scaledNoiseKernel_apply _ s hs a,
    Measure.map_apply (measurable_const_mul (s a)) (measurable_prodMk_left hA)]; rfl

/-- Multiplicative noise stability (`P.map X`-almost everywhere): multiplying the noise by any
measurable deterministic function `s (X ω)` does not decrease the conditional quantile balance. -/
theorem noiseQuantileBalance_mul_ge {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X) (hε : Measurable ε)
    (s : α → ℝ) (hs : Measurable s) (P : Measure Ω) [IsFiniteMeasure P] :
    ∀ᵐ x ∂(P.map X), noiseQuantileBalance ε X P x ≤
      noiseQuantileBalance (fun ω => s (X ω) * ε ω) X P x := by
  filter_upwards [condDistrib_mul_ae_eq ε X hX hε s hs P] with x hx
  rw [noiseQuantileBalance_def, noiseQuantileBalance_def,
    condQuantileBalance_def, condQuantileBalance_def, hx]
  exact condQuantileBalance_scaledNoiseKernel_ge _ s hs x

/-- Multiplicative noise stability (`P`-almost everywhere along `X ω`). -/
theorem noiseQuantileBalance_mul_ge_ae {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X) (hε : Measurable ε)
    (s : α → ℝ) (hs : Measurable s) (P : Measure Ω) [IsFiniteMeasure P] :
    ∀ᵐ ω ∂P, noiseQuantileBalance ε X P (X ω) ≤
      noiseQuantileBalance (fun ω' => s (X ω') * ε ω') X P (X ω) :=
  ae_of_ae_map hX.aemeasurable (noiseQuantileBalance_mul_ge ε X hX hε s hs P)

/-- Multiplicative noise stability in expectation: multiplying the noise by `s (X ω)` does not
decrease `∫ ω, noiseQuantileBalance ... (X ω) ∂P`. -/
theorem integral_noiseQuantileBalance_mul_ge {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X)
    (hε : Measurable ε) (s : α → ℝ) (hs : Measurable s) (P : Measure Ω) [IsFiniteMeasure P] :
    ∫ ω, noiseQuantileBalance ε X P (X ω) ∂P ≤
      ∫ ω, noiseQuantileBalance (fun ω' => s (X ω') * ε ω') X P (X ω) ∂P :=
  integral_mono_ae (integrable_noiseQuantileBalance ε X hX P)
    (integrable_noiseQuantileBalance (fun ω => s (X ω) * ε ω) X hX P)
    (noiseQuantileBalance_mul_ge_ae ε X hX hε s hs P)

/-- Pointwise multiplicative noise stability at any atom `x` with `(P.map X) {x} ≠ 0`. -/
theorem noiseQuantileBalance_mul_ge_of_ne_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (ε : Ω → ℝ) (X : Ω → α) (hX : Measurable X) (hε : Measurable ε)
    (s : α → ℝ) (hs : Measurable s) (P : Measure Ω) [IsFiniteMeasure P]
    {x : α} (hx : (P.map X) {x} ≠ 0) :
    noiseQuantileBalance ε X P x ≤ noiseQuantileBalance (fun ω => s (X ω) * ε ω) X P x := by
  have hae := noiseQuantileBalance_mul_ge ε X hX hε s hs P; rw [ae_iff] at hae; by_contra hlt
  have hsub : ({x} : Set α) ⊆ {y | ¬ noiseQuantileBalance ε X P y ≤
      noiseQuantileBalance (fun ω => s (X ω) * ε ω) X P y} := fun y hy => by
    rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hlt
  exact hx (measure_mono_null hsub hae)

/-! ### Single-Point Conformal Window Coverage -/

private noncomputable def shiftedNoiseKernel {α : Type*} [MeasurableSpace α] {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (κ : ProbabilityTheory.Kernel α ℝ)
    (φ : α → EuclideanSpace ℝ (Fin d)) (hφ : Measurable φ) : ProbabilityTheory.Kernel α ℝ :=
  ((ProbabilityTheory.Kernel.deterministic (fun x => ⟪θ, φ x⟫_ℝ)
    ((measurable_inner_const θ).comp hφ)) ×ₖ κ).map (fun p : ℝ × ℝ => p.1 + p.2)

private instance isMarkovKernel_shiftedNoiseKernel {α : Type*} [MeasurableSpace α] {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ]
    (φ : α → EuclideanSpace ℝ (Fin d)) (hφ : Measurable φ) :
    IsMarkovKernel (shiftedNoiseKernel θ κ φ hφ) := by
  rw [shiftedNoiseKernel]; exact Kernel.IsMarkovKernel.map _ measurable_add

private lemma shiftedNoiseKernel_apply {α : Type*} [MeasurableSpace α] {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ]
    (φ : α → EuclideanSpace ℝ (Fin d)) (hφ : Measurable φ) (x : α) :
    shiftedNoiseKernel θ κ φ hφ x = (κ x).map (fun e => ⟪θ, φ x⟫_ℝ + e) := by
  rw [shiftedNoiseKernel, Kernel.map_apply _ measurable_add, Kernel.prod_apply,
    Kernel.deterministic_apply]
  ext t ht
  rw [Measure.map_apply measurable_add ht, Measure.map_apply (measurable_const_add _) ht,
    Measure.prod_apply (measurable_add ht), lintegral_dirac' _
      (measurable_measure_prodMk_left (measurable_add ht))]; rfl

private lemma condDistrib_linearResponse_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {ε Y : Ω → ℝ} (hε : Measurable ε)
    (hY_eq : ∀ ω, Y ω = linearResponse θStar (X ω) (ε ω)) (P : Measure Ω) [IsFiniteMeasure P] :
    ProbabilityTheory.condDistrib Y X P =ᵐ[P.map X]
      shiftedNoiseKernel θStar (ProbabilityTheory.condDistrib ε X P) id measurable_id := by
  have hY : Measurable Y := (funext hY_eq : Y = fun ω => ⟪θStar, X ω⟫_ℝ + ε ω) ▸
    ((measurable_inner_const θStar).comp hX).add hε
  refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable ?_
  let f : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p => (p.1, ⟪θStar, p.1⟫_ℝ + p.2)
  have hf : Measurable f :=
    measurable_fst.prodMk (((measurable_inner_const θStar).comp measurable_fst).add measurable_snd)
  have hmap1 : P.map (fun ω => (X ω, Y ω)) =
      (P.map X ⊗ₘ ProbabilityTheory.condDistrib ε X P).map f := by
    rw [compProd_map_condDistrib hX.aemeasurable hε.aemeasurable,
      Measure.map_map hf (hX.prodMk hε)]
    congr 1; ext ω <;> simp [f, hY_eq]
  rw [hmap1]; ext A hA
  rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA), Measure.compProd_apply hA]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
  rw [shiftedNoiseKernel_apply θStar _ id measurable_id x,
    Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hA)]; rfl

private lemma condQuantileBalance_le_prod_map_real {μ_ε μ_yhat : Measure ℝ}
    [IsProbabilityMeasure μ_ε] [IsProbabilityMeasure μ_yhat] (z : ℝ) :
    min (μ_ε.real (Set.Iic 0)) (μ_ε.real (Set.Ici 0)) ≤
      ((μ_ε.map (fun e => z + e)).prod μ_yhat).real
        {p : ℝ × ℝ | z ∈ residualInterval p.1 p.2} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | z ∈ residualInterval p.1 p.2}
  have hS : MeasurableSet S := measurableSet_residualInterval_prod z
  let c : ℝ≥0∞ := min (μ_ε (Set.Iic 0)) (μ_ε (Set.Ici 0))
  have h_enn : c ≤ ((μ_ε.map (fun e => z + e)).prod μ_yhat) S := by
    calc c = c * μ_yhat Set.univ := by simp
      _ = ∫⁻ _, c ∂μ_yhat := (lintegral_const c).symm
      _ ≤ ∫⁻ yhat, (μ_ε.map (fun e => z + e)) ((fun y => (y, yhat)) ⁻¹' S) ∂μ_yhat := by
        refine lintegral_mono fun yhat => ?_
        rw [Measure.map_apply (measurable_const_add z) (measurable_prodMk_right hS)]
        rcases le_total z yhat with hzy | hyz
        · exact (min_le_left _ _).trans
            (measure_mono fun _ he => mem_residualInterval_of_le_of_nonpos hzy he)
        · exact (min_le_right _ _).trans
            (measure_mono fun _ he => mem_residualInterval_of_ge_of_nonneg hyz he)
      _ = ((μ_ε.map (fun e => z + e)).prod μ_yhat) S := (Measure.prod_apply_symm hS).symm
  have h_real := ENNReal.toReal_mono (measure_ne_top _ _) h_enn
  rw [ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _)] at h_real
  simpa only [c, measureReal_def] using h_real

private lemma condDistrib_prod_eq_of_condIndepFun {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) {P : Measure Ω} [IsFiniteMeasure P] (hCI : Y ⟂ᵢ[X, hX; P] Z) :
    ProbabilityTheory.condDistrib (fun ω => (Y ω, Z ω)) X P =ᵐ[P.map X]
      ProbabilityTheory.condDistrib Y X P ×ₖ ProbabilityTheory.condDistrib Z X P := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable (hY.prodMk hZ).aemeasurable ?_
  rw [Measure.compProd_eq_comp_prod]
  exact (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY hZ hX).1 hCI

/-- Conditional slice lower bound: for `P.map X`-almost every feature vector `x`, the conditional
probability that `⟪θStar, x⟫_ℝ` lies in `residualInterval Y Yhat` given `X = x` is at least
`noiseQuantileBalance ε X P x`. -/
theorem ae_condDistrib_mem_residualInterval {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) {ε Y Yhat : Ω → ℝ} (hε : Measurable ε) (hYhat : Measurable Yhat)
    (hY_eq : ∀ ω, Y ω = linearResponse θStar (X ω) (ε ω)) {P : Measure Ω}
    [IsProbabilityMeasure P] (hPred : Y ⟂ᵢ[X, hX; P] Yhat) :
    ∀ᵐ x ∂(P.map X), noiseQuantileBalance ε X P x ≤
      (ProbabilityTheory.condDistrib (fun ω => (Y ω, Yhat ω)) X P x).real
        {p : ℝ × ℝ | ⟪θStar, x⟫_ℝ ∈ residualInterval p.1 p.2} := by
  have hY : Measurable Y := (funext hY_eq : Y = fun ω => ⟪θStar, X ω⟫_ℝ + ε ω) ▸
    ((measurable_inner_const θStar).comp hX).add hε
  filter_upwards [condDistrib_prod_eq_of_condIndepFun hX hY hYhat hPred,
    condDistrib_linearResponse_ae_eq θStar hX hε hY_eq P] with x hpair hxY
  rw [hpair, Kernel.prod_apply, hxY, shiftedNoiseKernel_apply θStar _ id measurable_id x]
  exact condQuantileBalance_le_prod_map_real ⟪θStar, x⟫_ℝ

private lemma integral_le_probReal_of_ae_condDistrib
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Z : Ω → β} (hX : Measurable X) (hZ : Measurable Z)
    {P : Measure Ω} [IsProbabilityMeasure P] {F : α → ℝ} (hF_meas : Measurable F)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_le : ∀ x, F x ≤ 1) {E : Set (α × β)} (hE : MeasurableSet E)
    (h_slice : ∀ᵐ x ∂(P.map X),
      F x ≤ (ProbabilityTheory.condDistrib Z X P x).real (Prod.mk x ⁻¹' E)) :
    ∫ ω, F (X ω) ∂P ≤ P.real {ω | (X ω, Z ω) ∈ E} := by
  have hF_int : Integrable F (P.map X) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hF_nonneg x)]; exact hF_le x)
  have hmeas_prob : ∫⁻ x, ENNReal.ofReal (F x) ∂(P.map X) ≤ P {ω | (X ω, Z ω) ∈ E} := by
    change ∫⁻ x, ENNReal.ofReal (F x) ∂(P.map X) ≤ P ((fun ω => (X ω, Z ω)) ⁻¹' E)
    rw [← Measure.map_apply (hX.prodMk hZ) hE,
      ← compProd_map_condDistrib hX.aemeasurable hZ.aemeasurable, Measure.compProd_apply hE]
    exact lintegral_mono_ae (h_slice.mono fun _ hx => ENNReal.ofReal_le_of_le_toReal hx)
  have h_ofReal : ENNReal.ofReal (∫ ω, F (X ω) ∂P) = ∫⁻ x, ENNReal.ofReal (F x) ∂(P.map X) := by
    rw [← integral_map hX.aemeasurable hF_meas.aestronglyMeasurable]
    exact ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nonneg)
  rw [← h_ofReal] at hmeas_prob
  have h_real := ENNReal.toReal_mono (measure_ne_top P _) hmeas_prob
  have hnn : 0 ≤ ∫ ω, F (X ω) ∂P := integral_nonneg fun ω => hF_nonneg (X ω)
  rwa [ENNReal.toReal_ofReal hnn, ← measureReal_def] at h_real

/-- Expectation of `noiseQuantileBalance ε X P (X ω)` lower-bounds the probability that
`⟪θStar, X ω⟫_ℝ ∈ residualInterval (Y ω) (Yhat ω)`. -/
theorem integral_noiseQuantileBalance_le_probReal {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {ε Y Yhat : Ω → ℝ}
    (hε : Measurable ε) (hYhat : Measurable Yhat)
    (hY_eq : ∀ ω, Y ω = linearResponse θStar (X ω) (ε ω)) {P : Measure Ω}
    [IsProbabilityMeasure P] (hPred : Y ⟂ᵢ[X, hX; P] Yhat) :
    ∫ ω, noiseQuantileBalance ε X P (X ω) ∂P ≤
      P.real {ω | ⟪θStar, X ω⟫_ℝ ∈ residualInterval (Y ω) (Yhat ω)} := by
  have hY : Measurable Y := (funext hY_eq : Y = fun ω => ⟪θStar, X ω⟫_ℝ + ε ω) ▸
    ((measurable_inner_const θStar).comp hX).add hε
  exact integral_le_probReal_of_ae_condDistrib hX (hY.prodMk hYhat)
    (measurable_noiseQuantileBalance ε X P) (noiseQuantileBalance_nonneg ε X P)
    (noiseQuantileBalance_le_one ε X P)
    (measurableSet_inner_mem_residualInterval θStar id measurable_id)
    (ae_condDistrib_mem_residualInterval θStar hX hε hYhat hY_eq hPred)

/-- Single-point coverage guarantee under the expected conditional quantile balance assumption. -/
theorem conformal_window_of_expectation {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) {ε Y Yhat : Ω → ℝ} (hε : Measurable ε) (hYhat : Measurable Yhat)
    (hY_eq : ∀ ω, Y ω = linearResponse θStar (X ω) (ε ω)) {P : Measure Ω}
    [IsProbabilityMeasure P] (hPred : Y ⟂ᵢ[X, hX; P] Yhat)
    {b : ℝ} (hb : b ≤ ∫ ω, noiseQuantileBalance ε X P (X ω) ∂P) :
    b ≤ P.real {ω | ⟪θStar, X ω⟫_ℝ ∈ residualInterval (Y ω) (Yhat ω)} :=
  hb.trans (integral_noiseQuantileBalance_le_probReal θStar hX hε hYhat hY_eq hPred)

/-- Single-point coverage guarantee under the almost-everywhere uniform conditional quantile
balance assumption. -/
theorem conformal_window_of_forall {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) {ε Y Yhat : Ω → ℝ} (hε : Measurable ε) (hYhat : Measurable Yhat)
    (hY_eq : ∀ ω, Y ω = linearResponse θStar (X ω) (ε ω)) {P : Measure Ω}
    [IsProbabilityMeasure P] (hPred : Y ⟂ᵢ[X, hX; P] Yhat)
    {b : ℝ} (hb : ∀ᵐ x ∂(P.map X), b ≤ noiseQuantileBalance ε X P x) :
    b ≤ P.real {ω | ⟪θStar, X ω⟫_ℝ ∈ residualInterval (Y ω) (Yhat ω)} :=
  conformal_window_of_expectation θStar hX hε hYhat hY_eq hPred
    (expectation_ge_of_ae_ge ε X hX P (ae_of_ae_map hX.aemeasurable hb))

/-- Unified single-point coverage guarantee under either the expected or almost-everywhere uniform
conditional quantile balance assumption. -/
theorem conformal_window {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) {ε Y Yhat : Ω → ℝ} (hε : Measurable ε) (hYhat : Measurable Yhat)
    (hY_eq : ∀ ω, Y ω = linearResponse θStar (X ω) (ε ω)) {P : Measure Ω}
    [IsProbabilityMeasure P] (hPred : Y ⟂ᵢ[X, hX; P] Yhat)
    {b : ℝ} (hb : (b ≤ ∫ ω, noiseQuantileBalance ε X P (X ω) ∂P) ∨
      (∀ᵐ x ∂(P.map X), b ≤ noiseQuantileBalance ε X P x)) :
    b ≤ P.real {ω | ⟪θStar, X ω⟫_ℝ ∈ residualInterval (Y ω) (Yhat ω)} := by
  rcases hb with hb_exp | hb_ae
  · exact conformal_window_of_expectation θStar hX hε hYhat hY_eq hPred hb_exp
  · exact conformal_window_of_forall θStar hX hε hYhat hY_eq hPred hb_ae

/-! ### Coverage Count, Confidence Regions, and Finite-Sample Coverage Guarantees -/

/-- Number of test indices `i : Fin m` whose residual interval `residualInterval (Y i) (Yhat i)`
contains `⟪θ, X i⟫_ℝ`. -/
noncomputable def coverageCount {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℕ :=
  #{i : Fin m | ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)}

/-- Definitional unfolding lemma for `coverageCount`. -/
@[simp] theorem coverageCount_def {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    coverageCount X Y Yhat θ = #{i : Fin m | ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)} := rfl

/-- `coverageCount X Y Yhat θ` never exceeds `m`. -/
theorem coverageCount_le {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : coverageCount X Y Yhat θ ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- Level-`k` residual-interval confidence region `{θ | k ≤ coverageCount X Y Yhat θ}`. -/
def confidenceRegion {m d : ℕ} (k : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {θ | k ≤ coverageCount X Y Yhat θ}

/-- Definitional unfolding lemma for `confidenceRegion`. -/
theorem confidenceRegion_def {m d : ℕ} (k : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) : confidenceRegion k X Y Yhat = {θ | k ≤ coverageCount X Y Yhat θ} := rfl

/-- Membership characterization for `confidenceRegion`. -/
@[simp] theorem mem_confidenceRegion_iff {m d : ℕ} (k : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ confidenceRegion k X Y Yhat ↔ k ≤ coverageCount X Y Yhat θ := Iff.rfl

/-- Residual-interval inference confidence region at significance level `α` and quantile balance
level `b`, using the zero-inclusive threshold `kThreshold m α b`. -/
noncomputable def riiConfidenceRegion {m d : ℕ} (α b : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  confidenceRegion (kThreshold m α b) X Y Yhat

/-- Definitional unfolding lemma for `riiConfidenceRegion`. -/
theorem riiConfidenceRegion_def {m d : ℕ} (α b : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) :
    riiConfidenceRegion α b X Y Yhat = confidenceRegion (kThreshold m α b) X Y Yhat := rfl

/-- Membership characterization for `riiConfidenceRegion`. -/
@[simp] theorem mem_riiConfidenceRegion_iff {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ riiConfidenceRegion α b X Y Yhat ↔ kThreshold m α b ≤ coverageCount X Y Yhat θ := Iff.rfl

/-- Residual-interval inference confidence region using the positive-index threshold
`kThresholdPositive m α b`. -/
noncomputable def riiConfidenceRegionPos {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := confidenceRegion (kThresholdPositive m α b) X Y Yhat

/-- Definitional unfolding lemma for `riiConfidenceRegionPos`. -/
theorem riiConfidenceRegionPos_def {m d : ℕ} (α b : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) :
    riiConfidenceRegionPos α b X Y Yhat =
      confidenceRegion (kThresholdPositive m α b) X Y Yhat := rfl

/-- Membership characterization for `riiConfidenceRegionPos`. -/
@[simp] theorem mem_riiConfidenceRegionPos_iff {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ riiConfidenceRegionPos α b X Y Yhat ↔
      kThresholdPositive m α b ≤ coverageCount X Y Yhat θ := Iff.rfl

/-- When `1 ≤ m`, `b ∈ [0, 1]`, and `(1 - b) ^ m ≤ α`, `riiConfidenceRegionPos` coincides with
`riiConfidenceRegion`. -/
theorem riiConfidenceRegionPos_eq_of_le {m d : ℕ} (hm : 1 ≤ m) {α b : ℝ}
    (hα : (1 - b) ^ m ≤ α)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    riiConfidenceRegionPos α b X Y Yhat = riiConfidenceRegion α b X Y Yhat := by
  rw [riiConfidenceRegionPos_def, riiConfidenceRegion_def,
    kThresholdPositive_eq_kThreshold_of_le hm hα]

/-- Conditional independence of noise across test samples given covariates: the noise variables `ε`
are mutually conditionally independent given the full covariate vector `X`, and each `ε i` is
conditionally independent of the full vector `X` given its own covariate `X i`. -/
def CondIndepNoise {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {m d : ℕ}
    (ε : Fin m → Ω → ℝ) (X : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (P : Measure Ω) [IsProbabilityMeasure P] : Prop :=
  ProbabilityTheory.iCondIndepFun
    (MeasurableSpace.comap (fun ω i => X i ω) inferInstance) (Measurable.comap_le hX_vec) ε P ∧
  ∀ i, ProbabilityTheory.CondIndepFun
    (MeasurableSpace.comap (X i) inferInstance) (Measurable.comap_le (hX i))
    (ε i) (fun ω j => X j ω) P

/-- Definitional unfolding lemma for `CondIndepNoise`. -/
theorem condIndepNoise_def {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {m d : ℕ}
    (ε : Fin m → Ω → ℝ) (X : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    CondIndepNoise ε X hX_vec hX P =
      (ProbabilityTheory.iCondIndepFun
        (MeasurableSpace.comap (fun ω i => X i ω) inferInstance) (Measurable.comap_le hX_vec) ε P ∧
      ∀ i, ProbabilityTheory.CondIndepFun
        (MeasurableSpace.comap (X i) inferInstance) (Measurable.comap_le (hX i))
        (ε i) (fun ω j => X j ω) P) := rfl

/-- Logical equivalence unfolding `CondIndepNoise`. -/
theorem condIndepNoise_iff {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {m d : ℕ}
    (ε : Fin m → Ω → ℝ) (X : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    CondIndepNoise ε X hX_vec hX P ↔
      ProbabilityTheory.iCondIndepFun
        (MeasurableSpace.comap (fun ω i => X i ω) inferInstance) (Measurable.comap_le hX_vec) ε P ∧
      ∀ i, ProbabilityTheory.CondIndepFun
        (MeasurableSpace.comap (X i) inferInstance) (Measurable.comap_le (hX i))
        (ε i) (fun ω j => X j ω) P := Iff.rfl

private lemma condIndep_of_indep_join {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m₁ m₂ m₃ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (hIndep : Indep (m₁ ⊔ m₂) m₃ P) : CondIndep m₁ m₂ m₃ hm₁ P := by
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hm₂ hm₁ hm₃ fun H hH => ?_
  have hH' : StronglyMeasurable[⊥ ⊔ m₃] (H.indicator (fun _ => (1 : ℝ))) := by
    rw [bot_sup_eq]; exact stronglyMeasurable_const.indicator hH
  have hint : Integrable (H.indicator (fun _ => (1 : ℝ))) P :=
    Integrable.indicator (integrable_const 1) (hm₃ H hH)
  have h1 : P[H.indicator (fun _ => (1 : ℝ)) | m₂ ⊔ m₁] =ᵐ[P]
      P[H.indicator (fun _ => (1 : ℝ)) | ⊥] := by
    rw [sup_comm]
    exact hIndep.condExp_eq_of_le_of_stronglyMeasurable_sup bot_le (sup_le hm₁ hm₂) hm₃ hH' hint
  have h2 : P[H.indicator (fun _ => (1 : ℝ)) | m₁] =ᵐ[P]
      P[H.indicator (fun _ => (1 : ℝ)) | ⊥] :=
    (indep_of_indep_of_le_left hIndep le_sup_left).condExp_eq_of_le_of_stronglyMeasurable_sup
      bot_le hm₁ hm₃ hH' hint
  exact h1.trans h2.symm

/-- Mutually independent sample pairs `(X i, ε i)` satisfy `CondIndepNoise`. -/
theorem condIndepNoise_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} {ε : Fin m → Ω → ℝ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hIndep : ProbabilityTheory.iIndepFun (fun i ω => (X i ω, ε i ω)) P) :
    CondIndepNoise ε X hX_vec hX P := by
  have hmX_eq : MeasurableSpace.comap (fun ω i => X i ω) inferInstance =
      ⨆ i, MeasurableSpace.comap (X i) inferInstance := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
  have h_pair_meas : ∀ i, Measurable (fun ω => (X i ω, ε i ω)) := fun i => (hX i).prodMk (hε i)
  have h_join : ∀ i : Fin m, CondIndep (MeasurableSpace.comap (X i) inferInstance)
      (MeasurableSpace.comap (ε i) inferInstance)
      (MeasurableSpace.comap (X i) inferInstance ⊔ ⨆ j : {j : Fin m // j ≠ i},
        MeasurableSpace.comap (fun ω => (X j.1 ω, ε j.1 ω)) inferInstance)
      (hX i).comap_le P := fun i => by
    have hind_comp : (fun ω => (X i ω, ε i ω)) ⟂ᵢ[P]
        (fun ω (j : {j : Fin m // j ≠ i}) => (X j.1 ω, ε j.1 ω)) :=
      (hIndep.indepFun_set {i} {j : Fin m | j ≠ i}
        (by rw [Set.disjoint_singleton_left]; simp) h_pair_meas).comp
        (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ({i} : Set (Fin m))))
        (Measurable.of_eval fun (j : {j : Fin m // j ≠ i}) =>
          measurable_pi_apply (⟨j.1, j.2⟩ : ({j : Fin m | j ≠ i} : Set (Fin m))))
    have hcomap_other :
        MeasurableSpace.comap (fun ω (j : {j : Fin m // j ≠ i}) => (X j.1 ω, ε j.1 ω))
            inferInstance = ⨆ j : {j : Fin m // j ≠ i},
          MeasurableSpace.comap (fun ω => (X j.1 ω, ε j.1 ω)) inferInstance := by
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
    have hind_spaces : Indep (MeasurableSpace.comap (X i) inferInstance ⊔
        MeasurableSpace.comap (ε i) inferInstance) (⨆ j : {j : Fin m // j ≠ i},
          MeasurableSpace.comap (fun ω => (X j.1 ω, ε j.1 ω)) inferInstance) P := by
      rw [← MeasurableSpace.comap_prodMk (X i) (ε i), ← hcomap_other]; exact hind_comp
    have hm_other_le : (⨆ j : {j : Fin m // j ≠ i},
        MeasurableSpace.comap (fun ω => (X j.1 ω, ε j.1 ω)) inferInstance) ≤ _ :=
      iSup_le fun j => (h_pair_meas j.1).comap_le
    have hci := condIndep_of_indep_join (hX i).comap_le (hε i).comap_le hm_other_le hind_spaces
    refine (TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (sup_le (hX i).comap_le hm_other_le) (hX i).comap_le (hε i).comap_le fun F hF => ?_).symm
    rw [sup_right_comm, sup_idem, sup_comm]
    exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hm_other_le (hX i).comap_le (hε i).comap_le hci.symm hF
  have hmX_le_join : ∀ i : Fin m, MeasurableSpace.comap (fun ω j => X j ω) inferInstance ≤
      MeasurableSpace.comap (X i) inferInstance ⊔ ⨆ j : {j : Fin m // j ≠ i},
        MeasurableSpace.comap (fun ω => (X j.1 ω, ε j.1 ω)) inferInstance := fun i => by
    rw [hmX_eq]; refine iSup_le fun j => ?_
    rcases eq_or_ne j i with rfl | hji
    · exact le_sup_left
    · refine le_trans ?_ (le_sup_of_le_right (le_iSup (fun k : {k : Fin m // k ≠ i} =>
        MeasurableSpace.comap (fun ω => (X k.1 ω, ε k.1 ω)) inferInstance) ⟨j, hji⟩))
      rw [show X j = Prod.fst ∘ (fun ω => (X j ω, ε j ω)) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  refine ⟨?_, fun i => condIndep_of_condIndep_of_le_right (h_join i) (hmX_le_join i)⟩
  refine TauCeti.Probability.iCondIndep_of_condIndep_compl hX_vec.comap_le fun i => ?_
  have hm_other_le : (⨆ j : {j : Fin m // j ≠ i},
      MeasurableSpace.comap (fun ω => (X j.1 ω, ε j.1 ω)) inferInstance) ≤ _ :=
    iSup_le fun j => (h_pair_meas j.1).comap_le
  have hm_other_ε_le : (⨆ j : {j : Fin m // j ≠ i}, MeasurableSpace.comap (ε j.1) inferInstance) ≤
      ⨆ j : {j : Fin m // j ≠ i},
        MeasurableSpace.comap (fun ω => (X j.1 ω, ε j.1 ω)) inferInstance :=
    iSup_le fun j => le_trans (by
      rw [show ε j.1 = Prod.snd ∘ (fun ω => (X j.1 ω, ε j.1 ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le)
      (le_iSup (fun k : {k : Fin m // k ≠ i} =>
        MeasurableSpace.comap (fun ω => (X k.1 ω, ε k.1 ω)) inferInstance) j)
  have hm₁_le_mX : MeasurableSpace.comap (X i) inferInstance ≤
      MeasurableSpace.comap (fun ω j => X j ω) inferInstance :=
    hmX_eq ▸ le_iSup (fun j => MeasurableSpace.comap (X j) inferInstance) i
  exact condIndep_of_condIndep_of_le_right (TauCeti.Probability.condIndep_of_condIndep_of_le_of_le
    (hε i).comap_le (hX i).comap_le (sup_le (hX i).comap_le hm_other_le)
    (h_join i) hm₁_le_mX (hmX_le_join i)) (hm_other_ε_le.trans le_sup_right)

private noncomputable def piKernelAux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    (m : ℕ) → (Fin m → ProbabilityTheory.Kernel α β) → ProbabilityTheory.Kernel α (Fin m → β)
  | 0, _ => ProbabilityTheory.Kernel.deterministic (fun _ => isEmptyElim) measurable_const
  | m + 1, κ => ((κ (Fin.last m)) ×ₖ piKernelAux m (fun i => κ i.castSucc)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ => β) (Fin.last m)).symm

private instance isMarkovKernel_piKernelAux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : ℕ) (κ : Fin m → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernelAux m κ) := by
  induction m with
  | zero => rw [piKernelAux]; infer_instance
  | succ m ih =>
    rw [piKernelAux]; have hih : IsMarkovKernel (piKernelAux m (fun i => κ i.castSucc)) := ih _
    exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

private lemma piKernelAux_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} (κ : Fin m → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)] (a : α) :
    piKernelAux m κ a = Measure.pi (fun i => κ i a) := by
  induction m with
  | zero => rw [piKernelAux, Kernel.deterministic_apply, Measure.pi_of_empty]
  | succ m ih =>
    rw [piKernelAux, Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.prod_apply,
      ih (fun i => κ i.castSucc)]
    have hmp := (measurePreserving_piFinSuccAbove (fun i => κ i a) (Fin.last m)).symm.map_eq
    have hν : (fun j : Fin m => κ ((Fin.last m).succAbove j) a) =
        fun j : Fin m => κ j.castSucc a := funext fun j => by rw [Fin.succAbove_last]
    rw [hν] at hmp; exact hmp

private noncomputable def piKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} (κ : Fin m → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    ProbabilityTheory.Kernel α (Fin m → β) where
  toFun a := Measure.pi (fun i => κ i a)
  measurable' := by
    rw [show (fun a => Measure.pi (fun i => κ i a)) = piKernelAux m κ from
      funext fun a => (piKernelAux_apply κ a).symm]
    exact (piKernelAux m κ).measurable

private lemma piKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} (κ : Fin m → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)] (a : α) :
    piKernel κ a = Measure.pi (fun i => κ i a) := rfl

private instance isMarkovKernel_piKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} (κ : Fin m → ProbabilityTheory.Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernel κ) := ⟨fun a => by rw [piKernel_apply]; infer_instance⟩

private lemma measure_prod_pi_ext {α β : Type*} {ι : Type*} [Finite ι]
    [MeasurableSpace α] [MeasurableSpace β] {μ₁ μ₂ : Measure (α × (ι → β))} [IsFiniteMeasure μ₁]
    (h_univ : μ₁ Set.univ = μ₂ Set.univ)
    (h_rect : ∀ (U : Set α) (V : ι → Set β), MeasurableSet U → (∀ i, MeasurableSet (V i)) →
      μ₁ (U ×ˢ Set.pi Set.univ V) = μ₂ (U ×ˢ Set.pi Set.univ V)) : μ₁ = μ₂ := by
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨h_univ ▸ measure_lt_top μ₁ Set.univ⟩
  have hcs : IsCountablySpanning
      (Set.pi Set.univ '' Set.pi Set.univ fun _ : ι => {s : Set β | MeasurableSet s}) :=
    ⟨fun _ => Set.univ, fun _ => ⟨fun _ => Set.univ, fun _ _ => MeasurableSet.univ,
      Set.pi_univ _⟩, Set.iUnion_const Set.univ⟩
  ext s hs
  refine MeasurableSpace.induction_on_inter
    (generateFrom_eq_prod (by simp) generateFrom_pi isCountablySpanning_measurableSet hcs).symm
    (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi) (by simp) ?_ ?_ ?_ s hs
  · rintro - ⟨U, hU, -, ⟨V, hV, rfl⟩, rfl⟩; exact h_rect U V hU fun i => hV i trivial
  · intro t ht h; simp_rw [measure_compl ht (measure_ne_top _ _), h, h_univ]
  · intro f h_disj hf h_eq; simp_rw [measure_iUnion h_disj hf, h_eq]

private lemma prod_real_le_one {m : ℕ} (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (V : Fin m → Set ℝ) : ∏ i : Fin m, (μ i).real (V i) ≤ 1 := by
  have h : ∀ s : Finset (Fin m),
      0 ≤ ∏ i ∈ s, (μ i).real (V i) ∧ ∏ i ∈ s, (μ i).real (V i) ≤ 1 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact ⟨mul_nonneg measureReal_nonneg ih.1,
        (mul_le_of_le_one_left ih.1 (probReal_le_one (μ a) (V a))).trans ih.2⟩
  exact (h Finset.univ).2

private lemma ofReal_fin_prod_toReal {m : ℕ} (f : Fin m → ℝ≥0∞) (hf : ∀ i, f i ≠ ⊤) :
    ENNReal.ofReal (∏ i, (f i).toReal) = ∏ i, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Fin.prod_univ_succ, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hf 0), ih (fun i => f i.succ) (fun i => hf i.succ)]

private lemma condDistrib_pi_noise_ae_eq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} {ε : Fin m → Ω → ℝ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hNoise : CondIndepNoise ε X hX_vec hX P) :
    ProbabilityTheory.condDistrib (fun ω i => ε i ω) (fun ω i => X i ω) P =ᵐ[
        P.map (fun ω i => X i ω)]
      piKernel (fun i => (ProbabilityTheory.condDistrib (ε i) (X i) P).comap
        (fun x : Fin m → EuclideanSpace ℝ (Fin d) => x i) (measurable_pi_apply i)) := by
  let X_vec : Ω → Fin m → EuclideanSpace ℝ (Fin d) := fun ω i => X i ω
  let ε_vec : Ω → Fin m → ℝ := fun ω i => ε i ω
  let κ : ProbabilityTheory.Kernel (Fin m → EuclideanSpace ℝ (Fin d)) (Fin m → ℝ) :=
    piKernel (fun i => (ProbabilityTheory.condDistrib (ε i) (X i) P).comap
      (fun x => x i) (measurable_pi_apply i))
  have hε_vec : Measurable ε_vec := measurable_pi_iff.mpr hε
  refine condDistrib_ae_eq_of_measure_eq_compProd hX_vec.aemeasurable hε_vec.aemeasurable ?_
  refine measure_prod_pi_ext (by simp) fun U V hU hV => ?_
  have hV_pi : MeasurableSet (Set.pi Set.univ V) := MeasurableSet.univ_pi hV
  have h_ce_coord : ∀ i : Fin m, P⟦ε i ⁻¹' (V i) | MeasurableSpace.comap X_vec inferInstance⟧ =ᵐ[P]
      fun ω => (ProbabilityTheory.condDistrib (ε i) (X i) P (X i ω)).real (V i) := fun i => by
    have hsup : MeasurableSpace.comap X_vec inferInstance ⊔
        MeasurableSpace.comap (X i) inferInstance = MeasurableSpace.comap X_vec inferInstance :=
      sup_of_le_left (by
        rw [show X i = (fun x : Fin m → EuclideanSpace ℝ (Fin d) => x i) ∘ X_vec from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le)
    have hdrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hX_vec.comap_le (hX i).comap_le (hε i).comap_le (hNoise.2 i).symm
      (⟨V i, hV i, rfl⟩ : MeasurableSet[MeasurableSpace.comap (ε i) inferInstance] (ε i ⁻¹' V i))
    rw [hsup] at hdrop
    exact hdrop.trans (condDistrib_ae_eq_condExp (μ := P) (hX i) (hε i) (hV i)).symm
  have h_ce_prod : P⟦⋂ i : Fin m, ε i ⁻¹' (V i) | MeasurableSpace.comap X_vec inferInstance⟧ =ᵐ[P]
      fun ω => ∏ i : Fin m, (ProbabilityTheory.condDistrib (ε i) (X i) P (X i ω)).real (V i) := by
    have hind_ce := (iCondIndepFun_iff_condExp_inter_preimage_eq_mul
      (fun _ => inferInstance) ε hε).1 hNoise.1 Finset.univ (sets := V) (fun i _ => hV i)
    simp only [Finset.mem_univ, Set.iInter_true] at hind_ce
    refine hind_ce.trans ?_
    filter_upwards [ae_all_iff.2 h_ce_coord] with ω hω
    rw [Finset.prod_apply]; exact Finset.prod_congr rfl fun i _ => hω i
  have h_meas_prod : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) =>
      ∏ i : Fin m, (ProbabilityTheory.condDistrib (ε i) (X i) P (x i)).real (V i)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      ((Kernel.measurable_coe _ (hV i)).comp (measurable_pi_apply i)).ennreal_toReal
  have h_int_map : Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin d) =>
      ∏ i : Fin m, (ProbabilityTheory.condDistrib (ε i) (X i) P (x i)).real (V i))
      (P.map X_vec) :=
    Integrable.of_bound h_meas_prod.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => measureReal_nonneg)]
      exact prod_real_le_one (fun i => ProbabilityTheory.condDistrib (ε i) (X i) P (x i)) V)
  have h_set_int : ∫ x in U, (∏ i : Fin m,
      (ProbabilityTheory.condDistrib (ε i) (X i) P (x i)).real (V i)) ∂(P.map X_vec) =
      P.real (X_vec ⁻¹' U ∩ ⋂ i : Fin m, ε i ⁻¹' (V i)) := by
    rw [setIntegral_map hU h_meas_prod.aestronglyMeasurable hX_vec.aemeasurable]
    calc ∫ ω in X_vec ⁻¹' U, (∏ i : Fin m,
          (ProbabilityTheory.condDistrib (ε i) (X i) P (X i ω)).real (V i)) ∂P
        = ∫ ω in X_vec ⁻¹' U, (P⟦⋂ i : Fin m, ε i ⁻¹' (V i) |
            MeasurableSpace.comap X_vec inferInstance⟧) ω ∂P :=
          setIntegral_congr_ae (hX_vec hU) (h_ce_prod.mono fun _ hω _ => hω.symm)
      _ = ∫ ω in X_vec ⁻¹' U,
            (⋂ i : Fin m, ε i ⁻¹' (V i)).indicator (fun _ => (1 : ℝ)) ω ∂P :=
          setIntegral_condExp hX_vec.comap_le (Integrable.indicator (integrable_const 1)
            (MeasurableSet.iInter fun i => hε i (hV i))) ⟨U, hU, rfl⟩
      _ = P.real (X_vec ⁻¹' U ∩ ⋂ i : Fin m, ε i ⁻¹' (V i)) := by
          rw [setIntegral_indicator (MeasurableSet.iInter fun i => hε i (hV i)),
            setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have h_ofReal_lhs : ENNReal.ofReal (∫ x in U, (∏ i : Fin m,
      (ProbabilityTheory.condDistrib (ε i) (X i) P (x i)).real (V i)) ∂(P.map X_vec)) =
      ∫⁻ x in U, (∏ i : Fin m, ProbabilityTheory.condDistrib (ε i) (X i) P (x i) (V i))
        ∂(P.map X_vec) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_map.integrableOn
      (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg)]
    refine setLIntegral_congr_fun hU (fun x _ => ?_); simp_rw [measureReal_def]
    exact ofReal_fin_prod_toReal _ fun i => measure_ne_top _ _
  have h_mu1 : (P.map (fun ω => (X_vec ω, ε_vec ω))) (U ×ˢ Set.pi Set.univ V) =
      P (X_vec ⁻¹' U ∩ ⋂ i : Fin m, ε i ⁻¹' (V i)) := by
    rw [Measure.map_apply (hX_vec.prodMk hε_vec) (hU.prod hV_pi)]
    congr 1; ext ω; simp [X_vec, ε_vec]
  have h_mu2 : (P.map X_vec ⊗ₘ κ) (U ×ˢ Set.pi Set.univ V) =
      ∫⁻ x in U, (∏ i : Fin m, ProbabilityTheory.condDistrib (ε i) (X i) P (x i) (V i))
        ∂(P.map X_vec) := by
    rw [Measure.compProd_apply_prod hU hV_pi]
    refine setLIntegral_congr_fun hU (fun x _ => ?_)
    rw [piKernel_apply, Measure.pi_pi]; simp_rw [Kernel.comap_apply]
  rw [h_mu1, h_mu2, ← h_ofReal_lhs, h_set_int, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

private noncomputable def piResponseKernel {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (κ : Fin m → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ)
    [∀ i, IsMarkovKernel (κ i)] :
    ProbabilityTheory.Kernel (Fin m → EuclideanSpace ℝ (Fin d)) (Fin m → ℝ) :=
  piKernel (fun i => (shiftedNoiseKernel θStar (κ i) id measurable_id).comap
    (fun x : Fin m → EuclideanSpace ℝ (Fin d) => x i) (measurable_pi_apply i))

private instance isMarkovKernel_piResponseKernel {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (κ : Fin m → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ)
    [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piResponseKernel θStar κ) := by rw [piResponseKernel]; infer_instance

private lemma piResponseKernel_apply {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (κ : Fin m → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ) [∀ i, IsMarkovKernel (κ i)]
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    piResponseKernel θStar κ x =
      Measure.pi (fun i => (κ i (x i)).map (fun e => ⟪θStar, x i⟫_ℝ + e)) := by
  rw [piResponseKernel, piKernel_apply]; congr 1 with i
  rw [Kernel.comap_apply, shiftedNoiseKernel_apply]; rfl

private lemma condDistrib_pi_response_ae_eq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P) :
    ProbabilityTheory.condDistrib (fun ω i => Y i ω) (fun ω i => X i ω) P =ᵐ[
        P.map (fun ω i => X i ω)]
      piResponseKernel θStar (fun i => ProbabilityTheory.condDistrib (ε i) (X i) P) := by
  let X_vec : Ω → Fin m → EuclideanSpace ℝ (Fin d) := fun ω i => X i ω
  let ε_vec : Ω → Fin m → ℝ := fun ω i => ε i ω
  let Y_vec : Ω → Fin m → ℝ := fun ω i => Y i ω
  have hε_vec : Measurable ε_vec := measurable_pi_iff.mpr hε
  have hY : ∀ i, Measurable (Y i) := fun i =>
    (funext (hY_eq i) : Y i = fun ω => ⟪θStar, X i ω⟫_ℝ + ε i ω) ▸
      ((measurable_inner_const θStar).comp (hX i)).add (hε i)
  have hY_vec : Measurable Y_vec := measurable_pi_iff.mpr hY
  refine condDistrib_ae_eq_of_measure_eq_compProd hX_vec.aemeasurable hY_vec.aemeasurable ?_
  let f : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) →
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) :=
    fun p => (p.1, fun i => ⟪θStar, p.1 i⟫_ℝ + p.2 i)
  have hf : Measurable f := measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    ((measurable_inner_const θStar).comp ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd))
  have hmap1 : P.map (fun ω => (X_vec ω, Y_vec ω)) =
      (P.map (fun ω => (X_vec ω, ε_vec ω))).map f := by
    rw [Measure.map_map hf (hX_vec.prodMk hε_vec)]
    congr 1; exact funext fun ω => Prod.ext rfl (funext fun i => hY_eq i ω)
  rw [hmap1, ← compProd_map_condDistrib (X := X_vec) (Y := ε_vec)
      hX_vec.aemeasurable hε_vec.aemeasurable,
    Measure.compProd_congr (condDistrib_pi_noise_ae_eq hX_vec hX hε hNoise)]
  ext A hA
  rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA), Measure.compProd_apply hA]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
  rw [piResponseKernel_apply, piKernel_apply]
  let g_e : (Fin m → ℝ) → (Fin m → ℝ) := fun e i => ⟪θStar, x i⟫_ℝ + e i
  have hg_e : Measurable g_e :=
    measurable_pi_iff.mpr fun i => (measurable_const_add _).comp (measurable_pi_apply i)
  have hmp : (Measure.pi fun i : Fin m =>
      ((ProbabilityTheory.condDistrib (ε i) (X i) P).comap
        (fun x : Fin m → EuclideanSpace ℝ (Fin d) => x i) (measurable_pi_apply i)) x).map g_e =
      Measure.pi (fun i : Fin m =>
        (ProbabilityTheory.condDistrib (ε i) (X i) P (x i)).map
          (fun e => ⟪θStar, x i⟫_ℝ + e)) := by
    rw [Measure.pi_map_pi (fun i => (measurable_const_add _).aemeasurable)]
    simp_rw [Kernel.comap_apply]
  rw [← hmp, Measure.map_apply hg_e (measurable_prodMk_left hA)]
  simp only [Set.preimage_preimage, f, g_e]

private lemma measurableSet_coverageCount_ge {m d : ℕ} (k : ℕ)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {q : (Fin m → EuclideanSpace ℝ (Fin d)) × ((Fin m → ℝ) × (Fin m → ℝ)) |
      k ≤ coverageCount q.1 q.2.1 q.2.2 θStar} := by
  have hi_meas : ∀ i : Fin m, MeasurableSet
      {q : (Fin m → EuclideanSpace ℝ (Fin d)) × ((Fin m → ℝ) × (Fin m → ℝ)) |
        ⟪θStar, q.1 i⟫_ℝ ∈ residualInterval (q.2.1 i) (q.2.2 i)} := fun i =>
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd)) :
      Measurable fun q : (Fin m → EuclideanSpace ℝ (Fin d)) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
        (q.1 i, (q.2.1 i, q.2.2 i)))
      (measurableSet_inner_mem_residualInterval θStar id measurable_id)
  refine (measurableSet_Ici (a := k)).preimage ?_
  rw [show (fun q : (Fin m → EuclideanSpace ℝ (Fin d)) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
      coverageCount q.1 q.2.1 q.2.2 θStar) = fun q => ∑ i : Fin m,
        ({q' | ⟪θStar, q'.1 i⟫_ℝ ∈ residualInterval (q'.2.1 i) (q'.2.2 i)} :
          Set ((Fin m → EuclideanSpace ℝ (Fin d)) ×
            ((Fin m → ℝ) × (Fin m → ℝ)))).indicator (fun _ => (1 : ℕ)) q from by
    ext q; rw [coverageCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact (Set.indicator_of_mem h (fun _ => (1 : ℕ))).symm
    · exact (Set.indicator_of_notMem h (fun _ => (1 : ℕ))).symm]
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.indicator (hi_meas i)

private lemma poissonBinomSurvival_le_prod_pi_real {m d : ℕ} (k : ℕ)
    (θStar : EuclideanSpace ℝ (Fin d)) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (μ_ε : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ_ε i)]
    (μ_yhat : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ_yhat] :
    poissonBinomSurvival m k
        (fun i => min ((μ_ε i).real (Set.Iic 0)) ((μ_ε i).real (Set.Ici 0))) ≤
      ((Measure.pi fun i => (μ_ε i).map (fun e => ⟪θStar, x i⟫_ℝ + e)).prod μ_yhat).real
        {p : (Fin m → ℝ) × (Fin m → ℝ) | k ≤ coverageCount x p.1 p.2 θStar} := by
  let ν : Fin m → Measure ℝ := fun i => (μ_ε i).map (fun e => ⟪θStar, x i⟫_ℝ + e)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    ⟨by rw [Measure.map_apply (measurable_const_add _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let S : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    {p : (Fin m → ℝ) × (Fin m → ℝ) | k ≤ coverageCount x p.1 p.2 θStar}
  have hS : MeasurableSet S :=
    (measurable_const.prodMk measurable_id) (measurableSet_coverageCount_ge k θStar)
  have h_bds : ∀ i, 0 ≤ min ((μ_ε i).real (Set.Iic 0)) ((μ_ε i).real (Set.Ici 0)) ∧
      min ((μ_ε i).real (Set.Iic 0)) ((μ_ε i).real (Set.Ici 0)) ≤ 1 := fun i =>
    ⟨le_min measureReal_nonneg measureReal_nonneg,
      (min_le_left _ _).trans (probReal_le_one (μ_ε i) (Set.Iic 0))⟩
  let c : ℝ := poissonBinomSurvival m k
    (fun i => min ((μ_ε i).real (Set.Iic 0)) ((μ_ε i).real (Set.Ici 0)))
  have h_enn : ENNReal.ofReal c ≤ ((Measure.pi ν).prod μ_yhat) S := by
    calc ENNReal.ofReal c = ENNReal.ofReal c * μ_yhat Set.univ := by simp
      _ = ∫⁻ _, ENNReal.ofReal c ∂μ_yhat := (lintegral_const (ENNReal.ofReal c)).symm
      _ ≤ ∫⁻ yhat, (Measure.pi ν) ((fun y => (y, yhat)) ⁻¹' S) ∂μ_yhat := by
        refine lintegral_mono fun yhat => ?_
        let B : Fin m → Set ℝ := fun i => {y_i : ℝ | ⟪θStar, x i⟫_ℝ ∈ residualInterval y_i (yhat i)}
        have hB : ∀ i, MeasurableSet (B i) := fun i => (measurable_id.prodMk measurable_const)
          (measurableSet_residualInterval_prod ⟪θStar, x i⟫_ℝ)
        rw [show (fun y : Fin m → ℝ => (y, yhat)) ⁻¹' S =
            {y : Fin m → ℝ | k ≤ #{i : Fin m | y i ∈ B i}} from
          Set.ext fun y => by simp [S, coverageCount_def, B]]
        have h_mono : c ≤ poissonBinomSurvival m k (fun i => (ν i).real (B i)) := by
          refine poissonBinomSurvival_monotone m k h_bds
            (fun i => ⟨measureReal_nonneg, probReal_le_one (ν i) (B i)⟩) fun i => ?_
          rw [measureReal_def, measureReal_def, measureReal_def,
            Measure.map_apply (measurable_const_add _) (hB i),
            ← ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _)]
          refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
          rcases le_total ⟪θStar, x i⟫_ℝ (yhat i) with hzy | hyz
          · exact (min_le_left _ _).trans
              (measure_mono fun _ he => mem_residualInterval_of_le_of_nonpos hzy he)
          · exact (min_le_right _ _).trans
              (measure_mono fun _ he => mem_residualInterval_of_ge_of_nonneg hyz he)
        exact (ENNReal.ofReal_le_ofReal h_mono).trans
          (ENNReal.ofReal_le_of_le_toReal (poissonBinomSurvival_pi_bernoulli k ν hB))
      _ = ((Measure.pi ν).prod μ_yhat) S := (Measure.prod_apply_symm hS).symm
  have h_real := ENNReal.toReal_mono (measure_ne_top _ _) h_enn
  rwa [ENNReal.toReal_ofReal (poissonBinomSurvival_nonneg m k h_bds), ← measureReal_def] at h_real

private lemma measurable_poissonBinomSurvival_eval {m d : ℕ} (k : ℕ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) =>
      poissonBinomSurvival m k (fun i => g i (x i))) := by
  induction m generalizing k with
  | zero => cases k <;> exact measurable_const
  | succ m ih =>
    cases k with
    | zero => exact measurable_const
    | succ k =>
      have hcast : Measurable
          (fun x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) => fun i : Fin m => x i.castSucc) :=
        Measurable.of_eval fun i => measurable_pi_apply i.castSucc
      have hlast : Measurable (fun x : Fin (m + 1) → EuclideanSpace ℝ (Fin d) =>
          g (Fin.last m) (x (Fin.last m))) :=
        (hg (Fin.last m)).comp (measurable_pi_apply (Fin.last m))
      simp_rw [poissonBinomSurvival_succ_succ]
      exact ((measurable_const.sub hlast).mul
        ((ih (k + 1) (fun i => g i.castSucc) fun i => hg i.castSucc).comp hcast)).add
        (hlast.mul ((ih k (fun i => g i.castSucc) fun i => hg i.castSucc).comp hcast))

private lemma integral_poissonBinomSurvival_le_probReal
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {m d : ℕ} (k : ℕ)
    (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω)) :
    ∫ ω, poissonBinomSurvival m k (fun i => noiseQuantileBalance (ε i) (X i) P (X i ω)) ∂P ≤
      P.real {ω | k ≤ coverageCount (fun i => X i ω) (fun i => Y i ω)
        (fun i => Yhat i ω) θStar} := by
  have hY : ∀ i, Measurable (Y i) := fun i =>
    (funext (hY_eq i) : Y i = fun ω => ⟪θStar, X i ω⟫_ℝ + ε i ω) ▸
      ((measurable_inner_const θStar).comp (hX i)).add (hε i)
  have hY_vec : Measurable (fun ω i => Y i ω) := measurable_pi_iff.mpr hY
  have hYhat_vec : Measurable (fun ω i => Yhat i ω) := measurable_pi_iff.mpr hYhat
  have h_bds : ∀ i x, 0 ≤ noiseQuantileBalance (ε i) (X i) P x ∧
      noiseQuantileBalance (ε i) (X i) P x ≤ 1 := fun i x =>
    ⟨noiseQuantileBalance_nonneg _ _ _ _, noiseQuantileBalance_le_one _ _ _ _⟩
  exact integral_le_probReal_of_ae_condDistrib hX_vec (hY_vec.prodMk hYhat_vec)
    (measurable_poissonBinomSurvival_eval k (fun i => noiseQuantileBalance (ε i) (X i) P)
      (fun i => measurable_noiseQuantileBalance (ε i) (X i) P))
    (fun x => poissonBinomSurvival_nonneg m k (fun i => h_bds i (x i)))
    (fun x => poissonBinomSurvival_le_one m k (fun i => h_bds i (x i)))
    (measurableSet_coverageCount_ge k θStar) (by
      filter_upwards [condDistrib_prod_eq_of_condIndepFun hX_vec hY_vec hYhat_vec hPred,
        condDistrib_pi_response_ae_eq θStar hX_vec hX hε hY_eq hNoise] with x hpair hxY
      rw [hpair, Kernel.prod_apply, hxY, piResponseKernel_apply]
      exact poissonBinomSurvival_le_prod_pi_real k θStar x
        (fun i => ProbabilityTheory.condDistrib (ε i) (X i) P (x i))
        (ProbabilityTheory.condDistrib (fun ω i => Yhat i ω) (fun ω i => X i ω) P x))

/-- Finite-sample binomial lower bound on coverage count under independent covariates and expected
conditional quantile balance. -/
theorem coverage_guarantee_of_expectation {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hb_int : ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) (k : ℕ) :
    binomTail m k b ≤ P.real {ω | k ≤ coverageCount (fun i => X i ω)
      (fun i => Y i ω) (fun i => Yhat i ω) θStar} :=
  (binomTail_le_integral_poissonBinomSurvival k hX_indep hX
    (fun i => measurable_noiseQuantileBalance (ε i) (X i) P)
    (fun _ _ => ⟨noiseQuantileBalance_nonneg _ _ _ _, noiseQuantileBalance_le_one _ _ _ _⟩)
    hb0 hb1 hb_int).trans
    (integral_poissonBinomSurvival_le_probReal k θStar hX_vec hX hε hYhat hY_eq hNoise hPred)

/-- Finite-sample binomial lower bound on coverage count under almost-everywhere uniform
conditional quantile balance without assuming independence across covariates. -/
theorem coverage_guarantee_of_forall {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hb_ae : ∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x) (k : ℕ) :
    binomTail m k b ≤ P.real {ω | k ≤ coverageCount (fun i => X i ω)
      (fun i => Y i ω) (fun i => Yhat i ω) θStar} := by
  have h_bds : ∀ ω i, 0 ≤ noiseQuantileBalance (ε i) (X i) P (X i ω) ∧
      noiseQuantileBalance (ε i) (X i) P (X i ω) ≤ 1 := fun ω i =>
    ⟨noiseQuantileBalance_nonneg _ _ _ _, noiseQuantileBalance_le_one _ _ _ _⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ i, b ≤ noiseQuantileBalance (ε i) (X i) P (X i ω) :=
    ae_all_iff.mpr fun i => ae_of_ae_map (hX i).aemeasurable (hb_ae i)
  have h_ae_pt : ∀ᵐ ω ∂P, binomTail m k b ≤ poissonBinomSurvival m k
      (fun i => noiseQuantileBalance (ε i) (X i) P (X i ω)) := by
    filter_upwards [hae_all] with ω hω
    exact (poissonBinomSurvival_const m k b).symm.trans_le
      (poissonBinomSurvival_monotone m k (fun _ => ⟨hb0, hb1⟩) (h_bds ω) hω)
  have h_int : Integrable (fun ω =>
      poissonBinomSurvival m k (fun i => noiseQuantileBalance (ε i) (X i) P (X i ω))) P :=
    Integrable.of_bound ((measurable_poissonBinomSurvival_eval k
      (fun i => noiseQuantileBalance (ε i) (X i) P)
      (fun i => measurable_noiseQuantileBalance (ε i) (X i) P)).comp hX_vec).aestronglyMeasurable
      1 (ae_of_all P fun ω => by
        rw [Real.norm_of_nonneg (poissonBinomSurvival_nonneg m k (h_bds ω))]
        exact poissonBinomSurvival_le_one m k (h_bds ω))
  have hbin : binomTail m k b ≤
      ∫ ω, poissonBinomSurvival m k (fun i => noiseQuantileBalance (ε i) (X i) P (X i ω)) ∂P := by
    calc binomTail m k b = ∫ _, binomTail m k b ∂P := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) h_int h_ae_pt
  exact hbin.trans
    (integral_poissonBinomSurvival_le_probReal k θStar hX_vec hX hε hYhat hY_eq hNoise hPred)

/-- Unified finite-sample binomial lower bound on coverage count under either the expected
quantile balance assumption (with independent covariates) or the almost-everywhere uniform
quantile balance assumption. -/
theorem coverage_guarantee {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) (k : ℕ) :
    binomTail m k b ≤ P.real {ω | k ≤ coverageCount (fun i => X i ω)
      (fun i => Y i ω) (fun i => Yhat i ω) θStar} := by
  rcases hA2 with ⟨hX_indep, hb_int⟩ | hb_ae
  · exact coverage_guarantee_of_expectation θStar hX_vec hX hε hYhat hY_eq hNoise hPred
      hb0 hb1 hX_indep hb_int k
  · exact coverage_guarantee_of_forall θStar hX_vec hX hε hYhat hY_eq hNoise hPred
      hb0 hb1 hb_ae k

private lemma le_one_of_a2 {Ω : Type*} [MeasurableSpace Ω]
    {m d : ℕ} (hm : 0 < m) {ε : Fin m → Ω → ℝ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, Measurable (X i)) {P : Measure Ω} [IsProbabilityMeasure P] {b : ℝ}
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) : b ≤ 1 := by
  let i0 : Fin m := ⟨0, hm⟩
  have hle : ∫ ω, noiseQuantileBalance (ε i0) (X i0) P (X i0 ω) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
    integral_mono (integrable_noiseQuantileBalance (ε i0) (X i0) (hX i0) P)
      (integrable_const 1) (fun ω => noiseQuantileBalance_le_one (ε i0) (X i0) P (X i0 ω))
  simp only [integral_const, probReal_univ, one_smul] at hle
  rcases hA2 with ⟨_, hb_int⟩ | hb_ae
  · exact (hb_int i0).trans hle
  · exact (expectation_ge_of_ae_ge (ε i0) (X i0) (hX i0) P
      (ae_of_ae_map (hX i0).aemeasurable (hb_ae i0))).trans hle

/-- Finite-sample binomial lower bound on coverage count for nonempty samples `0 < m`, inferring
`b ≤ 1` automatically from the quantile balance hypothesis. -/
theorem coverage_guarantee_of_pos {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (hm : 0 < m) (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {b : ℝ} (hb0 : 0 ≤ b)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) (k : ℕ) :
    binomTail m k b ≤ P.real {ω | k ≤ coverageCount (fun i => X i ω)
      (fun i => Y i ω) (fun i => Yhat i ω) θStar} :=
  coverage_guarantee θStar hX_vec hX hε hYhat hY_eq hNoise hPred hb0
    (le_one_of_a2 hm hX hA2) hA2 k

/-- Finite-sample coverage guarantee `1 - α ≤ P(θStar ∈ riiConfidenceRegion α b ...)` for
`0 ≤ α` and `b ∈ [0, 1]`. -/
theorem riiConfidenceRegion_coverage {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) :
    1 - α ≤ P.real {ω | θStar ∈ riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} :=
  (one_sub_le_binomTail_kThreshold m hα b).trans
    (coverage_guarantee θStar hX_vec hX hε hYhat hY_eq hNoise hPred hb0 hb1 hA2
      (kThreshold m α b))

/-- Finite-sample coverage guarantee for `riiConfidenceRegion` on nonempty samples `0 < m`,
inferring `b ≤ 1` automatically. -/
theorem riiConfidenceRegion_coverage_of_pos {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (hm : 0 < m) (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) :
    1 - α ≤ P.real {ω | θStar ∈ riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} :=
  riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred hα hb0
    (le_one_of_a2 hm hX hA2) hA2

/-- Finite-sample coverage guarantee `1 - α ≤ P(θStar ∈ riiConfidenceRegionPos α b ...)` for
`1 ≤ m`, `0 ≤ α`, `b ∈ [0, 1]`, and `(1 - b) ^ m ≤ α`. -/
theorem riiConfidenceRegionPos_coverage {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (hm : 1 ≤ m) (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hαb : (1 - b) ^ m ≤ α)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) :
    1 - α ≤ P.real {ω | θStar ∈ riiConfidenceRegionPos α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} := by
  simp_rw [riiConfidenceRegionPos_eq_of_le hm hαb]
  exact riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred hα hb0 hb1 hA2

/-- Finite-sample coverage guarantee for `riiConfidenceRegionPos` inferring `b ≤ 1`
automatically when `1 ≤ m`. -/
theorem riiConfidenceRegionPos_coverage_of_pos {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {m d : ℕ} (hm : 1 ≤ m) (θStar : EuclideanSpace ℝ (Fin d))
    {ε : Fin m → Ω → ℝ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i))
    (hYhat : ∀ i, Measurable (Yhat i)) (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hαb : (1 - b) ^ m ≤ α)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) :
    1 - α ≤ P.real {ω | θStar ∈ riiConfidenceRegionPos α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} :=
  riiConfidenceRegionPos_coverage hm θStar hX_vec hX hε hYhat hY_eq hNoise hPred hα hb0
    (le_one_of_a2 hm hX hA2) hαb hA2

/-! ### Predictor Conditional Independence Criteria -/

/-- When predictions `Yhat = pred X Z_tr` depend on test inputs `X` and an auxiliary training
random element `Z_tr` independent of `(X, Y)`, `Y` and `Yhat` are conditionally independent given
`X`. -/
theorem condIndepFun_of_indep_train {Ω β_tr : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace β_tr] {m d : ℕ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {Y Yhat : Fin m → Ω → ℝ} (hX_vec : Measurable fun ω i => X i ω)
    (hY_vec : Measurable fun ω i => Y i ω) {Z_tr : Ω → β_tr} (hZ : Measurable Z_tr)
    (pred : (Fin m → EuclideanSpace ℝ (Fin d)) → β_tr → Fin m → ℝ)
    (hpred : Measurable (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × β_tr => pred p.1 p.2))
    (hYhat_eq : ∀ i ω, Yhat i ω = pred (fun j => X j ω) (Z_tr ω) i)
    {P : Measure Ω} [IsFiniteMeasure P]
    (hIndep : (fun ω => (fun i => X i ω, fun i => Y i ω)) ⟂ᵢ[P] Z_tr) :
    (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω) := by
  have hY_indep_Z : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] Z_tr :=
    condIndep_of_indep_join hX_vec.comap_le hY_vec.comap_le hZ.comap_le
      ((MeasurableSpace.comap_prodMk (fun ω i => X i ω) (fun ω i => Y i ω)).symm ▸ hIndep)
  have hY_indep_XZ : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P]
      (fun ω => (fun i => X i ω, Z_tr ω)) := by
    refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (hX_vec.prodMk hZ).comap_le hX_vec.comap_le hY_vec.comap_le fun F hF => ?_)
    have hcomap : MeasurableSpace.comap (fun ω => (fun i => X i ω, Z_tr ω)) inferInstance =
        MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
          MeasurableSpace.comap Z_tr inferInstance :=
      MeasurableSpace.comap_prodMk (fun ω i => X i ω) Z_tr
    rw [hcomap, sup_comm (MeasurableSpace.comap (fun ω i => X i ω) inferInstance),
      sup_assoc, sup_idem]
    exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hZ.comap_le hX_vec.comap_le hY_vec.comap_le hY_indep_Z.symm hF
  rw [show (fun ω i => Yhat i ω) =
      (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × β_tr => pred p.1 p.2) ∘
        (fun ω => (fun i => X i ω, Z_tr ω)) from funext fun ω => funext fun i => hYhat_eq i ω]
  exact hY_indep_XZ.comp measurable_id hpred

/-- For any fixed deterministic realization `z_tr`, predictions `pred X z_tr` are conditionally
independent of `Y` given `X`. -/
theorem condIndepFun_of_deterministic_pred {Ω β_tr : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {m d : ℕ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {Y : Fin m → Ω → ℝ} (hX_vec : Measurable fun ω i => X i ω)
    (hY_vec : Measurable fun ω i => Y i ω)
    (pred : (Fin m → EuclideanSpace ℝ (Fin d)) → β_tr → Fin m → ℝ) (z_tr : β_tr)
    (hpred : Measurable fun x : Fin m → EuclideanSpace ℝ (Fin d) => pred x z_tr)
    {P : Measure Ω} [IsFiniteMeasure P] :
    (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P]
      (fun ω i => pred (fun j => X j ω) z_tr i) :=
  condIndepFun_of_measurable_right hY_vec (hpred.comp (comap_measurable _))

/-! ### Non-Vacuity Benchmark on Symmetric Rademacher Regression -/

private noncomputable def rademacherMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance isProbabilityMeasure_rademacherMeasure :
    IsProbabilityMeasure rademacherMeasure where
  measure_univ := by simp [rademacherMeasure, ENNReal.inv_two_add_inv_two]

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma measurable_rademacherSign : Measurable rademacherSign := Measurable.of_discrete

private noncomputable abbrev rademacherModelMeasure {m d : ℕ}
    (μX : Fin m → Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (Fin m → EuclideanSpace ℝ (Fin d) × Bool) :=
  Measure.pi (fun i => (μX i).prod rademacherMeasure)

private lemma rademacher_coord_condDistrib_ae {m d : ℕ}
    (μX : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μX i)]
    (i : Fin m) :
    ProbabilityTheory.condDistrib
        (fun ω : Fin m → EuclideanSpace ℝ (Fin d) × Bool => rademacherSign (ω i).2)
        (fun ω : Fin m → EuclideanSpace ℝ (Fin d) × Bool => (ω i).1)
        (rademacherModelMeasure μX) =ᵐ[μX i]
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d))
        (rademacherMeasure.map rademacherSign) := by
  let P := rademacherModelMeasure μX
  let X_i : (Fin m → EuclideanSpace ℝ (Fin d) × Bool) → EuclideanSpace ℝ (Fin d) := fun ω => (ω i).1
  let ε_i : (Fin m → EuclideanSpace ℝ (Fin d) × Bool) → ℝ := fun ω => rademacherSign (ω i).2
  have hX_i : Measurable X_i := measurable_fst.comp (measurable_pi_apply i)
  have hε_i : Measurable ε_i :=
    measurable_rademacherSign.comp (measurable_snd.comp (measurable_pi_apply i))
  have hev : P.map (Function.eval i) = (μX i).prod rademacherMeasure :=
    (measurePreserving_eval (fun j => (μX j).prod rademacherMeasure) i).map_eq
  have h_push : P.map X_i = μX i := by
    rw [show X_i = Prod.fst ∘ Function.eval i from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply i), hev,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h_push]
  refine condDistrib_ae_eq_of_measure_eq_compProd hX_i.aemeasurable hε_i.aemeasurable ?_
  rw [h_push]; ext A hA
  rw [show (fun ω => (X_i ω, ε_i ω)) = (Prod.map id rademacherSign) ∘ Function.eval i from rfl,
    ← Measure.map_map (measurable_id.prodMap measurable_rademacherSign) (measurable_pi_apply i),
    hev, Measure.map_apply (measurable_id.prodMap measurable_rademacherSign) hA,
    Measure.compProd_apply hA, Measure.prod_apply
      ((measurable_id.prodMap measurable_rademacherSign) hA)]
  exact lintegral_congr_ae (ae_of_all _ fun x => by
    dsimp only; rw [Kernel.const_apply,
      Measure.map_apply measurable_rademacherSign (measurable_prodMk_left hA)]; rfl)

/-- Concrete intended-domain non-vacuity benchmark: on any `d`-dimensional regression model with
`m` independent covariate draws, symmetric Rademacher (`±1`) noise, and any measurable predictor
`pred : (Fin m → EuclideanSpace ℝ (Fin d)) → Fin m → ℝ`, there exists a probability space
realizing the linear model, `CondIndepNoise`, and coverage at least `1 - α` for `b = 1 / 2`. -/
theorem rademacher_linear_model_coverage {m d : ℕ}
    (μX : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μX i)]
    (θStar : EuclideanSpace ℝ (Fin d)) (pred : (Fin m → EuclideanSpace ℝ (Fin d)) → Fin m → ℝ)
    (hpred : Measurable pred) {α : ℝ} (hα : 0 ≤ α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ε Y Yhat : Fin m → Ω → ℝ)
      (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)),
      CondIndepNoise ε X hX_vec hX P ∧
      (∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω)) ∧
      (∀ i ω, Yhat i ω = pred (fun j => X j ω) i) ∧
      1 - α ≤ P.real {ω | θStar ∈ riiConfidenceRegion α (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} := by
  let Ω := Fin m → EuclideanSpace ℝ (Fin d) × Bool
  let X : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun i ω => (ω i).1
  let ε : Fin m → Ω → ℝ := fun i ω => rademacherSign (ω i).2
  let Y : Fin m → Ω → ℝ := fun i ω => linearResponse θStar (X i ω) (ε i ω)
  have hX : ∀ i, Measurable (X i) := fun i => measurable_fst.comp (measurable_pi_apply i)
  have hε : ∀ i, Measurable (ε i) :=
    fun i => measurable_rademacherSign.comp (measurable_snd.comp (measurable_pi_apply i))
  have hX_vec : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  have hY : ∀ i, Measurable (Y i) := fun i =>
    (rfl : Y i = fun ω => ⟪θStar, X i ω⟫_ℝ + ε i ω) ▸
      ((measurable_inner_const θStar).comp (hX i)).add (hε i)
  have hIndep_pair : ProbabilityTheory.iIndepFun (fun i ω => (X i ω, ε i ω))
      (rademacherModelMeasure μX) := iIndepFun_pi fun _ =>
    (measurable_fst.prodMk (measurable_rademacherSign.comp measurable_snd)).aemeasurable
  have hb_int : ∀ i, (1 / 2 : ℝ) ≤ ∫ ω, noiseQuantileBalance (ε i) (X i)
      (rademacherModelMeasure μX) (X i ω) ∂(rademacherModelMeasure μX) := by
    intro i; refine expectation_ge_of_ae_ge (ε i) (X i) (hX i) (rademacherModelMeasure μX) ?_
    have h_push : (rademacherModelMeasure μX).map (X i) = μX i := by
      rw [show X i = Prod.fst ∘ Function.eval i from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply i),
        (measurePreserving_eval (fun j => (μX j).prod rademacherMeasure) i).map_eq,
        Measure.map_fst_prod, measure_univ, one_smul]
    have h_ae : ∀ᵐ x ∂((rademacherModelMeasure μX).map (X i)),
        (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) (rademacherModelMeasure μX) x := by
      rw [h_push]; filter_upwards [rademacher_coord_condDistrib_ae μX i] with x hx
      rw [noiseQuantileBalance_def, condQuantileBalance_def, hx, Kernel.const_apply,
        measureReal_def, measureReal_def,
        Measure.map_apply measurable_rademacherSign measurableSet_Iic,
        Measure.map_apply measurable_rademacherSign measurableSet_Ici,
        show rademacherSign ⁻¹' Set.Iic 0 = {false} from Set.ext fun b => by
          cases b <;> simp [rademacherSign],
        show rademacherSign ⁻¹' Set.Ici 0 = {true} from Set.ext fun b => by
          cases b <;> simp [rademacherSign]]
      simp [rademacherMeasure]
    exact ae_of_ae_map (hX i).aemeasurable h_ae
  exact ⟨Ω, inferInstance, inferInstance, rademacherModelMeasure μX, inferInstance, X, ε, Y,
    fun i ω => pred (fun j => X j ω) i, hX_vec, hX,
    condIndepNoise_of_iIndepFun hX_vec hX hε hIndep_pair, fun _ _ => rfl, fun _ _ => rfl,
    riiConfidenceRegion_coverage θStar hX_vec hX hε
      (fun i => (measurable_pi_apply i).comp (hpred.comp hX_vec)) (fun _ _ => rfl)
      (condIndepNoise_of_iIndepFun hX_vec hX hε hIndep_pair)
      (condIndepFun_of_deterministic_pred hX_vec (measurable_pi_iff.mpr hY)
        (fun x (_ : Unit) => pred x) () hpred)
      hα (by norm_num) (by norm_num)
      (Or.inl ⟨hIndep_pair.comp (fun _ p => p.1) (fun _ => measurable_fst), hb_int⟩)⟩

end Papers.arxiv_2401_15254
