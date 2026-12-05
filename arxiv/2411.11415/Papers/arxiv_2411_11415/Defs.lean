module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Tensorization
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Probability.Concentration.Poincare.Constant
public import TauCeti.Probability.Concentration.Poincare.Transport

import PaperLib.Probability.LogSobolev.Entropy

/-!
# Core Definitions for Ballistic Log-Sobolev, Poincaré, and Polyak–Łojasiewicz Constants

This module establishes the foundational definitions and basic algebraic/analytic properties for
Chewi and Stromme (2024, `arXiv:2411.11415`) on a finite-dimensional real inner product space `E`:

* `gibbsMeasure` and `gibbsPartition`: the low-temperature Gibbs probability measure
  $\mu_t \propto e^{-f/t}$ (`volume.tilted (fun x ↦ -f x / t)`) and normalizing constant
  $Z_t = \int e^{-f/t}\,dx$.
* `klDivergence` and `fisherInfoSq`: Kullback–Leibler divergence (`InformationTheory.klDiv`) and
  Fisher information $4 \int \|\nabla u\|^2\,d\mu$ for densities $d\nu / d\mu = u^2$.
* `DefectiveLogSobolevInequality`: the $(C, D)$-defective logarithmic Sobolev inequality
  $\mathrm{Ent}_\mu(u^2) \le 2 C \int \|\nabla u\|^2\,d\mu + D \int u^2\,d\mu$.
* `plConstant` and `dynPlConstant`: the static and dynamic Polyak–Łojasiewicz constants
  $\cpl(f), \cpl^{\mathrm{dyn}}(f) \in \mathbb{R}_{\ge 0} \cup \{\infty\}$.
* `ballisticLogSobolevConstant`, `HasBallisticLogSobolevLimit`, `ballisticPoincareConstant`, and
  `HasBallisticPoincareLimit`: low-temperature limits $\lim_{t \to 0^+} t^{-1} \cls(\mu_t)$ and
  $\lim_{t \to 0^+} t^{-1} \cp(\mu_t)$.
* `lambdaMinHessian`: minimum Rayleigh quotient / smallest eigenvalue of $\nabla^2 f(x_\star)$.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2411_11415

section GibbsPartitionAndMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalizing partition function $Z_t(f) = \int \exp(-f(x)/t)\,dx$ with respect to Lebesgue
volume on `E`. -/
def gibbsPartition (f : E → ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-f x / t) ∂(volume : Measure E)

theorem gibbsPartition_def (f : E → ℝ) (t : ℝ) :
    gibbsPartition f t = ∫ x, Real.exp (-f x / t) ∂(volume : Measure E) := rfl

theorem gibbsPartition_pos {f : E → ℝ} {t : ℝ}
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E)) :
    0 < gibbsPartition f t :=
  integral_exp_pos hint

/-- The low-temperature Gibbs measure $\mu_t \propto \exp(-f/t)$ on `E`, realized via Mathlib's
canonical exponential tilting `Measure.tilted`. -/
def gibbsMeasure (f : E → ℝ) (t : ℝ) : Measure E :=
  (volume : Measure E).tilted (fun x ↦ -f x / t)

theorem gibbsMeasure_def (f : E → ℝ) (t : ℝ) :
    gibbsMeasure f t = (volume : Measure E).tilted (fun x ↦ -f x / t) := rfl

theorem isProbabilityMeasure_gibbsMeasure {f : E → ℝ} {t : ℝ}
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E)) :
    IsProbabilityMeasure (gibbsMeasure f t) :=
  isProbabilityMeasure_tilted hint

/-- Shifting `f` by an additive constant leaves `gibbsMeasure f t` unchanged when
`exp (-f / t)` is integrable. -/
theorem gibbsMeasure_sub_const {f : E → ℝ} (t c : ℝ)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E)) :
    gibbsMeasure (fun x ↦ f x - c) t = gibbsMeasure f t := by
  have heq : (fun x ↦ -(f x - c) / t) = (fun x ↦ -f x / t) + (fun _ ↦ c / t) := by
    ext x; dsimp only [Pi.add_apply]; ring
  rw [gibbsMeasure_def, gibbsMeasure_def, heq, ← tilted_tilted hint (fun _ ↦ c / t)]
  have hprob : IsProbabilityMeasure ((volume : Measure E).tilted (fun x ↦ -f x / t)) :=
    isProbabilityMeasure_tilted hint
  exact tilted_const _ (c / t)

/-- Translating `f` by `xStar` pushes `gibbsMeasure (fun z ↦ f (xStar + z)) t` forward under
`(· + xStar)` to `gibbsMeasure f t`. -/
theorem map_add_right_gibbsMeasure (f : E → ℝ) (xStar : E) (t : ℝ) :
    (gibbsMeasure (fun z ↦ f (xStar + z)) t).map (· + xStar) = gibbsMeasure f t := by
  have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
    measurePreserving_add_right (volume : Measure E) xStar
  have hemb : MeasurableEmbedding (· + xStar) :=
    (Homeomorph.addRight xStar).measurableEmbedding
  ext s hs
  rw [hemb.map_apply, gibbsMeasure_def, gibbsMeasure_def,
    tilted_apply' _ _ (hs.preimage hemb.measurable), tilted_apply' _ _ hs]
  have hint_eq : ∫ z, Real.exp (-f (xStar + z) / t) ∂(volume : Measure E) =
      ∫ x, Real.exp (-f x / t) ∂(volume : Measure E) := by
    have hcomp := hmp.integral_comp hemb (fun x ↦ Real.exp (-f x / t))
    simpa [Function.comp_def, add_comm xStar] using hcomp
  rw [hint_eq]
  have hcomp := hmp.setLIntegral_comp_preimage_emb hemb
    (fun x ↦ ENNReal.ofReal (Real.exp (-f x / t) /
      ∫ y, Real.exp (-f y / t) ∂(volume : Measure E))) s
  simpa [Function.comp_def, add_comm xStar] using hcomp

/-- Translating and centering `f` at `xStar` preserves `logSobolevConstant` of
`gibbsMeasure f t`. -/
theorem logSobolevConstant_gibbsMeasure_translate_sub {f : E → ℝ} (xStar : E) (t : ℝ)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E)) :
    Measure.logSobolevConstant (gibbsMeasure (fun z ↦ f (xStar + z) - f xStar) t) =
      Measure.logSobolevConstant (gibbsMeasure f t) := by
  have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
    measurePreserving_add_right (volume : Measure E) xStar
  have hint_tr : Integrable (fun z ↦ Real.exp (-f (xStar + z) / t)) (volume : Measure E) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.addRight xStar).measurableEmbedding] at hint
    simpa [Function.comp_def, add_comm xStar] using hint
  rw [gibbsMeasure_sub_const t (f xStar) hint_tr, ← map_add_right_gibbsMeasure f xStar t,
    Measure.logSobolevConstant_map_add_right]

omit [FiniteDimensional ℝ E] in
private theorem poincareConstant_map_add_right (μ : Measure E) (a : E) :
    Measure.poincareConstant (μ.map (· + a)) = Measure.poincareConstant μ := by
  refine le_antisymm ?_ ?_
  · refine Measure.le_poincareConstant fun C hC ↦ ?_
    exact Measure.poincareConstant_le_iff.mpr
      ((Measure.poincareInequality_map_add_right_iff a).mpr hC)
  · refine Measure.le_poincareConstant fun C hC ↦ ?_
    exact Measure.poincareConstant_le_iff.mpr
      ((Measure.poincareInequality_map_add_right_iff a).mp hC)

/-- Translating and centering `f` at `xStar` preserves `poincareConstant` of `gibbsMeasure f t`. -/
theorem poincareConstant_gibbsMeasure_translate_sub {f : E → ℝ} (xStar : E) (t : ℝ)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E)) :
    Measure.poincareConstant (gibbsMeasure (fun z ↦ f (xStar + z) - f xStar) t) =
      Measure.poincareConstant (gibbsMeasure f t) := by
  have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
    measurePreserving_add_right (volume : Measure E) xStar
  have hint_tr : Integrable (fun z ↦ Real.exp (-f (xStar + z) / t)) (volume : Measure E) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.addRight xStar).measurableEmbedding] at hint
    simpa [Function.comp_def, add_comm xStar] using hint
  rw [gibbsMeasure_sub_const t (f xStar) hint_tr, ← map_add_right_gibbsMeasure f xStar t,
    poincareConstant_map_add_right]

end GibbsPartitionAndMeasure

section DivergenceAndFisher

/-- Kullback–Leibler divergence $\mathrm{KL}(\nu \| \mu)$ (`InformationTheory.klDiv`). -/
def klDivergence {E : Type*} [MeasurableSpace E] (ν μ : Measure E) : ℝ≥0∞ :=
  InformationTheory.klDiv ν μ

theorem klDivergence_def {E : Type*} [MeasurableSpace E] (ν μ : Measure E) :
    klDivergence ν μ = InformationTheory.klDiv ν μ := rfl

/-- Fisher information $\mathrm{FI}(\nu \| \mu) = 4 \int \|\nabla u\|^2\,d\mu$ when
$d\nu / d\mu = u^2$ (`main.tex:62`, `Remark~\ref{rem:negative_log-density_notation}`). -/
def fisherInfoSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (u : E → ℝ) : ℝ :=
  4 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ

theorem fisherInfoSq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (u : E → ℝ) :
    fisherInfoSq μ u = 4 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := rfl

/-- For unit-mean densities $d\nu = u^2\,d\mu$, `klDivergence` equals
`ENNReal.ofReal (μ.entropy (u^2))`. -/
theorem klDivergence_withDensity_sq_eq_ofReal_entropy {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {u : E → ℝ}
    (hu2_int : Integrable (fun x ↦ u x ^ 2) μ)
    (hu2log_int : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ)
    (hu_norm : ∫ x, u x ^ 2 ∂μ = 1) :
    klDivergence (μ.withDensity (fun x ↦ ENNReal.ofReal (u x ^ 2))) μ =
      ENNReal.ofReal (μ.entropy (fun x ↦ u x ^ 2)) := by
  rw [klDivergence_def]
  exact Measure.klDiv_withDensity_eq_ofReal_entropy (.of_forall fun _ ↦ sq_nonneg _)
    hu2_int hu2log_int hu_norm

end DivergenceAndFisher

section DefectiveLSI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A measure `μ` satisfies a **$(C, D)$-defective logarithmic Sobolev inequality** (`main.tex:472`)
if $\mathrm{Ent}_\mu(u^2) \le 2 C \int \|\nabla u\|^2\,d\mu + D \int u^2\,d\mu$ for every smooth
admissible test function `u`. -/
def DefectiveLogSobolevInequality (μ : Measure E) (C D : ℝ) : Prop :=
  ∀ u : E → ℝ, ContDiff ℝ ∞ u → MemLp (fun x ↦ ‖fderiv ℝ u x‖) 2 μ →
    Integrable (fun x ↦ u x ^ 2) μ → Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ →
    μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + D * ∫ x, u x ^ 2 ∂μ

theorem defectiveLogSobolevInequality_def (μ : Measure E) (C D : ℝ) :
    DefectiveLogSobolevInequality μ C D ↔
      ∀ u : E → ℝ, ContDiff ℝ ∞ u → MemLp (fun x ↦ ‖fderiv ℝ u x‖) 2 μ →
        Integrable (fun x ↦ u x ^ 2) μ → Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ →
        μ.entropy (fun x ↦ u x ^ 2) ≤
          2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + D * ∫ x, u x ^ 2 ∂μ := Iff.rfl

@[simp]
theorem defectiveLogSobolevInequality_zero_right (μ : Measure E) (C : ℝ) :
    DefectiveLogSobolevInequality μ C 0 ↔ μ.LogSobolevInequality C := by
  simp [defectiveLogSobolevInequality_def, Measure.LogSobolevInequality_def]

theorem DefectiveLogSobolevInequality.mono {μ : Measure E} {C C' D D' : ℝ}
    (h : DefectiveLogSobolevInequality μ C D) (hC : C ≤ C') (hD : D ≤ D') :
    DefectiveLogSobolevInequality μ C' D' := by
  intro u hu hdu hu2 hu2log
  calc μ.entropy (fun x ↦ u x ^ 2)
      ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + D * ∫ x, u x ^ 2 ∂μ := h u hu hdu hu2 hu2log
    _ ≤ 2 * C' * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + D' * ∫ x, u x ^ 2 ∂μ :=
      add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_le_mul_of_nonneg_right hD (integral_nonneg fun _ ↦ sq_nonneg _))

theorem Measure.LogSobolevInequality.toDefective {μ : Measure E} {C : ℝ}
    (h : μ.LogSobolevInequality C) : DefectiveLogSobolevInequality μ C 0 :=
  (defectiveLogSobolevInequality_zero_right μ C).mpr h

end DefectiveLSI

section PolyakLojasiewicz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **Polyak–Łojasiewicz (PL) constant** $\cpl(f) \in \mathbb{R}_{\ge 0} \cup \{\infty\}$
(`main.tex:116–120`): the least constant $C \ge 0$ such that
$f(x) - \inf f \le \frac{C}{2} \|\nabla f(x)\|^2$ for all $x \in E$, or `⊤` if none exists. -/
def plConstant (f : E → ℝ) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // ∀ x : E, f x - sInf (Set.range f) ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2},
    (C.1 : ℝ≥0∞)

theorem plConstant_def (f : E → ℝ) :
    plConstant f =
      ⨅ C : {C : ℝ≥0 // ∀ x : E, f x - sInf (Set.range f) ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2},
        (C.1 : ℝ≥0∞) := rfl

theorem plConstant_le_of_forall {f : E → ℝ} {C : ℝ≥0}
    (h : ∀ x : E, f x - sInf (Set.range f) ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2) :
    plConstant f ≤ (C : ℝ≥0∞) :=
  iInf_le_of_le ⟨C, h⟩ le_rfl

theorem le_plConstant {f : E → ℝ} {r : ℝ≥0∞}
    (h : ∀ C : ℝ≥0,
      (∀ x : E, f x - sInf (Set.range f) ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2) →
      r ≤ (C : ℝ≥0∞)) :
    r ≤ plConstant f :=
  le_iInf fun C ↦ h C.1 C.2

theorem plConstant_lt_iff {f : E → ℝ} {r : ℝ≥0∞} :
    plConstant f < r ↔
      ∃ C : ℝ≥0,
        (∀ x : E, f x - sInf (Set.range f) ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2) ∧
        (C : ℝ≥0∞) < r := by
  rw [plConstant, iInf_lt_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C.1, C.2, hC⟩, fun ⟨C, hC, hr⟩ ↦ ⟨⟨C, hC⟩, hr⟩⟩

theorem plConstant_le_iff {f : E → ℝ} {C : ℝ≥0} :
    plConstant f ≤ (C : ℝ≥0∞) ↔
      ∀ x : E, f x - sInf (Set.range f) ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2 := by
  refine ⟨fun h x ↦ ?_, plConstant_le_of_forall⟩
  have hbound : Set.Ioi (C : ℝ) ⊆
      {D : ℝ | f x - sInf (Set.range f) ≤ (D / 2) * ‖gradient f x‖ ^ 2} := by
    intro D hCD
    let D' : ℝ≥0 := ⟨D, C.coe_nonneg.trans hCD.le⟩
    have hCD' : (C : ℝ≥0∞) < (D' : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hCD
    obtain ⟨B, hB, hBD⟩ := plConstant_lt_iff.mp (h.trans_lt hCD')
    exact (hB x).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (ENNReal.coe_lt_coe.mp hBD).le zero_le_two) (sq_nonneg _))
  have hclosed : IsClosed {D : ℝ | f x - sInf (Set.range f) ≤ (D / 2) * ‖gradient f x‖ ^ 2} :=
    isClosed_le continuous_const ((continuous_id.div_const 2).mul continuous_const)
  exact closure_minimal hbound hclosed (by simp)

theorem plConstant_eq_top_iff {f : E → ℝ} :
    plConstant f = ⊤ ↔
      ∀ C : ℝ≥0, ¬ ∀ x : E, f x - sInf (Set.range f) ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2 := by
  constructor
  · intro h C hC
    exact ENNReal.coe_ne_top (top_unique (h ▸ plConstant_le_of_forall hC))
  · intro h
    apply top_unique
    exact le_plConstant fun C hC ↦ (h C hC).elim

/-- When `plConstant f ≠ ⊤`, `f` satisfies the PL inequality with constant `(plConstant f).toReal`.
-/
theorem sub_sInf_le_half_plConstant_mul_norm_gradient_sq {f : E → ℝ} (hfin : plConstant f ≠ ⊤)
    (x : E) :
    f x - sInf (Set.range f) ≤ ((plConstant f).toReal / 2) * ‖gradient f x‖ ^ 2 := by
  lift plConstant f to ℝ≥0 using hfin with C hC
  exact (plConstant_le_iff.mp hC.symm.le) x

/-- Translating and centering `f` at `xStar` leaves `plConstant` invariant when `f` is bounded
below. -/
theorem plConstant_translate_sub {f : E → ℝ} (hbdd : BddBelow (Set.range f)) (xStar : E) :
    plConstant (fun z ↦ f (xStar + z) - f xStar) = plConstant f := by
  have hrange : Set.range (fun z ↦ f (xStar + z) - f xStar) =
      (fun y ↦ y - f xStar) '' Set.range f := by
    ext y
    simp only [mem_range, mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨xStar + z, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x - xStar, by simp⟩
  have hne : (Set.range f).Nonempty := ⟨f xStar, ⟨xStar, rfl⟩⟩
  have hbdd' : BddBelow ((fun y : ℝ ↦ y - f xStar) '' Set.range f) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m - f xStar, by rintro _ ⟨y, hy, rfl⟩; exact sub_le_sub_right (hm hy) _⟩
  have hinf : sInf (Set.range (fun z ↦ f (xStar + z) - f xStar)) =
      sInf (Set.range f) - f xStar := by
    rw [hrange]
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le]
      refine le_csInf hne fun y hy ↦ ?_
      have hmem : y - f xStar ∈ (fun y : ℝ ↦ y - f xStar) '' Set.range f := ⟨y, hy, rfl⟩
      linarith [csInf_le hbdd' hmem]
    · have hne' : ((fun y : ℝ ↦ y - f xStar) '' Set.range f).Nonempty :=
        ⟨f xStar - f xStar, ⟨f xStar, ⟨xStar, rfl⟩, rfl⟩⟩
      refine le_csInf hne' ?_
      rintro _ ⟨y, hy, rfl⟩
      exact sub_le_sub_right (csInf_le hbdd hy) _
  have hgrad (z : E) : gradient (fun w ↦ f (xStar + w) - f xStar) z = gradient f (xStar + z) := by
    have h1 : gradient (fun w ↦ f (xStar + w) - f xStar) z =
        gradient (fun w ↦ f (xStar + w)) z := by
      rw [gradient, gradient]
      have hfd : fderiv ℝ (fun w ↦ f (xStar + w) - f xStar) z =
          fderiv ℝ (fun w ↦ f (xStar + w)) z := fderiv_sub_const (f xStar)
      rw [hfd]
    rw [h1, gradient, gradient]
    have hcomp : (fun w ↦ f (xStar + w)) = (fun w ↦ f (w + xStar)) := by
      ext w; rw [add_comm]
    rw [hcomp, fderiv_comp_add_right, add_comm]
  refine le_antisymm ?_ ?_
  · refine le_plConstant fun C hC ↦ plConstant_le_of_forall fun z ↦ ?_
    rw [hinf, hgrad]
    linarith [hC (xStar + z)]
  · refine le_plConstant fun C hC ↦ plConstant_le_of_forall fun x ↦ ?_
    have hz := hC (x - xStar)
    rw [hinf, hgrad, add_sub_cancel] at hz
    linarith

/-- Forward negative gradient flow trajectory `γ : ℝ → E` starting at `x₀` (`main.tex:545`). -/
def IsNegativeGradientCurve (f : E → ℝ) (x₀ : E) (γ : ℝ → E) : Prop :=
  γ 0 = x₀ ∧ ∀ s : ℝ, 0 ≤ s → HasDerivAt γ (-gradient f (γ s)) s

/-- The **dynamic Polyak–Łojasiewicz constant** $\cpl^{\mathrm{dyn}}(f)$ (`main.tex:546–553`):
the least $C \ge 0$ such that from every $x₀ \in E$ there exists a global negative gradient flow
trajectory satisfying $f(\gamma(s)) - \inf f \le e^{-2s/C}(f(x₀) - \inf f)$ for all $s \ge 0$
(with $e^{-2s/0} = 0$ for $s > 0$ and $1$ for $s = 0$). -/
def dynPlConstant (f : E → ℝ) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // ∀ x₀ : E, ∃ γ : ℝ → E, IsNegativeGradientCurve f x₀ γ ∧
    ∀ s : ℝ, 0 ≤ s →
      f (γ s) - sInf (Set.range f) ≤
        (if (C : ℝ) = 0 then (if s = 0 then 1 else 0) else Real.exp (-2 * s / (C : ℝ))) *
          (f x₀ - sInf (Set.range f))},
    (C.1 : ℝ≥0∞)

end PolyakLojasiewicz

section BallisticConstants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **ballistic log-Sobolev constant** $\cals(f) = \lim_{t \to 0^+} t^{-1} \cls(\mu_t)$
in `ℝ≥0∞` (`eqn:cals` at `main.tex:105`), defined via `liminf` so it is always totalized and agrees
with the limit whenever the limit exists. -/
def ballisticLogSobolevConstant (f : E → ℝ) : ℝ≥0∞ :=
  liminf (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t)) (𝓝[>] 0)

theorem ballisticLogSobolevConstant_def (f : E → ℝ) :
    ballisticLogSobolevConstant f =
      liminf (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t))
        (𝓝[>] 0) := rfl

/-- Predicate asserting that the ballistic log-Sobolev limit $\lim_{t \to 0^+} t^{-1} \cls(\mu_t)$
exists as a finite real number `L : ℝ` (`main.tex:105`, `140–145`). -/
def HasBallisticLogSobolevLimit (f : E → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t))
    (𝓝[>] 0) (𝓝 (ENNReal.ofReal L))

theorem hasBallisticLogSobolevLimit_def (f : E → ℝ) (L : ℝ) :
    HasBallisticLogSobolevLimit f L ↔
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal L)) := Iff.rfl

/-- The **ballistic Poincaré constant** $\cap(f) = \lim_{t \to 0^+} t^{-1} \cp(\mu_t)$ in `ℝ≥0∞`
(`eqn:defn_cap` at `main.tex:165`). -/
def ballisticPoincareConstant (f : E → ℝ) : ℝ≥0∞ :=
  liminf (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t)) (𝓝[>] 0)

theorem ballisticPoincareConstant_def (f : E → ℝ) :
    ballisticPoincareConstant f =
      liminf (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t))
        (𝓝[>] 0) := rfl

/-- Predicate asserting that the ballistic Poincaré limit $\lim_{t \to 0^+} t^{-1} \cp(\mu_t)$
exists as a finite real number `L : ℝ` (`main.tex:165`, `177–181`). -/
def HasBallisticPoincareLimit (f : E → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t))
    (𝓝[>] 0) (𝓝 (ENNReal.ofReal L))

theorem hasBallisticPoincareLimit_def (f : E → ℝ) (L : ℝ) :
    HasBallisticPoincareLimit f L ↔
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal L)) := Iff.rfl

end BallisticConstants

section HessianSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smallest eigenvalue / minimum Rayleigh quotient $\lambda_{\min}(\nabla^2 f(x_\star))$ of the
Hessian operator at `xStar` (`main.tex:180`, `733`). -/
def lambdaMinHessian (f : E → ℝ) (xStar : E) : ℝ :=
  sInf {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ r = ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ}

theorem lambdaMinHessian_def (f : E → ℝ) (xStar : E) :
    lambdaMinHessian f xStar =
      sInf {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ r = ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ} := rfl

theorem bddBelow_rayleighHessian (f : E → ℝ) (xStar : E) :
    BddBelow {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ r = ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ} := by
  refine ⟨-‖TauCeti.hessianOperator f xStar‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h1 : |⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ| ≤
      ‖v‖ * ‖TauCeti.hessianOperator f xStar v‖ := abs_real_inner_le_norm _ _
  have h2 : ‖TauCeti.hessianOperator f xStar v‖ ≤ ‖TauCeti.hessianOperator f xStar‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h3 : |⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ| ≤ ‖TauCeti.hessianOperator f xStar‖ := by
    calc |⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ|
        ≤ ‖v‖ * ‖TauCeti.hessianOperator f xStar v‖ := h1
      _ ≤ ‖v‖ * (‖TauCeti.hessianOperator f xStar‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
      _ = ‖TauCeti.hessianOperator f xStar‖ := by rw [hv]; ring
  linarith [(abs_le.mp h3).1]

/-- For every `v : E`, `lambdaMinHessian f xStar * ‖v‖ ^ 2 ≤ ⟪v, hessianOperator f xStar v⟫_ℝ`. -/
theorem lambdaMinHessian_mul_norm_sq_le (f : E → ℝ) (xStar v : E) :
    lambdaMinHessian f xStar * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hnv]
    have hle : lambdaMinHessian f xStar ≤ ⟪u, TauCeti.hessianOperator f xStar u⟫_ℝ :=
      csInf_le (bddBelow_rayleighHessian f xStar) ⟨u, hu, rfl⟩
    have hbil : ⟪u, TauCeti.hessianOperator f xStar u⟫_ℝ =
        (‖v‖ ^ 2)⁻¹ * ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ := by
      dsimp [u]
      rw [map_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    rw [hbil] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
    rwa [mul_comm (‖v‖ ^ 2), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnv), one_mul] at hmul

/-- On a nontrivial finite-dimensional inner product space `E`, `lambdaMinHessian f xStar` is
attained by a unit vector `v` (`‖v‖ = 1`). -/
theorem exists_unit_rayleigh_eq_lambdaMinHessian [Nontrivial E] (f : E → ℝ) (xStar : E) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ = lambdaMinHessian f xStar := by
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : Continuous (fun v : E ↦ ⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ) :=
    continuous_id.inner (TauCeti.hessianOperator f xStar).continuous
  obtain ⟨v, hv_mem, hv_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hv : ‖v‖ = 1 := by simpa using hv_mem
  refine ⟨v, hv, le_antisymm ?_ (csInf_le (bddBelow_rayleighHessian f xStar) ⟨v, hv, rfl⟩)⟩
  refine le_csInf ⟨⟪v, TauCeti.hessianOperator f xStar v⟫_ℝ, ⟨v, hv, rfl⟩⟩ ?_
  rintro r ⟨w, hw, rfl⟩
  exact hv_min (by simpa using hw)

end HessianSpectrum

end Papers.arxiv_2411_11415
