module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.KolmogorovMetric
public import PaperLib.Probability.Coupling.PolishStrassen
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Environment, Operators, Couplings, and Markov Chains (`arXiv:2409.19874`, Section 2.1–2.2)

Formalizes the environment, stochastic dominance, Kolmogorov metric, Markov operators,
Markov-`(Q, μ)` processes, partial stochastic dominance `α(μ, ν)`, and `≤`-maximal Markov
couplings from Section 2.1–2.2 of Takashi Kamihigashi and John Stachurski,
*Quantitative convergence rates for stochastically monotone Markov chains* (`arXiv:2409.19874`).

## Main declarations

* `Papers.arxiv_2409_19874.orderGraph`: the order graph `𝔾 = {(x', x) | x' ≤ x}` and its
  closedness/measurability on preordered spaces with `OrderClosedTopology`.
* `Papers.arxiv_2409_19874.IsIncreasingBoundedBorel`: increasing bounded Borel functions `ibℬ`.
* `Papers.arxiv_2409_19874.stochDom`, `Papers.arxiv_2409_19874.kolmogorovMetric`: first-order
  stochastic dominance `μ ⪯_s ν` and the Kolmogorov metric `κ(μ, ν)` (`\eqref{eq:defk}`).
* `Papers.arxiv_2409_19874.leftMarkovOp`, `Papers.arxiv_2409_19874.iterLeftMarkovOp`,
  `Papers.arxiv_2409_19874.rightMarkovOp`, `Papers.arxiv_2409_19874.IsMarkovProcess`:
  left/right Markov operators and discrete-time `Markov-(Q, μ)` processes.
* `Papers.arxiv_2409_19874.partialStochDom`,
  `Papers.arxiv_2409_19874.partialStochDom_eq_one_of_stochDom`,
  `Papers.arxiv_2409_19874.IsMarkovCoupling`,
  `Papers.arxiv_2409_19874.IsMaximalOrderMarkovCoupling`: partial stochastic dominance `α(μ, ν)`
  (`\eqref{eq:alo}`), Strassen's theorem (`\eqref{eq:st}`), and `≤`-maximal Markov couplings
  (`\eqref{eq:hq}`).

## Source correspondence

* `ocb2.tex` Section 2.1 (`Environment`, lines 314–379):
  `orderGraph`, `IsIncreasingBoundedBorel`, `stochDom`, `kolmogorovMetric` (`\eqref{eq:defk}`),
  `leftMarkovOp`, `iterLeftMarkovOp`, `rightMarkovOp`, `IsMarkovProcess`.
* `ocb2.tex` Section 2.2 (`Couplings`, lines 381–419):
  `couplingSet`, `partialStochDom` (`\eqref{eq:alo}`), `partialStochDom_eq_one_of_stochDom`
  (`\eqref{eq:st}`), `IsMarkovCoupling`, `IsMaximalOrderMarkovCoupling` (`\eqref{eq:hq}`).

## Formalization Notes

None for Section 2.1–2.2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_19874

/-! ### Section 2.1: Environment, Stochastic Dominance, Kolmogorov Metric, and Markov Operators -/

section Environment

variable {X : Type*}

/-- The graph of the partial order `≤` on `X`, denoted `𝔾 = {(x', x) ∈ X × X | x' ≤ x}` in
Section 2.1 (`ocb2.tex:321`). -/
def orderGraph (X : Type*) [Preorder X] : Set (X × X) :=
  {p : X × X | p.1 ≤ p.2}

/-- Definitional unfolding of `orderGraph`. -/
theorem orderGraph_def (X : Type*) [Preorder X] :
    orderGraph X = {p : X × X | p.1 ≤ p.2} := rfl

/-- Membership characterization for `orderGraph`. -/
@[simp]
theorem mem_orderGraph_iff [Preorder X] {p : X × X} :
    p ∈ orderGraph X ↔ p.1 ≤ p.2 := Iff.rfl

/-- On a preordered topological space with closed order (`OrderClosedTopology X`), `orderGraph X`
is closed in `X × X`. -/
theorem isClosed_orderGraph [TopologicalSpace X] [Preorder X] [OrderClosedTopology X] :
    IsClosed (orderGraph X) :=
  isClosed_le_prod

/-- On a second-countable Borel preordered topological space with closed order, `orderGraph X` is
measurable in `X × X`. -/
theorem measurableSet_orderGraph [TopologicalSpace X] [SecondCountableTopology X]
    [Preorder X] [OrderClosedTopology X] [MeasurableSpace X] [BorelSpace X] :
    MeasurableSet (orderGraph X) :=
  isClosed_orderGraph.measurableSet

/-- An increasing bounded Borel measurable function `h : X → ℝ` (`h ∈ ibℬ` in Section 2.1). -/
def IsIncreasingBoundedBorel [MeasurableSpace X] [Preorder X] (h : X → ℝ) : Prop :=
  Monotone h ∧ Measurable h ∧ ∃ C : ℝ, ∀ x : X, |h x| ≤ C

/-- Definitional unfolding of `IsIncreasingBoundedBorel`. -/
theorem isIncreasingBoundedBorel_def [MeasurableSpace X] [Preorder X] (h : X → ℝ) :
    IsIncreasingBoundedBorel h = (Monotone h ∧ Measurable h ∧ ∃ C : ℝ, ∀ x : X, |h x| ≤ C) := rfl

/-- Characterization of `IsIncreasingBoundedBorel`. -/
@[simp]
theorem isIncreasingBoundedBorel_iff [MeasurableSpace X] [Preorder X] {h : X → ℝ} :
    IsIncreasingBoundedBorel h ↔
      Monotone h ∧ Measurable h ∧ ∃ C : ℝ, ∀ x : X, |h x| ≤ C := Iff.rfl

/-- Monotonicity component of `IsIncreasingBoundedBorel`. -/
theorem IsIncreasingBoundedBorel.monotone [MeasurableSpace X] [Preorder X] {h : X → ℝ}
    (hh : IsIncreasingBoundedBorel h) : Monotone h := hh.1

/-- Measurability component of `IsIncreasingBoundedBorel`. -/
theorem IsIncreasingBoundedBorel.measurable [MeasurableSpace X] [Preorder X] {h : X → ℝ}
    (hh : IsIncreasingBoundedBorel h) : Measurable h := hh.2.1

/-- Uniform boundedness component of `IsIncreasingBoundedBorel`. -/
theorem IsIncreasingBoundedBorel.bdd [MeasurableSpace X] [Preorder X] {h : X → ℝ}
    (hh : IsIncreasingBoundedBorel h) : ∃ C : ℝ, ∀ x : X, |h x| ≤ C := hh.2.2

/-- Integrability of an `IsIncreasingBoundedBorel` function against any finite measure. -/
theorem IsIncreasingBoundedBorel.integrable [MeasurableSpace X] [Preorder X] {h : X → ℝ}
    (hh : IsIncreasingBoundedBorel h) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable h μ := by
  obtain ⟨C, hC⟩ := hh.bdd
  exact .of_bound hh.measurable.aestronglyMeasurable C (.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using hC x)

/-- Any measurable `[0, 1]`-valued monotone function belongs to `ibℬ`. -/
theorem isIncreasingBoundedBorel_of_unit_bdd [MeasurableSpace X] [Preorder X] {h : X → ℝ}
    (hh_mono : Monotone h) (hh_meas : Measurable h) (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    IsIncreasingBoundedBorel h :=
  ⟨hh_mono, hh_meas, 1, fun x ↦ abs_le.mpr ⟨by linarith [(hh_bdd x).1], (hh_bdd x).2⟩⟩

/-- First-order stochastic dominance `μ ⪯_s ν`
(`ProbabilityTheory.IsStochasticallyDominated μ ν`). -/
abbrev stochDom [MeasurableSpace X] [Preorder X] (μ ν : Measure X) : Prop :=
  ProbabilityTheory.IsStochasticallyDominated μ ν

/-- Characterization of `stochDom μ ν` on probability measures via expectations of all
`IsIncreasingBoundedBorel` observables (`ocb2.tex:333`). -/
theorem stochDom_iff_forall_integral_le [MeasurableSpace X] [Preorder X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    stochDom μ ν ↔ ∀ h : X → ℝ, IsIncreasingBoundedBorel h → ∫ x, h x ∂μ ≤ ∫ x, h x ∂ν := by
  refine ⟨fun hdom f hf ↦
    hdom.integral_le_of_monotone hf.monotone hf.measurable (hf.integrable μ) (hf.integrable ν),
    fun h ↦ isStochasticallyDominated_iff.mpr ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩⟩
  have hmono : Monotone (U.indicator (1 : X → ℝ)) := fun x y hxy ↦ by
    by_cases hx : x ∈ U
    · simp [hx, hU_upper hxy hx]
    · by_cases hy : y ∈ U <;> simp [hx, hy]
  have hbdd : ∀ x, 0 ≤ U.indicator (1 : X → ℝ) x ∧ U.indicator (1 : X → ℝ) x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ U <;> simp [hx]
  have hle := h (U.indicator 1)
    (isIncreasingBoundedBorel_of_unit_bdd hmono (measurable_const.indicator hU_meas) hbdd)
  rw [integral_indicator_one hU_meas, integral_indicator_one hU_meas,
    measureReal_def, measureReal_def] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ U) (measure_ne_top ν U)).1 hle

/-- The **Kolmogorov metric** `κ(μ, ν)` between measures `μ` and `ν` (`\eqref{eq:defk}`,
`ocb2.tex:336`), realized by `ProbabilityTheory.kolmogorovDist`. -/
def kolmogorovMetric [MeasurableSpace X] [Preorder X] (μ ν : Measure X) : ℝ :=
  ProbabilityTheory.kolmogorovDist μ ν

/-- Definitional expansion of `kolmogorovMetric μ ν` matching `\eqref{eq:defk}` (`ocb2.tex:336`). -/
theorem kolmogorovMetric_def [MeasurableSpace X] [Preorder X] (μ ν : Measure X) :
    kolmogorovMetric μ ν =
      sSup {r : ℝ | ∃ h : X → ℝ, Monotone h ∧ Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
        r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} :=
  ProbabilityTheory.kolmogorovDist_def μ ν

/-- Identification of `kolmogorovMetric` with `ProbabilityTheory.kolmogorovDist`. -/
theorem kolmogorovMetric_eq_kolmogorovDist [MeasurableSpace X] [Preorder X] (μ ν : Measure X) :
    kolmogorovMetric μ ν = ProbabilityTheory.kolmogorovDist μ ν := rfl

/-- Nonnegativity of `kolmogorovMetric`. -/
theorem kolmogorovMetric_nonneg [MeasurableSpace X] [Preorder X] (μ ν : Measure X) :
    0 ≤ kolmogorovMetric μ ν :=
  ProbabilityTheory.kolmogorovDist_nonneg μ ν

/-- Reflexivity of `kolmogorovMetric`. -/
@[simp]
theorem kolmogorovMetric_self [MeasurableSpace X] [Preorder X] (μ : Measure X) :
    kolmogorovMetric μ μ = 0 :=
  ProbabilityTheory.kolmogorovDist_self μ

/-- Symmetry of `kolmogorovMetric`. -/
theorem kolmogorovMetric_comm [MeasurableSpace X] [Preorder X] (μ ν : Measure X) :
    kolmogorovMetric μ ν = kolmogorovMetric ν μ :=
  ProbabilityTheory.kolmogorovDist_comm μ ν

/-- Triangle inequality for `kolmogorovMetric` on finite measures. -/
theorem kolmogorovMetric_triangle [MeasurableSpace X] [Preorder X] (μ ν ξ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    kolmogorovMetric μ ξ ≤ kolmogorovMetric μ ν + kolmogorovMetric ν ξ :=
  ProbabilityTheory.kolmogorovDist_triangle μ ν ξ

/-- Upper bound `kolmogorovMetric μ ν ≤ 1` for probability measures. -/
theorem kolmogorovMetric_le_one [MeasurableSpace X] [Preorder X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolmogorovMetric μ ν ≤ 1 :=
  ProbabilityTheory.kolmogorovDist_le_one μ ν

/-- Any monotone measurable `[0, 1]`-valued test function satisfies
`|∫ h dμ - ∫ h dν| ≤ kolmogorovMetric μ ν`. -/
theorem abs_integral_sub_le_kolmogorovMetric [MeasurableSpace X] [Preorder X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h : X → ℝ}
    (hh_mono : Monotone h) (hh_meas : Measurable h) (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ kolmogorovMetric μ ν :=
  ProbabilityTheory.abs_integral_sub_le_kolmogorovDist hh_mono hh_meas hh_bdd

/-- Uniform test-function upper bound for `kolmogorovMetric μ ν`. -/
theorem kolmogorovMetric_le_of_forall_abs_integral_sub_le [MeasurableSpace X] [Preorder X]
    {μ ν : Measure X} {c : ℝ}
    (hc : ∀ h : X → ℝ, Monotone h → Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ c) :
    kolmogorovMetric μ ν ≤ c :=
  ProbabilityTheory.kolmogorovDist_le_of_forall_abs_integral_sub_le hc

/-- Left Markov operator `(μ Q)(A) = ∫ Q(x, A) μ(dx)` (`ocb2.tex:363`). -/
def leftMarkovOp [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X) : Measure X :=
  Q ∘ₘ μ

/-- `t`-step left Markov operator `μ Q^t` (`ocb2.tex:537`). -/
def iterLeftMarkovOp [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X) (t : ℕ) : Measure X :=
  ((Q ^ t : Kernel X X) ∘ₘ μ)

/-- Right Markov operator `(Q f)(x) = ∫ f(y) Q(x, dy)` (`ocb2.tex:365`). -/
def rightMarkovOp [MeasurableSpace X] (Q : Kernel X X) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, f y ∂(Q x)

/-- Definitional unfolding of `leftMarkovOp`. -/
theorem leftMarkovOp_def [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X) :
    leftMarkovOp μ Q = Q ∘ₘ μ := rfl

/-- Definitional unfolding of `iterLeftMarkovOp`. -/
theorem iterLeftMarkovOp_def [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X) (t : ℕ) :
    iterLeftMarkovOp μ Q t = ((Q ^ t : Kernel X X) ∘ₘ μ) := rfl

/-- Definitional unfolding of `rightMarkovOp`. -/
theorem rightMarkovOp_def [MeasurableSpace X] (Q : Kernel X X) (f : X → ℝ) (x : X) :
    rightMarkovOp Q f x = ∫ y, f y ∂(Q x) := rfl

/-- Zero-step left Markov iterate `μ Q^0 = μ`. -/
@[simp]
theorem iterLeftMarkovOp_zero [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X) :
    iterLeftMarkovOp μ Q 0 = μ := by
  simp [iterLeftMarkovOp, Kernel.one_def]

/-- One-step left Markov iterate `μ Q^1 = μ Q`. -/
@[simp]
theorem iterLeftMarkovOp_one [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X) :
    iterLeftMarkovOp μ Q 1 = leftMarkovOp μ Q := by
  simp [iterLeftMarkovOp, leftMarkovOp]

/-- Recursive step `μ Q^(t + 1) = (μ Q^t) Q` (`ocb2.tex:363`). -/
theorem iterLeftMarkovOp_succ [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X) (t : ℕ) :
    iterLeftMarkovOp μ Q (t + 1) = leftMarkovOp (iterLeftMarkovOp μ Q t) Q := by
  rw [iterLeftMarkovOp, iterLeftMarkovOp, leftMarkovOp,
    show (Q ^ (t + 1) : Kernel X X) = Q ∘ₖ (Q ^ t) by
      simpa only [Nat.add_comm t 1, pow_one] using Kernel.pow_add Q 1 t,
    Measure.comp_assoc]

/-- Pushing a probability measure through a Markov kernel yields a probability measure. -/
instance isProbabilityMeasure_leftMarkovOp [MeasurableSpace X] (μ : Measure X) (Q : Kernel X X)
    [IsProbabilityMeasure μ] [IsMarkovKernel Q] :
    IsProbabilityMeasure (leftMarkovOp μ Q) := by
  rw [leftMarkovOp]; infer_instance

/-- Pushing a probability measure through `Q ^ t` yields a probability measure. -/
instance isProbabilityMeasure_iterLeftMarkovOp [MeasurableSpace X] (μ : Measure X)
    (Q : Kernel X X) [IsProbabilityMeasure μ] [IsMarkovKernel Q] (t : ℕ) :
    IsProbabilityMeasure (iterLeftMarkovOp μ Q t) := by
  rw [iterLeftMarkovOp]; infer_instance

/-- Duality between left and right Markov operators: `∫ f d(μ Q) = ∫ (Q f) dμ` for bounded
measurable `f` and finite `μ`. -/
theorem integral_leftMarkovOp [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Q : Kernel X X} [IsMarkovKernel Q] {f : X → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(leftMarkovOp μ Q) = ∫ x, rightMarkovOp Q f x ∂μ := by
  have hint : Integrable f ((Q ∘ₖ Kernel.const Unit μ) ()) := by
    rw [Measure.comp_eq_comp_const_apply.symm]
    exact .of_bound hf_meas.aestronglyMeasurable C (.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hf_bdd x)
  rw [leftMarkovOp, Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint,
    Kernel.const_apply]
  rfl

/-- Multi-step duality `∫ f d(μ Q^t) = ∫ (Q^t f) dμ` for bounded measurable `f` and finite `μ`. -/
theorem integral_iterLeftMarkovOp [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Q : Kernel X X} [IsMarkovKernel Q] {f : X → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) (t : ℕ) :
    ∫ x, f x ∂(iterLeftMarkovOp μ Q t) = ∫ x, rightMarkovOp (Q ^ t) f x ∂μ := by
  rw [iterLeftMarkovOp_def]
  exact integral_leftMarkovOp (Q := Q ^ t) hf_meas hf_bdd

/-- Equivalence between `ProbabilityTheory.IsStochasticallyMonotoneKernel Q` and the paper's
definition (`h ∈ ibℬ → Q h ∈ ibℬ`, `ocb2.tex:357`). -/
theorem isStochasticallyMonotoneKernel_iff_rightMarkovOp [MeasurableSpace X] [Preorder X]
    {Q : Kernel X X} [IsMarkovKernel Q] :
    IsStochasticallyMonotoneKernel Q ↔
      ∀ {h : X → ℝ}, IsIncreasingBoundedBorel h →
        IsIncreasingBoundedBorel (rightMarkovOp Q h) := by
  rw [isStochasticallyMonotoneKernel_iff]
  refine ⟨fun hQ h hh ↦ ?_, fun hQ x y hxy ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hh.bdd
    refine ⟨fun x y hxy ↦ ?_, (hh.measurable.stronglyMeasurable.integral_kernel).measurable,
      max 0 C, fun x ↦ ?_⟩
    · exact (stochDom_iff_forall_integral_le.mp (hQ hxy)) h hh
    · calc |rightMarkovOp Q h x|
          ≤ ∫ y, |h y| ∂(Q x) := by
            simpa [rightMarkovOp, Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := Q x) h
        _ ≤ ∫ _, max 0 C ∂(Q x) := integral_mono (hh.integrable (Q x)).norm
            (integrable_const _) fun y ↦ (hC y).trans (le_max_right 0 C)
        _ = max 0 C := by simp [probReal_univ]
  · refine stochDom_iff_forall_integral_le.mpr fun h hh ↦ ?_
    exact (hQ hh).monotone hxy

/-- Discrete-time `X`-valued `Markov-(Q, μ)` stochastic process on a filtered probability space
`(Ω, mΩ, P, ℱ)` (`ocb2.tex:370–377`). -/
def IsMarkovProcess {Ω X : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (Xproc : ℕ → Ω → X)
    (Q : Kernel X X) (μ : Measure X) : Prop :=
  IsProbabilityMeasure P ∧
  Adapted ℱ Xproc ∧
  HasLaw (Xproc 0) μ P ∧
  ∀ (t : ℕ) (h : X → ℝ), Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
    (P[fun ω ↦ h (Xproc (t + 1) ω) | ℱ t]) =ᵐ[P] fun ω ↦ rightMarkovOp Q h (Xproc t ω)

/-- Characterization of `IsMarkovProcess`. -/
theorem isMarkovProcess_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} {μ : Measure X} :
    IsMarkovProcess P ℱ Xproc Q μ ↔
      IsProbabilityMeasure P ∧
      Adapted ℱ Xproc ∧
      HasLaw (Xproc 0) μ P ∧
      ∀ (t : ℕ) (h : X → ℝ), Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
        (P[fun ω ↦ h (Xproc (t + 1) ω) | ℱ t]) =ᵐ[P] fun ω ↦ rightMarkovOp Q h (Xproc t ω) :=
  Iff.rfl

/-- Ambient probability-measure property of a `Markov-(Q, μ)` process. -/
theorem IsMarkovProcess.isProbabilityMeasure {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} {μ : Measure X} (h : IsMarkovProcess P ℱ Xproc Q μ) :
    IsProbabilityMeasure P := h.1

/-- Adaptedness of `Xproc` to `ℱ`. -/
theorem IsMarkovProcess.adapted {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} {μ : Measure X} (h : IsMarkovProcess P ℱ Xproc Q μ) :
    Adapted ℱ Xproc := h.2.1

/-- Ambient measurability of `Xproc t` for every `t : ℕ`. -/
theorem IsMarkovProcess.measurable {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} {μ : Measure X} (h : IsMarkovProcess P ℱ Xproc Q μ) (t : ℕ) :
    Measurable (Xproc t) :=
  (h.adapted t).mono (ℱ.le t) le_rfl

/-- Initial law `HasLaw (Xproc 0) μ P`. -/
theorem IsMarkovProcess.hasLaw_zero {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} {μ : Measure X} (h : IsMarkovProcess P ℱ Xproc Q μ) :
    HasLaw (Xproc 0) μ P := h.2.2.1

/-- One-step conditional expectation property (`ocb2.tex:375`). -/
theorem IsMarkovProcess.condExp_ae_eq {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} {μ : Measure X} (h : IsMarkovProcess P ℱ Xproc Q μ)
    (t : ℕ) {f : X → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (P[fun ω ↦ f (Xproc (t + 1) ω) | ℱ t]) =ᵐ[P] fun ω ↦ rightMarkovOp Q f (Xproc t ω) :=
  h.2.2.2 t f hf_meas hf_bdd

/-- Set-integral form of the one-step Markov property over any `A ∈ ℱ t`. -/
theorem IsMarkovProcess.setIntegral_succ_eq {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} {μ : Measure X} (h : IsMarkovProcess P ℱ Xproc Q μ)
    (t : ℕ) {f : X → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, f (Xproc (t + 1) ω) ∂P = ∫ ω in A, rightMarkovOp Q f (Xproc t ω) ∂P := by
  have := h.isProbabilityMeasure
  have hint : Integrable (fun ω ↦ f (Xproc (t + 1) ω)) P :=
    .of_bound (hf_meas.comp (h.measurable (t + 1))).aestronglyMeasurable C
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bdd (Xproc (t + 1) ω))
  rw [← setIntegral_condExp (ℱ.le t) hint hA]
  exact setIntegral_congr_ae (ℱ.le t A hA)
    ((h.condExp_ae_eq t hf_meas ⟨C, hf_bdd⟩).mono fun _ hω _ ↦ hω)

/-- Marginal distribution of `Xproc t` at any time `t : ℕ` equals `μ Q^t`. -/
theorem IsMarkovProcess.hasLaw {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} [IsMarkovKernel Q] {μ : Measure X}
    (h : IsMarkovProcess P ℱ Xproc Q μ) (t : ℕ) :
    HasLaw (Xproc t) (iterLeftMarkovOp μ Q t) P := by
  have := h.isProbabilityMeasure
  refine ⟨(h.measurable t).aemeasurable, ?_⟩
  induction t with
  | zero =>
    rw [iterLeftMarkovOp_zero]
    exact h.hasLaw_zero.map_eq
  | succ t ih =>
    rw [iterLeftMarkovOp_succ]
    ext B hB
    rw [Measure.map_apply (h.measurable (t + 1)) hB, leftMarkovOp,
      Measure.bind_apply hB Q.aemeasurable, ← ih]
    have hset := h.setIntegral_succ_eq t (f := B.indicator (1 : X → ℝ)) (C := 1)
      (measurable_const.indicator hB) (fun x ↦ by
        by_cases hx : x ∈ B <;> simp [hx]) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hset
    have h1 : ∫ ω, B.indicator (1 : X → ℝ) (Xproc (t + 1) ω) ∂P =
        P.real (Xproc (t + 1) ⁻¹' B) := by
      have heq : (fun ω ↦ B.indicator (1 : X → ℝ) (Xproc (t + 1) ω)) =
          (Xproc (t + 1) ⁻¹' B).indicator (1 : Ω → ℝ) := by
        ext ω
        by_cases hω : Xproc (t + 1) ω ∈ B <;> simp [hω]
      rw [heq, integral_indicator_one ((h.measurable (t + 1)) hB)]
    have h2 : ∫ ω, rightMarkovOp Q (B.indicator (1 : X → ℝ)) (Xproc t ω) ∂P =
        ∫ x, (Q x).real B ∂(P.map (Xproc t)) := by
      have hr : rightMarkovOp Q (B.indicator (1 : X → ℝ)) = fun x ↦ (Q x).real B := by
        ext x; rw [rightMarkovOp, integral_indicator_one hB]
      rw [hr]
      exact (integral_map (h.measurable t).aemeasurable
        (Q.measurable_coe hB).ennreal_toReal.aestronglyMeasurable).symm
    rw [h1, h2] at hset
    have hlhs : P (Xproc (t + 1) ⁻¹' B) =
        ENNReal.ofReal (P.real (Xproc (t + 1) ⁻¹' B)) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    have hrhs : ∫⁻ x, Q x B ∂(P.map (Xproc t)) =
        ENNReal.ofReal (∫ x, (Q x).real B ∂(P.map (Xproc t))) := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ measureReal_nonneg)
        (Q.measurable_coe hB).ennreal_toReal.aestronglyMeasurable]
      have hcongr : (∫⁻ x, ENNReal.ofReal ((Q x).real B) ∂(P.map (Xproc t))) =
          ∫⁻ x, Q x B ∂(P.map (Xproc t)) :=
        lintegral_congr fun x ↦ ENNReal.ofReal_toReal (measure_ne_top (Q x) B)
      rw [hcongr, ENNReal.ofReal_toReal]
      refine ne_of_lt ((lintegral_mono fun x ↦ (measure_mono (subset_univ B)).trans_eq
        (measure_univ (μ := Q x))).trans_lt ?_)
      simp
    rw [hlhs, hset, hrhs]

end Environment

/-! ### Section 2.2: Couplings, Partial Stochastic Dominance, and Maximal Couplings -/

section Couplings

variable {X : Type*}

/-- The set `𝒞(μ, ν)` of all couplings of `μ` and `ν` on `(X × X, ℬ ⊗ ℬ)` (`ocb2.tex:387`). -/
def couplingSet [MeasurableSpace X] (μ ν : Measure X) : Set (Measure (X × X)) :=
  {ρ : Measure (X × X) | TauCeti.IsCoupling ρ μ ν}

/-- Definitional unfolding of `couplingSet`. -/
theorem couplingSet_def [MeasurableSpace X] (μ ν : Measure X) :
    couplingSet μ ν = {ρ : Measure (X × X) | TauCeti.IsCoupling ρ μ ν} := rfl

/-- Membership characterization for `couplingSet`. -/
@[simp]
theorem mem_couplingSet_iff [MeasurableSpace X] {ρ : Measure (X × X)} {μ ν : Measure X} :
    ρ ∈ couplingSet μ ν ↔ TauCeti.IsCoupling ρ μ ν := Iff.rfl

/-- Partial stochastic dominance `α(μ, ν) = sup_{ρ ∈ 𝒞(μ, ν)} ρ(𝔾)` (`\eqref{eq:alo}`,
`ocb2.tex:390`), realized by `ProbabilityTheory.orderCouplingSup`. -/
def partialStochDom [MeasurableSpace X] [Preorder X] (μ ν : Measure X) : ℝ :=
  ProbabilityTheory.orderCouplingSup μ ν

/-- Identification of `partialStochDom` with `ProbabilityTheory.orderCouplingSup`. -/
theorem partialStochDom_eq_orderCouplingSup [MeasurableSpace X] [Preorder X] (μ ν : Measure X) :
    partialStochDom μ ν = ProbabilityTheory.orderCouplingSup μ ν := rfl

/-- Definitional unfolding of `partialStochDom` matching `\eqref{eq:alo}` (`ocb2.tex:390`). -/
theorem partialStochDom_def [MeasurableSpace X] [Preorder X] (μ ν : Measure X) :
    partialStochDom μ ν =
      ENNReal.toReal (⨆ (ρ : Measure (X × X)) (_ : TauCeti.IsCoupling ρ μ ν),
        ρ {p : X × X | p.1 ≤ p.2}) := by
  rw [partialStochDom, ProbabilityTheory.orderCouplingSup_def,
    ProbabilityTheory.ennrealOrderCouplingSup_def]

/-- Nonnegativity of `partialStochDom`. -/
theorem partialStochDom_nonneg [MeasurableSpace X] [Preorder X] (μ ν : Measure X) :
    0 ≤ partialStochDom μ ν :=
  ProbabilityTheory.orderCouplingSup_nonneg μ ν

/-- Upper bound `partialStochDom μ ν ≤ 1` on probability measures. -/
theorem partialStochDom_le_one [MeasurableSpace X] [Preorder X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] :
    partialStochDom μ ν ≤ 1 :=
  ProbabilityTheory.orderCouplingSup_le_one μ ν

/-- Lower bound `ρ.real (orderGraph X) ≤ partialStochDom μ ν` for any coupling `ρ` of `μ` and
`ν`. -/
theorem measureReal_orderGraph_le_partialStochDom [MeasurableSpace X] [Preorder X]
    {ρ : Measure (X × X)} {μ ν : Measure X} [IsProbabilityMeasure μ]
    (hρ : TauCeti.IsCoupling ρ μ ν) :
    ρ.real (orderGraph X) ≤ partialStochDom μ ν :=
  ProbabilityTheory.measureReal_le_orderCouplingSup hρ

/-- **Strassen's theorem** (`\eqref{eq:st}`, `ocb2.tex:401`): on a Polish preordered space with
closed order, `μ ⪯_s ν` implies `α(μ, ν) = 1`. -/
theorem partialStochDom_eq_one_of_stochDom [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [PartialOrder X] [OrderClosedTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] (hdom : stochDom μ ν) :
    partialStochDom μ ν = 1 :=
  hdom.orderCouplingSup_eq_one

/-- Full Strassen equivalence `α(μ, ν) = 1 ↔ μ ⪯_s ν` on Polish preordered spaces with closed
order. -/
theorem partialStochDom_eq_one_iff_stochDom [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [PartialOrder X] [OrderClosedTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] :
    partialStochDom μ ν = 1 ↔ stochDom μ ν :=
  ProbabilityTheory.orderCouplingSup_eq_one_iff_isStochasticallyDominated

/-- A stochastic kernel `hatQ` on `(X × X, ℬ ⊗ ℬ)` is a **Markov coupling** of `Q` if
`hatQ (x, x')` is a coupling of `Q x` and `Q x'` for every `(x, x') : X × X` (`ocb2.tex:410`). -/
def IsMarkovCoupling [MeasurableSpace X] (Q : Kernel X X) (hatQ : Kernel (X × X) (X × X)) : Prop :=
  IsMarkovKernel hatQ ∧ ∀ p : X × X, TauCeti.IsCoupling (hatQ p) (Q p.1) (Q p.2)

/-- Definitional unfolding of `IsMarkovCoupling`. -/
theorem isMarkovCoupling_def [MeasurableSpace X] (Q : Kernel X X)
    (hatQ : Kernel (X × X) (X × X)) :
    IsMarkovCoupling Q hatQ =
      (IsMarkovKernel hatQ ∧ ∀ p : X × X, TauCeti.IsCoupling (hatQ p) (Q p.1) (Q p.2)) := rfl

/-- Characterization of `IsMarkovCoupling`. -/
@[simp]
theorem isMarkovCoupling_iff [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} :
    IsMarkovCoupling Q hatQ ↔
      IsMarkovKernel hatQ ∧ ∀ p : X × X, TauCeti.IsCoupling (hatQ p) (Q p.1) (Q p.2) := Iff.rfl

/-- `IsMarkovKernel` component of `IsMarkovCoupling`. -/
theorem IsMarkovCoupling.isMarkovKernel [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} (h : IsMarkovCoupling Q hatQ) :
    IsMarkovKernel hatQ := h.1

/-- Fibrewise coupling component of `IsMarkovCoupling`. -/
theorem IsMarkovCoupling.isCoupling [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} (h : IsMarkovCoupling Q hatQ) (p : X × X) :
    TauCeti.IsCoupling (hatQ p) (Q p.1) (Q p.2) := h.2 p

/-- First marginal of `(γ hatQ^t)` equals `(γ.fst Q^t)` for any Markov coupling `hatQ` of `Q`. -/
theorem IsMarkovCoupling.fst_iterLeftMarkovOp [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} (h : IsMarkovCoupling Q hatQ)
    (γ : Measure (X × X)) (t : ℕ) :
    (iterLeftMarkovOp γ hatQ t).fst = iterLeftMarkovOp γ.fst Q t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterLeftMarkovOp_succ, iterLeftMarkovOp_succ, ← ih]
    ext A hA
    rw [Measure.fst_apply hA, leftMarkovOp,
      Measure.bind_apply (measurable_fst hA) hatQ.aemeasurable,
      leftMarkovOp, Measure.bind_apply hA Q.aemeasurable, Measure.fst,
      lintegral_map (Q.measurable_coe hA) measurable_fst]
    refine lintegral_congr fun p ↦ ?_
    rw [← Measure.fst_apply hA, (h.isCoupling p).fst_eq]

/-- Second marginal of `(γ hatQ^t)` equals `(γ.snd Q^t)` for any Markov coupling `hatQ` of `Q`. -/
theorem IsMarkovCoupling.snd_iterLeftMarkovOp [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} (h : IsMarkovCoupling Q hatQ)
    (γ : Measure (X × X)) (t : ℕ) :
    (iterLeftMarkovOp γ hatQ t).snd = iterLeftMarkovOp γ.snd Q t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterLeftMarkovOp_succ, iterLeftMarkovOp_succ, ← ih]
    ext A hA
    rw [Measure.snd_apply hA, leftMarkovOp,
      Measure.bind_apply (measurable_snd hA) hatQ.aemeasurable,
      leftMarkovOp, Measure.bind_apply hA Q.aemeasurable, Measure.snd,
      lintegral_map (Q.measurable_coe hA) measurable_snd]
    refine lintegral_congr fun p ↦ ?_
    rw [← Measure.snd_apply hA, (h.isCoupling p).snd_eq]

/-- A Markov coupling `hatQ` of `Q` is a **`≤`-maximal Markov coupling** if
`hatQ((x, x'), 𝔾) = α(Q_x, Q_{x'})` for all `(x, x') ∈ X × X` (`\eqref{eq:hq}`,
`ocb2.tex:415`). -/
def IsMaximalOrderMarkovCoupling [MeasurableSpace X] [Preorder X] (Q : Kernel X X)
    (hatQ : Kernel (X × X) (X × X)) : Prop :=
  IsMarkovCoupling Q hatQ ∧
    ∀ p : X × X, (hatQ p).real (orderGraph X) = partialStochDom (Q p.1) (Q p.2)

/-- Definitional unfolding of `IsMaximalOrderMarkovCoupling`. -/
theorem isMaximalOrderMarkovCoupling_def [MeasurableSpace X] [Preorder X] (Q : Kernel X X)
    (hatQ : Kernel (X × X) (X × X)) :
    IsMaximalOrderMarkovCoupling Q hatQ =
      (IsMarkovCoupling Q hatQ ∧
        ∀ p : X × X, (hatQ p).real (orderGraph X) = partialStochDom (Q p.1) (Q p.2)) := rfl

/-- Characterization of `IsMaximalOrderMarkovCoupling`. -/
@[simp]
theorem isMaximalOrderMarkovCoupling_iff [MeasurableSpace X] [Preorder X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} :
    IsMaximalOrderMarkovCoupling Q hatQ ↔
      IsMarkovCoupling Q hatQ ∧
        ∀ p : X × X, (hatQ p).real (orderGraph X) = partialStochDom (Q p.1) (Q p.2) := Iff.rfl

/-- Underlying `IsMarkovCoupling` of a `≤`-maximal Markov coupling. -/
theorem IsMaximalOrderMarkovCoupling.isMarkovCoupling [MeasurableSpace X] [Preorder X]
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)}
    (h : IsMaximalOrderMarkovCoupling Q hatQ) :
    IsMarkovCoupling Q hatQ := h.1

/-- `hatQ((x, x'), 𝔾) = α(Q_x, Q_{x'})` (`\eqref{eq:hq}`). -/
theorem IsMaximalOrderMarkovCoupling.measureReal_orderGraph_eq [MeasurableSpace X] [Preorder X]
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)}
    (h : IsMaximalOrderMarkovCoupling Q hatQ) (p : X × X) :
    (hatQ p).real (orderGraph X) = partialStochDom (Q p.1) (Q p.2) := h.2 p

/-- Fibrewise `ProbabilityTheory.IsMaximalOrderCoupling` property of a `≤`-maximal Markov
coupling when `Q` is a Markov kernel. -/
theorem IsMaximalOrderMarkovCoupling.isMaximalOrderCoupling [MeasurableSpace X] [Preorder X]
    {Q : Kernel X X} [IsMarkovKernel Q] {hatQ : Kernel (X × X) (X × X)}
    (h : IsMaximalOrderMarkovCoupling Q hatQ) (p : X × X) :
    ProbabilityTheory.IsMaximalOrderCoupling (hatQ p) (Q p.1) (Q p.2) := by
  have := h.isMarkovCoupling.isMarkovKernel
  refine ProbabilityTheory.isMaximalOrderCoupling_iff.mpr ⟨h.isMarkovCoupling.isCoupling p, ?_⟩
  have hreal := h.measureReal_orderGraph_eq p
  rw [partialStochDom, ProbabilityTheory.orderCouplingSup_def, measureReal_def,
    orderGraph_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ProbabilityTheory.ennrealOrderCouplingSup_ne_top _ _)).mp hreal

end Couplings

end Papers.arxiv_2409_19874
