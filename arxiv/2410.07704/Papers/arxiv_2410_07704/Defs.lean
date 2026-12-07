module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sucker, Peter Ochs, "A
   Generalization Result for Convergence in Learning-to-Optimize", arXiv:2410.07704 (v2),
   https://arxiv.org/abs/2410.07704v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.MeasureTheory.Constructions.ClosedGraphMeasurability
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Probability.PacBayes.Catoni
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Shared Definitions for Generalization of Convergence in Learning-to-Optimize

Canonical definitions and API lemmas corresponding to Sections 5–7 and Appendix A of
Michael Sucker and Peter Ochs, *"A Generalization Result for Convergence in
Learning-to-Optimize"* (`arXiv:2410.07704v2`).

## Main declarations

* `Papers.arxiv_2410_07704.IsPolishProbSpace`,
  `Papers.arxiv_2410_07704.absContProbMeasures`,
  `Papers.arxiv_2410_07704.iterState`, `Papers.arxiv_2410_07704.IsAlgorithmMeasurable`,
  `Papers.arxiv_2410_07704.randSeqMeasure`, `Papers.arxiv_2410_07704.trajGivenHPMeasure`,
  `Papers.arxiv_2410_07704.jointParamTrajGivenHMeasure`,
  `Papers.arxiv_2410_07704.dataMeasure`: Polish probability space assumption, absolutely
  continuous posterior probability measures, parametric algorithmic update iterations,
  measurability assumption, and conditional/data probability laws on canonical product measures.
* `Papers.arxiv_2410_07704.toERealFun`, `Papers.arxiv_2410_07704.effDom`,
  `Papers.arxiv_2410_07704.IsProperFun`, `Papers.arxiv_2410_07704.outerLimit`,
  `Papers.arxiv_2410_07704.IsMeasurableSetValued`,
  `Papers.arxiv_2410_07704.regularSubdiff`,
  `Papers.arxiv_2410_07704.limitingSubdiff`, `Papers.arxiv_2410_07704.IsCriticalPoint`,
  `Papers.arxiv_2410_07704.partialSubdiff`, `Papers.arxiv_2410_07704.HasPaperKLAt`,
  `Papers.arxiv_2410_07704.IsPaperKLFunction`, `Papers.arxiv_2410_07704.IsNonsmoothLoss`:
  extended-real properness, set-valued outer limits and measurability, regular and limiting
  subdifferentials on `EuclideanSpace ℝ (Fin d)`, critical points, Kurdyka–Łojasiewicz property
  (Appendix A), and nonsmooth parametric loss assumptions.
* `Papers.arxiv_2410_07704.setCrit`, `Papers.arxiv_2410_07704.critSection`,
  `Papers.arxiv_2410_07704.setConvOf`, `Papers.arxiv_2410_07704.setConv`,
  `Papers.arxiv_2410_07704.setDesc`, `Papers.arxiv_2410_07704.extendSubdiffSel`,
  `Papers.arxiv_2410_07704.setErr`, `Papers.arxiv_2410_07704.setBoundTilde`,
  `Papers.arxiv_2410_07704.setBound`, `Papers.arxiv_2410_07704.setGood`: parametric critical,
  convergent, sufficient-descent, relative-error, and bounded trajectory sets.

## Source correspondence

* `sections/notation.tex`:
  - `outerLimit`, `absContProbMeasures`.
* `sections/prelim.tex`:
  - Eq. `\eqref{eq:markov_process}`: `iterState`.
  - Assumption 6.1: `IsPolishProbSpace`.
  - Assumption 6.2: `IsAlgorithmMeasurable`.
  - Definition 6.4 (`sections/prelim.tex:L46-48`): `IsCriticalPoint`.
  - Assumption 6.7: `IsNonsmoothLoss`.
* `sections/theory.tex`:
  - `setCrit`, `critSection`, `setConv`, `setDesc`, `setErr`, `setBoundTilde`, `setBound`,
    `setGood`.
* `sections/appendix.tex`:
  - Appendix A: `effDom`, `IsProperFun`, `outerLimit`,
    `regularSubdiff`, `limitingSubdiff`, `HasPaperKLAt`, `IsPaperKLFunction`.
  - Definition 14.1 (`sections/appendix.tex:L212-214`): `IsMeasurableSetValued`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_07704

/-! ### 1. Parametric Trajectory Iteration and Probability Laws -/

section TrajectorySetup

/-- Iterative algorithmic trajectory `z^{(t+1)} = A(h, p, z^{(t)}, r^{(t+1)})` starting from
`z^{(0)} = z₀` (`prelim.tex`, Eq. (1)). -/
def iterState {H P Z R : Type*}
    (algo : H → P → Z → R → Z) (h : H) (p : P) (z₀ : Z) (r : ℕ → R) : ℕ → Z
  | 0 => z₀
  | t + 1 => algo h p (iterState algo h p z₀ r t) (r (t + 1))

/-- Definitional recursion for `iterState`. -/
theorem iterState_def {H P Z R : Type*} (algo : H → P → Z → R → Z) :
    iterState algo = fun h p z₀ r t ↦ Nat.rec z₀
      (fun k z ↦ algo h p z (r (k + 1))) t := by
  ext h p z₀ r t
  induction t with
  | zero => rfl
  | succ k ih => simp only [iterState, ih]

@[simp] theorem iterState_zero {H P Z R : Type*}
    (algo : H → P → Z → R → Z) (h : H) (p : P) (z₀ : Z) (r : ℕ → R) :
    iterState algo h p z₀ r 0 = z₀ := by rfl

@[simp] theorem iterState_succ {H P Z R : Type*}
    (algo : H → P → Z → R → Z) (h : H) (p : P) (z₀ : Z) (r : ℕ → R) (t : ℕ) :
    iterState algo h p z₀ r (t + 1) =
      algo h p (iterState algo h p z₀ r t) (r (t + 1)) := by rfl

/-- Polish probability space predicate (`Assumption 6.1`,
`sections/prelim.tex:L14-16`): a Polish topological space endowed with its Borel `σ`-algebra
and a probability measure `μ`. -/
def IsPolishProbSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  PolishSpace X ∧ BorelSpace X ∧ IsProbabilityMeasure μ

theorem isPolishProbSpace_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    IsPolishProbSpace μ = (PolishSpace X ∧ BorelSpace X ∧ IsProbabilityMeasure μ) := by rfl

@[simp] theorem isPolishProbSpace_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} :
    IsPolishProbSpace μ ↔ PolishSpace X ∧ BorelSpace X ∧ IsProbabilityMeasure μ := by rfl

theorem IsPolishProbSpace.polishSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (h : IsPolishProbSpace μ) : PolishSpace X := h.1

theorem IsPolishProbSpace.borelSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (h : IsPolishProbSpace μ) : BorelSpace X := h.2.1

theorem IsPolishProbSpace.isProbabilityMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (h : IsPolishProbSpace μ) :
    IsProbabilityMeasure μ := h.2.2

/-- Constructor for `IsPolishProbSpace` from ambient Polish, Borel, and probability instances. -/
theorem IsPolishProbSpace.of_instances {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsPolishProbSpace μ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Under `IsPolishProbSpace μ`, the countable trajectory space `ℕ → X` is a Polish space whose
product `σ`-algebra coincides with its Borel `σ`-algebra (`sections/prelim.tex:L17-19`). -/
theorem IsPolishProbSpace.polish_and_borel_trajSpace {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (h : IsPolishProbSpace μ) :
    PolishSpace (ℕ → X) ∧ BorelSpace (ℕ → X) := by
  have _ : PolishSpace X := h.polishSpace
  have _ : BorelSpace X := h.borelSpace
  exact ⟨inferInstance, inferInstance⟩

/-- Set `M_1(μ)` of all probability measures on `X` that are absolutely continuous with respect
to a reference measure `μ` (`sections/notation.tex:L7`). -/
def absContProbMeasures {X : Type*} [MeasurableSpace X] (μ : Measure X) : Set (Measure X) :=
  {ν | ν ≪ μ ∧ IsProbabilityMeasure ν}

theorem absContProbMeasures_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    absContProbMeasures μ = {ν | ν ≪ μ ∧ IsProbabilityMeasure ν} := by rfl

@[simp] theorem mem_absContProbMeasures_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} :
    ν ∈ absContProbMeasures μ ↔ ν ≪ μ ∧ IsProbabilityMeasure ν := by rfl

theorem self_mem_absContProbMeasures {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    μ ∈ absContProbMeasures μ :=
  ⟨Measure.AbsolutelyContinuous.rfl, inferInstance⟩

/-- Joint measurability assumption (`Assumption 6.2`,
`sections/prelim.tex:L21-23`) on the extended-valued loss `ℓ : Z × P → [0, ∞]` and algorithmic
update `algo : H → P → Z → R → Z`. -/
def IsAlgorithmMeasurable {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (ℓ : Z × P → ℝ≥0∞) (algo : H → P → Z → R → Z) : Prop :=
  Measurable ℓ ∧ Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- Introduction rule for `IsAlgorithmMeasurable`. -/
theorem IsAlgorithmMeasurable.mk {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {ℓ : Z × P → ℝ≥0∞} {algo : H → P → Z → R → Z}
    (hℓ : Measurable ℓ)
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    IsAlgorithmMeasurable ℓ algo :=
  ⟨hℓ, halgo⟩

/-- Definitional unfolding of `IsAlgorithmMeasurable`. -/
theorem isAlgorithmMeasurable_def {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (ℓ : Z × P → ℝ≥0∞) (algo : H → P → Z → R → Z) :
    IsAlgorithmMeasurable ℓ algo =
      (Measurable ℓ ∧
        Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2)) := by rfl

@[simp] theorem isAlgorithmMeasurable_iff {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {ℓ : Z × P → ℝ≥0∞} {algo : H → P → Z → R → Z} :
    IsAlgorithmMeasurable ℓ algo ↔
      Measurable ℓ ∧
        Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2) := by rfl

theorem IsAlgorithmMeasurable.measurable_loss {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {ℓ : Z × P → ℝ≥0∞} {algo : H → P → Z → R → Z}
    (h : IsAlgorithmMeasurable ℓ algo) : Measurable ℓ := h.1

theorem IsAlgorithmMeasurable.measurable_algo {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {ℓ : Z × P → ℝ≥0∞} {algo : H → P → Z → R → Z}
    (h : IsAlgorithmMeasurable ℓ algo) :
    Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2) := h.2

/-- Joint measurability of the full trajectory map `(h, p, z₀, r) ↦ iterState algo h p z₀ r`. -/
theorem measurable_iterState {H P Z R : Type*}
    [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    {algo : H → P → Z → R → Z}
    (halgo : Measurable (fun x : H × P × Z × R ↦ algo x.1 x.2.1 x.2.2.1 x.2.2.2)) :
    Measurable (fun x : H × P × Z × (ℕ → R) ↦
      iterState algo x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [measurable_pi_iff]
  intro t
  induction t with
  | zero =>
    simp only [iterState_zero]
    exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  | succ k ih =>
    have hcomp :
        (fun x : H × P × Z × (ℕ → R) ↦
          iterState algo x.1 x.2.1 x.2.2.1 x.2.2.2 (k + 1)) =
        (fun y : H × P × Z × R ↦ algo y.1 y.2.1 y.2.2.1 y.2.2.2) ∘
          (fun x : H × P × Z × (ℕ → R) ↦
            (x.1, x.2.1, iterState algo x.1 x.2.1 x.2.2.1 x.2.2.2 k, x.2.2.2 (k + 1))) :=
      rfl
    rw [hcomp]
    refine halgo.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (ih.prodMk ((measurable_pi_apply (k + 1)).comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))))

/-- Infinite i.i.d. product measure on algorithmic randomization sequences `ℕ → R`. -/
def randSeqMeasure {R : Type*} [MeasurableSpace R] (P_R : Measure R) : Measure (ℕ → R) :=
  Measure.infinitePi fun _ : ℕ ↦ P_R

theorem randSeqMeasure_def {R : Type*} [MeasurableSpace R] (P_R : Measure R) :
    randSeqMeasure P_R = Measure.infinitePi fun _ : ℕ ↦ P_R := by rfl

lemma isProbabilityMeasure_randSeqMeasure {R : Type*} [MeasurableSpace R]
    (P_R : Measure R) [IsProbabilityMeasure P_R] :
    IsProbabilityMeasure (randSeqMeasure P_R) := by
  dsimp [randSeqMeasure]
  infer_instance

/-- Conditional distribution `P_{ξ | H=h, P=p}` of trajectories generated from `(P_I, P_R)`. -/
def trajGivenHPMeasure {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    (h : H) (p : P) : Measure (ℕ → Z) :=
  (P_I.prod (randSeqMeasure P_R)).map (fun zr ↦ iterState algo h p zr.1 zr.2)

theorem trajGivenHPMeasure_def {H P Z R : Type*}
    [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_R : Measure R)
    (h : H) (p : P) :
    trajGivenHPMeasure algo P_I P_R h p =
      (P_I.prod (randSeqMeasure P_R)).map (fun zr ↦ iterState algo h p zr.1 zr.2) := by rfl

/-- Conditional joint distribution `P_{(P, ξ) | H=h}` of problem parameters and trajectories. -/
def jointParamTrajGivenHMeasure {H P Z R : Type*}
    [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    (h : H) : Measure (P × (ℕ → Z)) :=
  (P_P.prod (P_I.prod (randSeqMeasure P_R))).map
    (fun pzr ↦ (pzr.1, iterState algo h pzr.1 pzr.2.1 pzr.2.2))

theorem jointParamTrajGivenHMeasure_def {H P Z R : Type*}
    [MeasurableSpace P] [MeasurableSpace Z] [MeasurableSpace R]
    (algo : H → P → Z → R → Z) (P_I : Measure Z) (P_P : Measure P) (P_R : Measure R)
    (h : H) :
    jointParamTrajGivenHMeasure algo P_I P_P P_R h =
      (P_P.prod (P_I.prod (randSeqMeasure P_R))).map
        (fun pzr ↦ (pzr.1, iterState algo h pzr.1 pzr.2.1 pzr.2.2)) := by rfl

/-- I.i.d. sample measure `P_S = P_P^{\otimes N}` on datasets `S : Fin N → P`. -/
def dataMeasure {P : Type*} [MeasurableSpace P] (P_P : Measure P) (N : ℕ) :
    Measure (Fin N → P) :=
  Measure.pi fun _ : Fin N ↦ P_P

theorem dataMeasure_def {P : Type*} [MeasurableSpace P] (P_P : Measure P) (N : ℕ) :
    dataMeasure P_P N = Measure.pi fun _ : Fin N ↦ P_P := by rfl

end TrajectorySetup

/-! ### 2. Extended-Real Calculus, Subdifferentials, KL Property, and Loss Assumptions -/

section VariationalDefs

/-- Coerce an extended nonnegative loss `f : X → ℝ≥0∞` to `EReal`. -/
def toERealFun {X : Type*} (f : X → ℝ≥0∞) (x : X) : EReal :=
  (f x : EReal)

theorem toERealFun_def {X : Type*} (f : X → ℝ≥0∞) :
    toERealFun f = fun x ↦ (f x : EReal) := by rfl

@[simp] theorem toERealFun_apply {X : Type*} (f : X → ℝ≥0∞) (x : X) :
    toERealFun f x = (f x : EReal) := by rfl

theorem toERealFun_ne_bot {X : Type*} (f : X → ℝ≥0∞) (x : X) :
    toERealFun f x ≠ ⊥ := EReal.coe_ennreal_ne_bot _

theorem toERealFun_nonneg {X : Type*} (f : X → ℝ≥0∞) (x : X) :
    (0 : EReal) ≤ toERealFun f x := EReal.coe_ennreal_nonneg _

theorem toERealFun_lt_top_iff {X : Type*} (f : X → ℝ≥0∞) (x : X) :
    toERealFun f x < ⊤ ↔ f x ≠ ⊤ := by
  rw [toERealFun_apply, ← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff,
    lt_top_iff_ne_top]

theorem toReal_toERealFun {X : Type*} (f : X → ℝ≥0∞) (x : X) :
    (toERealFun f x).toReal = (f x).toReal := EReal.toReal_coe_ennreal

/-- Effective domain `dom f = {x | f x < +∞}` (`appendix.tex`, line 5). -/
def effDom {X : Type*} (f : X → EReal) : Set X :=
  {x | f x < ⊤}

theorem effDom_def {X : Type*} (f : X → EReal) : effDom f = {x | f x < ⊤} := by rfl

@[simp] theorem mem_effDom_iff {X : Type*} {f : X → EReal} {x : X} :
    x ∈ effDom f ↔ f x < ⊤ := by rfl

/-- Proper extended-real function (`appendix.tex`, line 3): finite above at least at one point and
never equal to `-∞`. -/
def IsProperFun {X : Type*} (f : X → EReal) : Prop :=
  (∃ x : X, f x < ⊤) ∧ ∀ x : X, (⊥ : EReal) < f x

theorem isProperFun_def {X : Type*} (f : X → EReal) :
    IsProperFun f = ((∃ x : X, f x < ⊤) ∧ ∀ x : X, (⊥ : EReal) < f x) := by rfl

@[simp] theorem isProperFun_iff {X : Type*} {f : X → EReal} :
    IsProperFun f ↔ (∃ x : X, f x < ⊤) ∧ ∀ x : X, (⊥ : EReal) < f x := by rfl

theorem IsProperFun.ne_bot {X : Type*} {f : X → EReal} (hf : IsProperFun f) (x : X) :
    f x ≠ ⊥ := (hf.2 x).ne'

theorem IsProperFun.exists_ne_top {X : Type*} {f : X → EReal} (hf : IsProperFun f) :
    ∃ x : X, f x ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hf.1
  exact ⟨x, hx.ne⟩

/-- Lower semicontinuity passes identically from `ℝ≥0∞` to `EReal`. -/
theorem lowerSemicontinuous_toERealFun_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞} :
    LowerSemicontinuous (toERealFun f) ↔ LowerSemicontinuous f := by
  simp only [lowerSemicontinuous_iff_isClosed_preimage]
  constructor
  · intro h y
    have hpre : f ⁻¹' Set.Iic y = toERealFun f ⁻¹' Set.Iic (y : EReal) := by
      ext x
      simp [toERealFun_apply, EReal.coe_ennreal_le_coe_ennreal_iff]
    rw [hpre]
    exact h (y : EReal)
  · intro h a
    cases a using EReal.rec with
    | bot =>
      have hpre : toERealFun f ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
        ext x
        simp
      rw [hpre]
      exact isClosed_empty
    | top =>
      have hpre : toERealFun f ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by
        ext x
        simp
      rw [hpre]
      exact isClosed_univ
    | coe r =>
      by_cases hr : 0 ≤ r
      · lift r to ℝ≥0 using hr
        have hpre : toERealFun f ⁻¹' Set.Iic ((r : ℝ) : EReal) = f ⁻¹' Set.Iic (r : ℝ≥0∞) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, toERealFun_apply]
          have hcast : ((r : ℝ) : EReal) = ((r : ℝ≥0∞) : EReal) := by rfl
          rw [hcast, EReal.coe_ennreal_le_coe_ennreal_iff]
        rw [hpre]
        exact h (r : ℝ≥0∞)
      · have hpre : toERealFun f ⁻¹' Set.Iic (r : EReal) = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_of_not_ge hr)) (toERealFun_nonneg f x)
        rw [hpre]
        exact isClosed_empty

/-- Sequential outer limit `\limsup_{x → xBar} T(x)` of a set-valued mapping `T : X → Set Y`
(`sections/notation.tex:L5`, `sections/appendix.tex:L15-18`). -/
def outerLimit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : X → Set Y) (xBar : X) : Set Y :=
  {y | ∃ (xs : ℕ → X) (ys : ℕ → Y),
    Tendsto xs atTop (𝓝 xBar) ∧ Tendsto ys atTop (𝓝 y) ∧ ∀ t, ys t ∈ T (xs t)}

theorem outerLimit_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : X → Set Y) (xBar : X) :
    outerLimit T xBar =
      {y | ∃ (xs : ℕ → X) (ys : ℕ → Y),
        Tendsto xs atTop (𝓝 xBar) ∧ Tendsto ys atTop (𝓝 y) ∧ ∀ t, ys t ∈ T (xs t)} := by rfl

@[simp] theorem mem_outerLimit_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X → Set Y} {xBar : X} {y : Y} :
    y ∈ outerLimit T xBar ↔
      ∃ (xs : ℕ → X) (ys : ℕ → Y),
        Tendsto xs atTop (𝓝 xBar) ∧ Tendsto ys atTop (𝓝 y) ∧ ∀ t, ys t ∈ T (xs t) := by rfl

/-- Exact equivalence between `Dynamics.IsOuterSemicontinuousOn T Set.univ` and the paper's
pointwise outer-limit inclusion `\limsup_{x → xBar} T(x) ⊆ T(xBar)`
(`sections/appendix.tex:L19-22`). -/
theorem isOuterSemicontinuousOn_univ_iff_outerLimit_subset {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T : X → Set Y} :
    Dynamics.IsOuterSemicontinuousOn T Set.univ ↔ ∀ xBar : X, outerLimit T xBar ⊆ T xBar := by
  simp only [Dynamics.isOuterSemicontinuousOn_iff, Set.mem_univ, forall_true_left,
    Dynamics.isOuterSemicontinuousWithinAt_univ_iff, Dynamics.isOuterSemicontinuousAt_iff,
    Set.subset_def, mem_outerLimit_iff]
  constructor
  · intro h xBar y ⟨xs, ys, hxs, hys, hmem⟩
    exact h xBar hxs hmem hys
  · intro h xBar xs ys y hxs hmem hys
    exact h xBar y ⟨xs, ys, hxs, hys, hmem⟩

/-- Set-valued measurability (`Definition 14.1`, `sections/appendix.tex:L212-214`): for every open
set `O ⊆ Y`, the lower inverse `T⁻¹(O) = {x | (T x ∩ O).Nonempty}` is measurable in `X`. -/
def IsMeasurableSetValued {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (T : X → Set Y) : Prop :=
  ∀ O : Set Y, IsOpen O → MeasurableSet (SetValuedMap.preimage T O)

theorem isMeasurableSetValued_def {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (T : X → Set Y) :
    IsMeasurableSetValued T =
      (∀ O : Set Y, IsOpen O → MeasurableSet (SetValuedMap.preimage T O)) := by rfl

@[simp] theorem isMeasurableSetValued_iff {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {T : X → Set Y} :
    IsMeasurableSetValued T ↔
      ∀ O : Set Y, IsOpen O → MeasurableSet (SetValuedMap.preimage T O) := by rfl

/-- `IsMeasurableSetValued` coincides identically with `MeasureTheory.IsEffrosMeasurable`. -/
theorem isMeasurableSetValued_iff_isEffrosMeasurable {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] {T : X → Set Y} :
    IsMeasurableSetValued T ↔ MeasureTheory.IsEffrosMeasurable T := by rfl

/-- If `T` is measurable in the sense of Definition 14.1 (`sections/appendix.tex:L212-214`), then
its effective domain `dom T` is measurable. -/
theorem IsMeasurableSetValued.measurableSet_dom {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] {T : X → Set Y}
    (hT : IsMeasurableSetValued T) :
    MeasurableSet (SetValuedMap.dom T) :=
  (isMeasurableSetValued_iff_isEffrosMeasurable.mp hT).measurableSet_dom

/-- Regular (Fréchet) subdifferential `\hat{\partial} f(x) ⊆ ℝ^d` (`Definition 10.1`, part (i),
`sections/appendix.tex:L23-30`), identified canonically via `InnerProductSpace.toDual` with
`VariationalAnalysis.frechetSubdiff`. -/
def regularSubdiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
    VariationalAnalysis.frechetSubdiff f x}

theorem regularSubdiff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    regularSubdiff f x = {v | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
      VariationalAnalysis.frechetSubdiff f x} := by rfl

@[simp] theorem mem_regularSubdiff_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal}
    {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ regularSubdiff f x ↔ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
      VariationalAnalysis.frechetSubdiff f x := by rfl

/-- Limiting subdifferential `\partial f(x) ⊆ ℝ^d` (`Definition 10.1`, part (ii),
`sections/appendix.tex:L31-34`), identified canonically via `InnerProductSpace.toDual` with
`VariationalAnalysis.limitingSubdiff`. -/
def limitingSubdiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
    VariationalAnalysis.limitingSubdiff f x}

theorem limitingSubdiff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    limitingSubdiff f x = {v | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
      VariationalAnalysis.limitingSubdiff f x} := by rfl

@[simp] theorem mem_limitingSubdiff_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal}
    {x v : EuclideanSpace ℝ (Fin d)} :
    v ∈ limitingSubdiff f x ↔ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v ∈
      VariationalAnalysis.limitingSubdiff f x := by rfl

/-- Critical points of `f : EuclideanSpace ℝ (Fin d) → EReal` (`Definition 6.4`,
`sections/prelim.tex:L46-48`): `0 ∈ \partial f(x)`. -/
def IsCriticalPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin d)) ∈ limitingSubdiff f x

theorem isCriticalPoint_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsCriticalPoint f x = ((0 : EuclideanSpace ℝ (Fin d)) ∈ limitingSubdiff f x) := by rfl

@[simp] theorem isCriticalPoint_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsCriticalPoint f x ↔ (0 : EuclideanSpace ℝ (Fin d)) ∈ limitingSubdiff f x := by rfl

/-- Partial limiting subdifferential `\partial_1 \ell(z, p)` with respect to the optimization
variable `z` (`notation.tex`, L5). -/
def partialSubdiff {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (zp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  limitingSubdiff (fun z ↦ (ℓ (z, zp.2) : EReal)) zp.1

theorem partialSubdiff_def {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (zp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q)) :
    partialSubdiff ℓ zp = limitingSubdiff (fun z ↦ (ℓ (z, zp.2) : EReal)) zp.1 := by rfl

@[simp] theorem mem_partialSubdiff_iff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {zp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q)}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ partialSubdiff ℓ zp ↔
      v ∈ limitingSubdiff (fun z ↦ (ℓ (z, zp.2) : EReal)) zp.1 := by rfl

/-- Kurdyka–Łojasiewicz property at `x₀ ∈ dom \partial f` (`Definition 10.2`, part (a),
`sections/appendix.tex:L37-48`): there exist `η ∈ (0, +∞]`, neighborhood `U ∈ 𝓝 x₀`, and
continuous concave `φ : [0, η) → [0, ∞)` with `φ(0) = 0`, `φ ∈ C¹(0, η)`, `φ' > 0` on `(0, η)`,
and `φ'(f(x) - f(x₀)) * dist(0, \partial f(x)) ≥ 1` on `U ∩ {f(x₀) < f < f(x₀) + η}` whenever
`\partial f(x) ≠ ∅`. -/
def HasPaperKLAt {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  x₀ ∈ SetValuedMap.dom (limitingSubdiff f) ∧
    ∃ (η : WithTop ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) (φ : ℝ → ℝ),
      (0 : WithTop ℝ) < η ∧ U ∈ 𝓝 x₀ ∧
        (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < η → 0 ≤ φ s) ∧
        φ 0 = 0 ∧
        ContinuousOn φ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < η} ∧
        ConcaveOn ℝ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < η} φ ∧
        ContDiffOn ℝ 1 φ {s : ℝ | 0 < s ∧ (s : WithTop ℝ) < η} ∧
        (∀ s : ℝ, 0 < s → (s : WithTop ℝ) < η → 0 < deriv φ s) ∧
        ∀ x ∈ U, f x ≠ ⊤ → (f x₀).toReal < (f x).toReal →
          (((f x).toReal - (f x₀).toReal : ℝ) : WithTop ℝ) < η →
          (limitingSubdiff f x).Nonempty →
          1 ≤ deriv φ ((f x).toReal - (f x₀).toReal) *
            Metric.infDist 0 (limitingSubdiff f x)

theorem hasPaperKLAt_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasPaperKLAt f x₀ =
      (x₀ ∈ SetValuedMap.dom (limitingSubdiff f) ∧
        ∃ (η : WithTop ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) (φ : ℝ → ℝ),
          (0 : WithTop ℝ) < η ∧ U ∈ 𝓝 x₀ ∧
            (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < η → 0 ≤ φ s) ∧
            φ 0 = 0 ∧
            ContinuousOn φ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < η} ∧
            ConcaveOn ℝ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < η} φ ∧
            ContDiffOn ℝ 1 φ {s : ℝ | 0 < s ∧ (s : WithTop ℝ) < η} ∧
            (∀ s : ℝ, 0 < s → (s : WithTop ℝ) < η → 0 < deriv φ s) ∧
            ∀ x ∈ U, f x ≠ ⊤ → (f x₀).toReal < (f x).toReal →
              (((f x).toReal - (f x₀).toReal : ℝ) : WithTop ℝ) < η →
              (limitingSubdiff f x).Nonempty →
              1 ≤ deriv φ ((f x).toReal - (f x₀).toReal) *
                Metric.infDist 0 (limitingSubdiff f x)) := by rfl

/-- Kurdyka–Łojasiewicz function (`Definition 10.2`, part (b), `sections/appendix.tex:L49-51`):
proper, lower semicontinuous, and satisfying the KL property at every point of `dom \partial f`. -/
def IsPaperKLFunction {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  IsProperFun f ∧ LowerSemicontinuous f ∧
    ∀ x ∈ SetValuedMap.dom (limitingSubdiff f), HasPaperKLAt f x

theorem isPaperKLFunction_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EReal) :
    IsPaperKLFunction f = (IsProperFun f ∧ LowerSemicontinuous f ∧
      ∀ x ∈ SetValuedMap.dom (limitingSubdiff f), HasPaperKLAt f x) := by rfl

@[simp] theorem isPaperKLFunction_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal} :
    IsPaperKLFunction f ↔ IsProperFun f ∧ LowerSemicontinuous f ∧
      ∀ x ∈ SetValuedMap.dom (limitingSubdiff f), HasPaperKLAt f x := by rfl

/-- On `effDom (toERealFun ℓ) = {zp | ℓ zp ≠ ⊤}`, continuity of `(ℓ ·).toReal` is equivalent to
continuity of `ℓ` into `ℝ≥0∞`. -/
theorem continuousOn_toReal_effDom_iff {X : Type*} [TopologicalSpace X] {ℓ : X → ℝ≥0∞} :
    ContinuousOn (fun x ↦ (ℓ x).toReal) (effDom (toERealFun ℓ)) ↔
      ContinuousOn ℓ (effDom (toERealFun ℓ)) := by
  constructor
  · intro h
    have hcomp : ContinuousOn (fun x ↦ ENNReal.ofReal (ℓ x).toReal) (effDom (toERealFun ℓ)) :=
      ENNReal.continuous_ofReal.comp_continuousOn h
    refine hcomp.congr fun x hx ↦ ?_
    have hfin : ℓ x ≠ ⊤ := (toERealFun_lt_top_iff ℓ x).mp (mem_effDom_iff.mp hx)
    exact (ENNReal.ofReal_toReal hfin).symm
  · intro h
    exact ENNReal.continuousOn_toReal.comp h fun x hx ↦
      (toERealFun_lt_top_iff ℓ x).mp (mem_effDom_iff.mp hx)

/-- Nonsmooth parametric loss assumption (`Assumption 6.7`,
`sections/prelim.tex:L69-71`): `ℓ : ℝ^d × ℝ^q → [0, ∞]` is proper, lower semicontinuous,
continuous on `effDom ℓ`, and `(z, p) ↦ \partial_1 ℓ(z, p)` is outer semicontinuous. -/
def IsNonsmoothLoss {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) : Prop :=
  IsProperFun (toERealFun ℓ) ∧
    LowerSemicontinuous ℓ ∧
    ContinuousOn (fun zp ↦ (ℓ zp).toReal) (effDom (toERealFun ℓ)) ∧
    Dynamics.IsOuterSemicontinuousOn (partialSubdiff ℓ) Set.univ

theorem isNonsmoothLoss_def {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) :
    IsNonsmoothLoss ℓ =
      (IsProperFun (toERealFun ℓ) ∧
        LowerSemicontinuous ℓ ∧
        ContinuousOn (fun zp ↦ (ℓ zp).toReal) (effDom (toERealFun ℓ)) ∧
        Dynamics.IsOuterSemicontinuousOn (partialSubdiff ℓ) Set.univ) := by rfl

@[simp] theorem isNonsmoothLoss_iff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞} :
    IsNonsmoothLoss ℓ ↔
      IsProperFun (toERealFun ℓ) ∧
        LowerSemicontinuous ℓ ∧
        ContinuousOn (fun zp ↦ (ℓ zp).toReal) (effDom (toERealFun ℓ)) ∧
        Dynamics.IsOuterSemicontinuousOn (partialSubdiff ℓ) Set.univ := by rfl

end VariationalDefs

/-! ### 3. Parametric Critical, Convergent, Descent, Error, and Bounded Sets -/

section TrajectorySets

/-- Parametric critical set `A_crit = {(p, z) ∈ ℝ^q × ℝ^d | 0 ∈ \partial_1 ℓ(z, p)}`
(`theory.tex:8`). -/
def setCrit {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) :=
  {pz | (0 : EuclideanSpace ℝ (Fin d)) ∈ partialSubdiff ℓ (pz.2, pz.1)}

theorem setCrit_def {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) :
    setCrit ℓ = {pz | (0 : EuclideanSpace ℝ (Fin d)) ∈ partialSubdiff ℓ (pz.2, pz.1)} := by rfl

@[simp] theorem mem_setCrit_iff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {p : EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin d)} :
    (p, z) ∈ setCrit ℓ ↔ (0 : EuclideanSpace ℝ (Fin d)) ∈ partialSubdiff ℓ (z, p) := by rfl

/-- Parameter slice `A_{crit, p} = {z ∈ ℝ^d | (p, z) ∈ A_crit}` (`theory.tex:10`). -/
def critSection {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (p : EuclideanSpace ℝ (Fin q)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | (p, z) ∈ setCrit ℓ}

theorem critSection_def {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (p : EuclideanSpace ℝ (Fin q)) :
    critSection ℓ p = {z | (p, z) ∈ setCrit ℓ} := by rfl

@[simp] theorem mem_critSection_iff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {p : EuclideanSpace ℝ (Fin q)} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ critSection ℓ p ↔ (p, z) ∈ setCrit ℓ := by rfl

/-- Generic set of parameter-trajectory pairs converging to a point of a relation `crit`
(`appendix.tex:123` general Polish-space formulation). -/
def setConvOf {P Z : Type*} [TopologicalSpace Z] (crit : Set (P × Z)) :
    Set (P × (ℕ → Z)) :=
  {pξ | ∃ zStar : Z, (pξ.1, zStar) ∈ crit ∧ Tendsto pξ.2 atTop (𝓝 zStar)}

theorem setConvOf_def {P Z : Type*} [TopologicalSpace Z] (crit : Set (P × Z)) :
    setConvOf crit =
      {pξ | ∃ zStar : Z, (pξ.1, zStar) ∈ crit ∧ Tendsto pξ.2 atTop (𝓝 zStar)} := by rfl

@[simp] theorem mem_setConvOf_iff {P Z : Type*} [TopologicalSpace Z]
    {crit : Set (P × Z)} {p : P} {ξ : ℕ → Z} :
    (p, ξ) ∈ setConvOf crit ↔ ∃ zStar : Z, (p, zStar) ∈ crit ∧ Tendsto ξ atTop (𝓝 zStar) := by
  rfl

/-- Parametric set `A_conv` of sequences converging to a critical point of `ℓ(\cdot, p)`
(`theory.tex:15-17`). -/
def setConv {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin q) × (ℕ → EuclideanSpace ℝ (Fin d))) :=
  setConvOf (setCrit ℓ)

theorem setConv_def {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞) :
    setConv ℓ = setConvOf (setCrit ℓ) := by rfl

@[simp] theorem mem_setConv_iff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {p : EuclideanSpace ℝ (Fin q)} {ξ : ℕ → EuclideanSpace ℝ (Fin d)} :
    (p, ξ) ∈ setConv ℓ ↔
      ∃ zStar : EuclideanSpace ℝ (Fin d),
        zStar ∈ critSection ℓ p ∧ Tendsto ξ atTop (𝓝 zStar) := by rfl

/-- Parametric sufficient-descent event `A_desc` (`theory.tex:28-30`). -/
def setDesc {Z P : Type*} [NormedAddCommGroup Z] (ℓ : Z × P → ℝ≥0∞) :
    Set (P × (ℕ → Z)) :=
  {pξ | (∀ t : ℕ, ℓ (pξ.2 t, pξ.1) ≠ ⊤) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
      (ℓ (pξ.2 (t + 1), pξ.1)).toReal + a * ‖pξ.2 (t + 1) - pξ.2 t‖ ^ 2 ≤
        (ℓ (pξ.2 t, pξ.1)).toReal}

theorem setDesc_def {Z P : Type*} [NormedAddCommGroup Z] (ℓ : Z × P → ℝ≥0∞) :
    setDesc ℓ =
      {pξ | (∀ t : ℕ, ℓ (pξ.2 t, pξ.1) ≠ ⊤) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
          (ℓ (pξ.2 (t + 1), pξ.1)).toReal + a * ‖pξ.2 (t + 1) - pξ.2 t‖ ^ 2 ≤
            (ℓ (pξ.2 t, pξ.1)).toReal} := by rfl

@[simp] theorem mem_setDesc_iff {Z P : Type*} [NormedAddCommGroup Z]
    {ℓ : Z × P → ℝ≥0∞} {p : P} {ξ : ℕ → Z} :
    (p, ξ) ∈ setDesc ℓ ↔
      (∀ t : ℕ, ℓ (ξ t, p) ≠ ⊤) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
          (ℓ (ξ (t + 1), p)).toReal + a * ‖ξ (t + 1) - ξ t‖ ^ 2 ≤ (ℓ (ξ t, p)).toReal := by
  rfl

/-- Extended-real characterization of `setDesc ℓ` matching `sections/theory.tex:L28-30` directly
in `EReal` without `.toReal`. -/
theorem mem_setDesc_iff_ereal {Z P : Type*} [NormedAddCommGroup Z]
    {ℓ : Z × P → ℝ≥0∞} {p : P} {ξ : ℕ → Z} :
    (p, ξ) ∈ setDesc ℓ ↔
      (∀ t : ℕ, ξ t ∈ effDom (fun z ↦ toERealFun ℓ (z, p))) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ,
          toERealFun ℓ (ξ (t + 1), p) + ((a * ‖ξ (t + 1) - ξ t‖ ^ 2 : ℝ) : EReal) ≤
            toERealFun ℓ (ξ t, p) := by
  rw [mem_setDesc_iff]
  have hdom : (∀ t : ℕ, ℓ (ξ t, p) ≠ ⊤) ↔
      ∀ t : ℕ, ξ t ∈ effDom (fun z ↦ toERealFun ℓ (z, p)) := by
    refine forall_congr' fun t ↦ ?_
    rw [mem_effDom_iff, toERealFun_lt_top_iff]
  have hcoe : ∀ {r : ℝ≥0∞}, r ≠ ⊤ → (r : EReal) = ((r.toReal : ℝ) : EReal) :=
    fun {r} hr ↦ by
      lift r to ℝ≥0 using hr
      rfl
  refine ⟨fun ⟨hfin, a, ha, hstep⟩ ↦ ⟨hdom.mp hfin, a, ha, fun t ↦ ?_⟩,
    fun ⟨heff, a, ha, hstep⟩ ↦ ?_⟩
  · rw [toERealFun_apply, toERealFun_apply, hcoe (hfin (t + 1)), hcoe (hfin t), ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hstep t
  · have hfin : ∀ t : ℕ, ℓ (ξ t, p) ≠ ⊤ := hdom.mpr heff
    refine ⟨hfin, a, ha, fun t ↦ ?_⟩
    have hst := hstep t
    rwa [toERealFun_apply, toERealFun_apply, hcoe (hfin (t + 1)), hcoe (hfin t), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hst

/-- Extension of a domain-restricted measurable selection `v : dom Φ → Y` by a default `y₀ : Y`
outside `dom Φ`. -/
def extendSubdiffSel {X Y : Type*} {Φ : X → Set Y}
    (v : SetValuedMap.dom Φ → Y) (y₀ : Y) (x : X) : Y := by
  classical
  exact if hx : x ∈ SetValuedMap.dom Φ then v ⟨x, hx⟩ else y₀

theorem extendSubdiffSel_def {X Y : Type*} {Φ : X → Set Y}
    (v : SetValuedMap.dom Φ → Y) (y₀ : Y) :
    extendSubdiffSel v y₀ = fun x ↦ by
      classical
      exact if hx : x ∈ SetValuedMap.dom Φ then v ⟨x, hx⟩ else y₀ := by rfl

@[simp] theorem extendSubdiffSel_of_mem {X Y : Type*} {Φ : X → Set Y}
    (v : SetValuedMap.dom Φ → Y) (y₀ : Y) {x : X} (hx : x ∈ SetValuedMap.dom Φ) :
    extendSubdiffSel v y₀ x = v ⟨x, hx⟩ := by
  classical
  dsimp [extendSubdiffSel]
  split_ifs
  rfl

/-- Parametric relative-error event `A_err` (`theory.tex:42-45`) associated with a selection
`v : dom (\partial_1 ℓ) → ℝ^d`. -/
def setErr {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin q) × (ℕ → EuclideanSpace ℝ (Fin d))) :=
  {pξ | (∀ t : ℕ, (pξ.2 t, pξ.1) ∈ SetValuedMap.dom (partialSubdiff ℓ)) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
      ‖extendSubdiffSel v 0 (pξ.2 (t + 1), pξ.1)‖ ≤ b * ‖pξ.2 (t + 1) - pξ.2 t‖}

theorem setErr_def {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)) :
    setErr ℓ v =
      {pξ | (∀ t : ℕ, (pξ.2 t, pξ.1) ∈ SetValuedMap.dom (partialSubdiff ℓ)) ∧
        ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
          ‖extendSubdiffSel v 0 (pξ.2 (t + 1), pξ.1)‖ ≤ b * ‖pξ.2 (t + 1) - pξ.2 t‖} := by rfl

@[simp] theorem mem_setErr_iff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin q)} {ξ : ℕ → EuclideanSpace ℝ (Fin d)} :
    (p, ξ) ∈ setErr ℓ v ↔
      (∀ t : ℕ, (ξ t, p) ∈ SetValuedMap.dom (partialSubdiff ℓ)) ∧
        ∃ b : ℝ, 0 < b ∧ ∀ t : ℕ,
          ‖extendSubdiffSel v 0 (ξ (t + 1), p)‖ ≤ b * ‖ξ (t + 1) - ξ t‖ := by rfl

/-- Set `\tilde{A}_bound` of bounded trajectories (`theory.tex:55-57`). -/
def setBoundTilde {Z : Type*} [Norm Z] : Set (ℕ → Z) :=
  {ξ | ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, ‖ξ t‖ ≤ c}

theorem setBoundTilde_def {Z : Type*} [Norm Z] :
    (setBoundTilde : Set (ℕ → Z)) = {ξ | ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, ‖ξ t‖ ≤ c} := by rfl

@[simp] theorem mem_setBoundTilde_iff {Z : Type*} [Norm Z] {ξ : ℕ → Z} :
    ξ ∈ setBoundTilde ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, ‖ξ t‖ ≤ c := by rfl

/-- Equivalence between `ξ ∈ setBoundTilde` and `Bornology.IsBounded (Set.range ξ)` in any
seminormed additive group. -/
theorem mem_setBoundTilde_iff_isBounded {Z : Type*} [SeminormedAddCommGroup Z] {ξ : ℕ → Z} :
    ξ ∈ setBoundTilde ↔ Bornology.IsBounded (Set.range ξ) := by
  rw [mem_setBoundTilde_iff, Metric.isBounded_range_iff]
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨2 * c, fun i j ↦ by
      calc dist (ξ i) (ξ j) = ‖ξ i - ξ j‖ := dist_eq_norm (ξ i) (ξ j)
        _ ≤ ‖ξ i‖ + ‖ξ j‖ := norm_sub_le (ξ i) (ξ j)
        _ ≤ c + c := add_le_add (hc i) (hc j)
        _ = 2 * c := (two_mul c).symm⟩
  · rintro ⟨C, hC⟩
    have hC_nonneg : 0 ≤ C := by
      simpa only [dist_self] using hC 0 0
    refine ⟨C + ‖ξ 0‖, add_nonneg hC_nonneg (norm_nonneg _), fun t ↦ ?_⟩
    calc ‖ξ t‖ = ‖(ξ t - ξ 0) + ξ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ t - ξ 0‖ + ‖ξ 0‖ := norm_add_le _ _
      _ = dist (ξ t) (ξ 0) + ‖ξ 0‖ := by rw [dist_eq_norm]
      _ ≤ C + ‖ξ 0‖ := add_le_add (hC t 0) le_rfl

/-- Parametric bounded-trajectory event `A_bound = P × \tilde{A}_bound` (`theory.tex:58`). -/
def setBound {P Z : Type*} [Norm Z] : Set (P × (ℕ → Z)) :=
  Set.univ ×ˢ setBoundTilde

theorem setBound_def {P Z : Type*} [Norm Z] :
    (setBound : Set (P × (ℕ → Z))) = Set.univ ×ˢ setBoundTilde := by rfl

@[simp] theorem mem_setBound_iff {P Z : Type*} [Norm Z] {p : P} {ξ : ℕ → Z} :
    (p, ξ) ∈ setBound ↔ ξ ∈ setBoundTilde := by
  simp [setBound]

/-- Combined verifiable trajectory event `A = A_desc ∩ A_err ∩ A_bound` (`theory.tex:85`). -/
def setGood {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin q) × (ℕ → EuclideanSpace ℝ (Fin d))) :=
  setDesc ℓ ∩ setErr ℓ v ∩ setBound

theorem setGood_def {d q : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞)
    (v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)) :
    setGood ℓ v = setDesc ℓ ∩ setErr ℓ v ∩ setBound := by rfl

@[simp] theorem mem_setGood_iff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin q)} {ξ : ℕ → EuclideanSpace ℝ (Fin d)} :
    (p, ξ) ∈ setGood ℓ v ↔
      (p, ξ) ∈ setDesc ℓ ∧ (p, ξ) ∈ setErr ℓ v ∧ (p, ξ) ∈ setBound := by
  simp [setGood, and_assoc]

end TrajectorySets

end Papers.arxiv_2410_07704
