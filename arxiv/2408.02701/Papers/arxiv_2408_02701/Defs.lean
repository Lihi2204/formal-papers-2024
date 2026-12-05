module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v1), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.Probability.Kernel.Composition.Swap

import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Shared Carriers and Definitions for Hierarchical FPD-OT

Canonical measure-theoretic and variational definitions for Hierarchical Fully Probabilistic Design
for Optimal Transport (`arXiv:2408.02701v1`), built on `MeasureTheory.Measure`,
`MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.Kernel`, `InformationTheory.klDiv`, and
`TauCeti.IsCoupling`.

## Main declarations

* `Papers.arxiv_2408_02701.boltzmannWeight`: extended-real-safe Boltzmann factor mapping `∞` to
  `0` and finite `x : ℝ≥0∞` to `Real.exp (-x.toReal)`.
* `Papers.arxiv_2408_02701.gibbsIdealMeasure`, `Papers.arxiv_2408_02701.IsBaseFpdOtPlan`:
  extended Gibbs base-level ideal distribution and base-level FPD-OT optimality predicate.
* `Papers.arxiv_2408_02701.evalPlanKernel`, `Papers.arxiv_2408_02701.fstMarginalKernel`,
  `Papers.arxiv_2408_02701.sndMarginalKernel`: Markov kernels extracting a random transport plan
  and its two random marginals from `ProbabilityMeasure (ΩX × ΩY)`.
* `Papers.arxiv_2408_02701.hierarchicalModel`, `Papers.arxiv_2408_02701.expectedPlan`,
  `Papers.arxiv_2408_02701.jointIdealModel`: joint hierarchical Bayesian transport model,
  expected transport plan (barycentric marginal on `ΩX × ΩY`), and factorized joint ideal design.
* `Papers.arxiv_2408_02701.IsFeasibleHyperprior`,
  `Papers.arxiv_2408_02701.IsStrictlyFeasibleHyperprior`,
  `Papers.arxiv_2408_02701.hfpdPrimalObjective`: Kullback–Leibler moment-ball feasibility and
  hierarchical primal KL objective.
* `Papers.arxiv_2408_02701.adaptedHyperpriorMeasure`,
  `Papers.arxiv_2408_02701.normalizedAdaptedHyperprior`,
  `Papers.arxiv_2408_02701.gibbsPartitionIntegral`,
  `Papers.arxiv_2408_02701.paperNormalizer`, `Papers.arxiv_2408_02701.gibbsHyperprior`,
  `Papers.arxiv_2408_02701.paperDualObjective`,
  `Papers.arxiv_2408_02701.repairedDualObjective`: adapted ideal hyperprior, partition integrals,
  optimal Gibbs hyperprior family, and literal vs. offset-repaired dual objectives.

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v1`):
* `\label{eq:Kset}`, `\label{general_gibbs_kernel}` (lines 170–246):
  `gibbsIdealMeasure`, `IsBaseFpdOtPlan` (on `TauCeti.IsCoupling`).
* `\label{eq:optimal_hier_model}`, `\label{eq:expplan2}`
  (lines 256–275): `evalPlanKernel`, `hierarchicalModel`, `expectedPlan`,
  `fst_hierarchicalModel_eq_expectedPlan`.
* `\label{eq:joint_ideal_design}`, `\label{eq:inconsistent_ideals}` (lines 288–293):
  `jointIdealModel`, `hierarchicalModel_ne_jointIdealModel_of_expectedPlan_ne`.
* `\label{eq:primal}`,
  `\label{eq:moment_constraints2}` (lines 298–328): `IsFeasibleHyperprior`,
  `IsStrictlyFeasibleHyperprior`, `hfpdPrimalObjective`.
* `\label{eq:new_ideal_design}`, `\label{eq:optKant}` (lines 387–415):
  `adaptedHyperpriorMeasure`, `normalizedAdaptedHyperprior`, `marginalKLRiskExtended`,
  `marginalKLRisk`, `gibbsPartitionIntegral`, `paperNormalizer`, `gibbsHyperprior`,
  `paperDualObjective`, `repairedDualObjective`.

## Formalization Notes

* Both `paperDualObjective` (retaining the `- 1` exponent inside `\label{normalization}`, which
  shifts the dual value by `+ 1`) and `repairedDualObjective` (zero-gap Fenchel dual matching
  `\min (P)`) are defined here so downstream modules can state both the literal offset relation and
  the repaired strong duality equality cleanly.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Extended-real-safe Boltzmann weight -/

/-- Extended-real-safe Boltzmann factor `exp(-x)` for `x : ℝ≥0∞`, mapping `∞` to `0` and finite
values `x` to `Real.exp (-x.toReal)` so infinite Kullback–Leibler divergences never trigger
`ENNReal.toReal ∞ = 0`. -/
def boltzmannWeight (x : ℝ≥0∞) : ℝ :=
  if x = ∞ then 0 else Real.exp (-x.toReal)

theorem boltzmannWeight_def (x : ℝ≥0∞) :
    boltzmannWeight x = if x = ∞ then 0 else Real.exp (-x.toReal) := by rfl

@[simp]
theorem boltzmannWeight_top : boltzmannWeight ∞ = 0 := by
  simp [boltzmannWeight]

@[simp]
theorem boltzmannWeight_zero : boltzmannWeight 0 = 1 := by
  simp [boltzmannWeight]

theorem boltzmannWeight_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ∞) :
    boltzmannWeight x = Real.exp (-x.toReal) := by
  rw [boltzmannWeight_def, ite_eq_right hx]

@[simp]
theorem boltzmannWeight_ofReal {r : ℝ} (hr : 0 ≤ r) :
    boltzmannWeight (ENNReal.ofReal r) = Real.exp (-r) := by
  simp [boltzmannWeight, ENNReal.toReal_ofReal hr]

theorem boltzmannWeight_nonneg (x : ℝ≥0∞) : 0 ≤ boltzmannWeight x := by
  by_cases hx : x = ∞
  · simp [hx]
  · rw [boltzmannWeight_of_ne_top hx]
    exact (Real.exp_pos _).le

theorem boltzmannWeight_le_one (x : ℝ≥0∞) : boltzmannWeight x ≤ 1 := by
  by_cases hx : x = ∞
  · simp [hx]
  · rw [boltzmannWeight_of_ne_top hx]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)

theorem boltzmannWeight_pos_iff {x : ℝ≥0∞} : 0 < boltzmannWeight x ↔ x ≠ ∞ := by
  by_cases hx : x = ∞
  · simp [hx]
  · simp [boltzmannWeight_of_ne_top hx, Real.exp_pos, hx]

theorem boltzmannWeight_add (x y : ℝ≥0∞) :
    boltzmannWeight (x + y) = boltzmannWeight x * boltzmannWeight y := by
  by_cases hx : x = ∞
  · simp [hx]
  by_cases hy : y = ∞
  · simp [hy]
  have hxy : x + y ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hx, hy⟩
  rw [boltzmannWeight_of_ne_top hxy, boltzmannWeight_of_ne_top hx, boltzmannWeight_of_ne_top hy,
    ENNReal.toReal_add hx hy, neg_add, Real.exp_add]

@[fun_prop]
theorem measurable_boltzmannWeight : Measurable boltzmannWeight := by
  refine Measurable.ite (measurableSet_singleton ∞) measurable_const ?_
  fun_prop

/-! ### Base-level FPD-OT definitions -/

section BaseLevel

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

/-- Normalized extended Gibbs base-level ideal distribution
`π_I(dx, dy) ∝ exp(-C(x, y) / ε) φ(dx, dy)` defined via `Measure.tilted`. -/
def gibbsIdealMeasure (C : ΩX × ΩY → ℝ) (ε : ℝ) (φ : Measure (ΩX × ΩY)) : Measure (ΩX × ΩY) :=
  φ.tilted (fun z ↦ -C z / ε)

theorem gibbsIdealMeasure_def (C : ΩX × ΩY → ℝ) (ε : ℝ) (φ : Measure (ΩX × ΩY)) :
    gibbsIdealMeasure C ε φ = φ.tilted (fun z ↦ -C z / ε) := by rfl

/-- Optimality predicate for the base-level FPD-OT problem
`argmin_{π ∈ Π(μ₀, ν₀)} D_KL(π ‖ π_I)`: `π` is a coupling of `(μ₀, ν₀)` with finite relative entropy
attaining `TauCeti.schroedingerValue π_I μ₀ ν₀`. -/
def IsBaseFpdOtPlan (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : Measure (ΩX × ΩY)) : Prop :=
  TauCeti.IsCoupling π μ₀ ν₀ ∧ klDiv π π_I = TauCeti.schroedingerValue π_I μ₀ ν₀ ∧
    klDiv π π_I ≠ ∞

theorem isBaseFpdOtPlan_def (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : Measure (ΩX × ΩY)) :
    IsBaseFpdOtPlan π_I μ₀ ν₀ π ↔
      TauCeti.IsCoupling π μ₀ ν₀ ∧ klDiv π π_I = TauCeti.schroedingerValue π_I μ₀ ν₀ ∧
        klDiv π π_I ≠ ∞ := by rfl

@[simp]
theorem isBaseFpdOtPlan_iff (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : Measure (ΩX × ΩY)) :
    IsBaseFpdOtPlan π_I μ₀ ν₀ π ↔
      TauCeti.IsCoupling π μ₀ ν₀ ∧ klDiv π π_I = TauCeti.schroedingerValue π_I μ₀ ν₀ ∧
        klDiv π π_I ≠ ∞ := by rfl

end BaseLevel

/-! ### Hierarchical Bayesian transport models and expected plans -/

section Hierarchical

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

/-- Canonical evaluation Markov kernel mapping each random transport plan
`π : ProbabilityMeasure (ΩX × ΩY)` to its underlying probability measure on `ΩX × ΩY`. -/
def evalPlanKernel : Kernel (ProbabilityMeasure (ΩX × ΩY)) (ΩX × ΩY) where
  toFun π := (π : Measure (ΩX × ΩY))
  measurable' := measurable_subtype_coe

theorem evalPlanKernel_def :
    (evalPlanKernel : ProbabilityMeasure (ΩX × ΩY) → Measure (ΩX × ΩY)) =
      fun π : ProbabilityMeasure (ΩX × ΩY) ↦ (π : Measure (ΩX × ΩY)) := by rfl

@[simp]
theorem evalPlanKernel_apply (π : ProbabilityMeasure (ΩX × ΩY)) :
    evalPlanKernel π = (π : Measure (ΩX × ΩY)) := by rfl

/-- `evalPlanKernel` is a Markov kernel for all measurable spaces `ΩX` and `ΩY`. -/
instance instIsMarkovKernelEvalPlanKernel : IsMarkovKernel (evalPlanKernel (ΩX := ΩX) (ΩY := ΩY)) :=
  ⟨fun π ↦ π.prop⟩

/-- First-marginal Markov kernel mapping each transport plan `π : ProbabilityMeasure (ΩX × ΩY)` to
its source marginal `(π : Measure (ΩX × ΩY)).map Prod.fst` on `ΩX`. -/
def fstMarginalKernel : Kernel (ProbabilityMeasure (ΩX × ΩY)) ΩX :=
  evalPlanKernel.map Prod.fst

theorem fstMarginalKernel_def :
    fstMarginalKernel (ΩX := ΩX) (ΩY := ΩY) = evalPlanKernel.map Prod.fst := by rfl

@[simp]
theorem fstMarginalKernel_apply (π : ProbabilityMeasure (ΩX × ΩY)) :
    fstMarginalKernel π = (π : Measure (ΩX × ΩY)).map Prod.fst := by
  rw [fstMarginalKernel_def, Kernel.map_apply _ measurable_fst, evalPlanKernel_apply]

/-- `fstMarginalKernel` is a Markov kernel. -/
instance instIsMarkovKernelFstMarginalKernel :
    IsMarkovKernel (fstMarginalKernel (ΩX := ΩX) (ΩY := ΩY)) := by
  rw [fstMarginalKernel_def]
  exact Kernel.IsMarkovKernel.map evalPlanKernel measurable_fst

/-- Second-marginal Markov kernel mapping each transport plan `π : ProbabilityMeasure (ΩX × ΩY)` to
its target marginal `(π : Measure (ΩX × ΩY)).map Prod.snd` on `ΩY`. -/
def sndMarginalKernel : Kernel (ProbabilityMeasure (ΩX × ΩY)) ΩY :=
  evalPlanKernel.map Prod.snd

theorem sndMarginalKernel_def :
    sndMarginalKernel (ΩX := ΩX) (ΩY := ΩY) = evalPlanKernel.map Prod.snd := by rfl

@[simp]
theorem sndMarginalKernel_apply (π : ProbabilityMeasure (ΩX × ΩY)) :
    sndMarginalKernel π = (π : Measure (ΩX × ΩY)).map Prod.snd := by
  rw [sndMarginalKernel_def, Kernel.map_apply _ measurable_snd, evalPlanKernel_apply]

/-- `sndMarginalKernel` is a Markov kernel. -/
instance instIsMarkovKernelSndMarginalKernel :
    IsMarkovKernel (sndMarginalKernel (ΩX := ΩX) (ΩY := ΩY)) := by
  rw [sndMarginalKernel_def]
  exact Kernel.IsMarkovKernel.map evalPlanKernel measurable_snd

/-- Joint hierarchical Bayesian model `M(dx, dy, dπ | S, K)` on
`(ΩX × ΩY) × ProbabilityMeasure (ΩX × ΩY)` with hyperprior `S` and conditional transport law
`M(dx, dy | π) = π(dx, dy)`, realized via `Measure.swapCompProd S evalPlanKernel`. -/
def hierarchicalModel (S : Measure (ProbabilityMeasure (ΩX × ΩY))) :
    Measure ((ΩX × ΩY) × ProbabilityMeasure (ΩX × ΩY)) :=
  S.swapCompProd evalPlanKernel

theorem hierarchicalModel_def (S : Measure (ProbabilityMeasure (ΩX × ΩY))) :
    hierarchicalModel S = S.swapCompProd evalPlanKernel := by rfl

theorem hierarchicalModel_eq_map_swap (S : Measure (ProbabilityMeasure (ΩX × ΩY))) :
    hierarchicalModel S = (S ⊗ₘ evalPlanKernel).map Prod.swap :=
  Measure.swapCompProd_def S evalPlanKernel

/-- When `S` is a probability measure on `ProbabilityMeasure (ΩX × ΩY)`, `hierarchicalModel S` is a
probability measure on `(ΩX × ΩY) × ProbabilityMeasure (ΩX × ΩY)`. -/
instance instIsProbabilityMeasureHierarchicalModel
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsProbabilityMeasure S] :
    IsProbabilityMeasure (hierarchicalModel S) := by
  refine ⟨?_⟩
  rw [hierarchicalModel_eq_map_swap, Measure.map_apply measurable_swap MeasurableSet.univ]
  simp

@[simp]
theorem snd_hierarchicalModel (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [SFinite S] :
    (hierarchicalModel S).snd = S :=
  Measure.snd_swapCompProd S evalPlanKernel

/-- Expected transport plan `π̂_S = E_S[π]` on `ΩX × ΩY` induced by a hyperprior `S` over
`ProbabilityMeasure (ΩX × ΩY)`, defined as the kernel composition `evalPlanKernel ∘ₘ S`. -/
def expectedPlan (S : Measure (ProbabilityMeasure (ΩX × ΩY))) : Measure (ΩX × ΩY) :=
  evalPlanKernel ∘ₘ S

theorem expectedPlan_def (S : Measure (ProbabilityMeasure (ΩX × ΩY))) :
    expectedPlan S = evalPlanKernel ∘ₘ S := by rfl

@[simp]
theorem expectedPlan_apply (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    {A : Set (ΩX × ΩY)} (hA : MeasurableSet A) :
    expectedPlan S A = ∫⁻ π, (π : Measure (ΩX × ΩY)) A ∂S := by
  rw [expectedPlan_def, Measure.bind_apply hA evalPlanKernel.aemeasurable]
  rfl

@[simp]
theorem expectedPlan_dirac (π₀ : ProbabilityMeasure (ΩX × ΩY)) :
    expectedPlan (Measure.dirac π₀) = (π₀ : Measure (ΩX × ΩY)) := by
  ext A hA
  have hm : Measurable (fun π : ProbabilityMeasure (ΩX × ΩY) ↦ (π : Measure (ΩX × ΩY)) A) :=
    evalPlanKernel.measurable_coe hA
  rw [expectedPlan_apply _ hA, lintegral_dirac' _ hm]

/-- When `S` is a probability measure, `expectedPlan S` is a probability measure on `ΩX × ΩY`. -/
instance instIsProbabilityMeasureExpectedPlan
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsProbabilityMeasure S] :
    IsProbabilityMeasure (expectedPlan S) := by
  rw [expectedPlan_def]
  infer_instance

/-- Hierarchical Bayesian marginal consistency: the `(x, y)` marginal of
`hierarchicalModel S` coincides with `expectedPlan S`. -/
@[simp]
theorem fst_hierarchicalModel_eq_expectedPlan
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [SFinite S] :
    (hierarchicalModel S).fst = expectedPlan S := by
  have hswap :
      Prod.fst ∘ (Prod.swap : ProbabilityMeasure (ΩX × ΩY) × (ΩX × ΩY) → _) = Prod.snd := rfl
  rw [hierarchicalModel_eq_map_swap, Measure.fst, Measure.map_map measurable_fst measurable_swap,
    hswap, ← Measure.snd, Measure.snd_compProd, expectedPlan_def]

/-- Factorized joint ideal design `M_I = π_I ⊗ S_I` on
`(ΩX × ΩY) × ProbabilityMeasure (ΩX × ΩY)`. -/
def jointIdealModel (π_I : Measure (ΩX × ΩY))
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) :
    Measure ((ΩX × ΩY) × ProbabilityMeasure (ΩX × ΩY)) :=
  π_I.prod S_I

theorem jointIdealModel_def (π_I : Measure (ΩX × ΩY))
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) :
    jointIdealModel π_I S_I = π_I.prod S_I := by rfl

theorem jointIdealModel_eq_map_swap (π_I : Measure (ΩX × ΩY)) [SFinite π_I]
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [SFinite S_I] :
    jointIdealModel π_I S_I =
      (S_I ⊗ₘ Kernel.const (ProbabilityMeasure (ΩX × ΩY)) π_I).map Prod.swap := by
  rw [jointIdealModel_def, Measure.compProd_const, Measure.prod_swap]

/-- Inconsistency and unattainability of factorized ideal designs: whenever `S_I` and `π_I` are
probability measures with
`expectedPlan S_I ≠ π_I`, `jointIdealModel` lies outside the family of consistent hierarchical
Bayesian models `hierarchicalModel S` for all `SFinite` hyperpriors `S`. -/
theorem hierarchicalModel_ne_jointIdealModel_of_expectedPlan_ne
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {S_I S : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I] [SFinite S]
    (hinc : expectedPlan S_I ≠ π_I) :
    hierarchicalModel S ≠ jointIdealModel π_I S_I := by
  intro heq
  have hS : S = S_I := by
    have h2 := congrArg Measure.snd heq
    rwa [snd_hierarchicalModel, jointIdealModel_def, Measure.snd_prod] at h2
  have h1 := congrArg Measure.fst heq
  rw [fst_hierarchicalModel_eq_expectedPlan, hS, jointIdealModel_def, Measure.fst_prod] at h1
  exact hinc h1

/-! ### Moment constraints, primal objective, Gibbs hyperprior, and dual objectives -/

/-- Extended-real marginal KL divergence vector
`R(π) = (D_KL(π_X ‖ μ₀), D_KL(π_Y ‖ ν₀)) : Fin 2 → ℝ≥0∞` of a transport plan `π`. -/
def marginalKLRiskExtended (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) : Fin 2 → ℝ≥0∞ :=
  ![klDiv (fstMarginalKernel π) μ₀, klDiv (sndMarginalKernel π) ν₀]

theorem marginalKLRiskExtended_def (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) :
    marginalKLRiskExtended μ₀ ν₀ π =
      ![klDiv (fstMarginalKernel π) μ₀, klDiv (sndMarginalKernel π) ν₀] := by rfl

@[simp]
theorem marginalKLRiskExtended_zero (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) :
    marginalKLRiskExtended μ₀ ν₀ π 0 = klDiv ((π : Measure (ΩX × ΩY)).map Prod.fst) μ₀ := by
  simp [marginalKLRiskExtended]

@[simp]
theorem marginalKLRiskExtended_one (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) :
    marginalKLRiskExtended μ₀ ν₀ π 1 = klDiv ((π : Measure (ΩX × ΩY)).map Prod.snd) ν₀ := by
  simp [marginalKLRiskExtended]

/-- Real-valued marginal KL divergence vector `R(π) : Fin 2 → ℝ` obtained by applying
`ENNReal.toReal` componentwise to `marginalKLRiskExtended`. -/
def marginalKLRisk (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) : Fin 2 → ℝ :=
  fun i ↦ (marginalKLRiskExtended μ₀ ν₀ π i).toReal

theorem marginalKLRisk_def (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) :
    marginalKLRisk μ₀ ν₀ π = fun i ↦ (marginalKLRiskExtended μ₀ ν₀ π i).toReal := by rfl

@[simp]
theorem marginalKLRisk_apply (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (π : ProbabilityMeasure (ΩX × ΩY)) (i : Fin 2) :
    marginalKLRisk μ₀ ν₀ π i = (marginalKLRiskExtended μ₀ ν₀ π i).toReal := by rfl

/-- Knowledge-constrained feasibility predicate `M ∈ M_K`: `S` is
a probability measure on `ProbabilityMeasure (ΩX × ΩY)`, the KL radii satisfy `0 ≤ η` and `0 ≤ ζ`,
and the extended Lebesgue expectations of the source and target marginal KL divergences are at most
`ENNReal.ofReal η` and `ENNReal.ofReal ζ`. -/
def IsFeasibleHyperprior (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ) : Prop :=
  IsProbabilityMeasure S ∧ 0 ≤ η ∧ 0 ≤ ζ ∧
    (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S) ≤ ENNReal.ofReal η ∧
    (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S) ≤ ENNReal.ofReal ζ

theorem isFeasibleHyperprior_def (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ) :
    IsFeasibleHyperprior S μ₀ ν₀ η ζ ↔
      IsProbabilityMeasure S ∧ 0 ≤ η ∧ 0 ≤ ζ ∧
        (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S) ≤ ENNReal.ofReal η ∧
        (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S) ≤ ENNReal.ofReal ζ := by rfl

@[simp]
theorem isFeasibleHyperprior_iff (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ) :
    IsFeasibleHyperprior S μ₀ ν₀ η ζ ↔
      IsProbabilityMeasure S ∧ 0 ≤ η ∧ 0 ≤ ζ ∧
        (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S) ≤ ENNReal.ofReal η ∧
        (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S) ≤ ENNReal.ofReal ζ := by rfl

/-- Slater strict feasibility predicate for a hyperprior `S`: `S` is a probability measure with
`0 < η`, `0 < ζ`, and extended marginal KL expectations strictly below `ENNReal.ofReal η` and
`ENNReal.ofReal ζ`. -/
def IsStrictlyFeasibleHyperprior (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ) : Prop :=
  IsProbabilityMeasure S ∧ 0 < η ∧ 0 < ζ ∧
    (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S) < ENNReal.ofReal η ∧
    (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S) < ENNReal.ofReal ζ

theorem isStrictlyFeasibleHyperprior_def (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (η ζ : ℝ) :
    IsStrictlyFeasibleHyperprior S μ₀ ν₀ η ζ ↔
      IsProbabilityMeasure S ∧ 0 < η ∧ 0 < ζ ∧
        (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S) < ENNReal.ofReal η ∧
        (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S) < ENNReal.ofReal ζ := by rfl

theorem IsStrictlyFeasibleHyperprior.isFeasibleHyperprior
    {S : Measure (ProbabilityMeasure (ΩX × ΩY))} {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ}
    (h : IsStrictlyFeasibleHyperprior S μ₀ ν₀ η ζ) :
    IsFeasibleHyperprior S μ₀ ν₀ η ζ :=
  ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩

/-- Primal HFPD-OT objective `D_KL(M(S) ‖ M_I)`. -/
def hfpdPrimalObjective (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) : ℝ≥0∞ :=
  klDiv (hierarchicalModel S) (jointIdealModel π_I S_I)

theorem hfpdPrimalObjective_def (S : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) :
    hfpdPrimalObjective S π_I S_I = klDiv (hierarchicalModel S) (jointIdealModel π_I S_I) := by rfl

/-- Unnormalized adapted ideal hyperprior measure `S̃(dπ) = exp(-D_KL(π ‖ π_I)) S_I(dπ)`. -/
def adaptedHyperpriorMeasure (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) : Measure (ProbabilityMeasure (ΩX × ΩY)) :=
  S_I.withDensity (fun π ↦ ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I)))

theorem adaptedHyperpriorMeasure_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) :
    adaptedHyperpriorMeasure S_I π_I =
      S_I.withDensity (fun π ↦ ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I))) :=
  by rfl

/-- Normalized adapted ideal hyperprior probability measure `S̃ / S̃(univ)`. -/
def normalizedAdaptedHyperprior (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) : Measure (ProbabilityMeasure (ΩX × ΩY)) :=
  (adaptedHyperpriorMeasure S_I π_I Set.univ)⁻¹ • adaptedHyperpriorMeasure S_I π_I

theorem normalizedAdaptedHyperprior_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) :
    normalizedAdaptedHyperprior S_I π_I =
      (adaptedHyperpriorMeasure S_I π_I Set.univ)⁻¹ • adaptedHyperpriorMeasure S_I π_I := by rfl

/-- Unnormalized Gibbs energy `D_KL(π ‖ π_I) + λ₁ D_KL(π_X ‖ μ₀) + λ₂ D_KL(π_Y ‖ ν₀)` in `ℝ≥0∞`
for nonnegative Kantorovich potentials `lam : Fin 2 → ℝ≥0`. -/
def gibbsEnergyExtended (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (lam : Fin 2 → ℝ≥0) (π : ProbabilityMeasure (ΩX × ΩY)) : ℝ≥0∞ :=
  klDiv (evalPlanKernel π) π_I +
    (lam 0 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 0 +
    (lam 1 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 1

theorem gibbsEnergyExtended_def (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (lam : Fin 2 → ℝ≥0) (π : ProbabilityMeasure (ΩX × ΩY)) :
    gibbsEnergyExtended π_I μ₀ ν₀ lam π =
      klDiv (evalPlanKernel π) π_I +
        (lam 0 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 0 +
        (lam 1 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 1 := by rfl

@[simp]
theorem gibbsEnergyExtended_zero_potentials (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX)
    (ν₀ : Measure ΩY) (π : ProbabilityMeasure (ΩX × ΩY)) :
    gibbsEnergyExtended π_I μ₀ ν₀ 0 π = klDiv (evalPlanKernel π) π_I := by
  simp [gibbsEnergyExtended]

/-- True partition integral
`Z₀(λ) = ∫ exp(-D_KL(π ‖ π_I) - λ₁ D_KL(π_X ‖ μ₀) - λ₂ D_KL(π_Y ‖ ν₀)) dS_I(π)` without the `- 1`
shift in the exponent. -/
def gibbsPartitionIntegral (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) : ℝ :=
  ∫ π, boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) ∂S_I

theorem gibbsPartitionIntegral_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) :
    gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam =
      ∫ π, boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) ∂S_I := by rfl

/-- Literal inverse normalizing constant `N(λ)` from `\label{normalization}` (`main.tex` line 403),
carrying the `exp(-1)` factor inside the integral:
`N(λ) = (∫ exp(-D_KL(π ‖ π_I) - ⟨λ, R(π)⟩ - 1) dS_I(π))⁻¹`. -/
def paperNormalizer (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) : ℝ :=
  (∫ π, Real.exp (-1) * boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) ∂S_I)⁻¹

theorem paperNormalizer_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) :
    paperNormalizer S_I π_I μ₀ ν₀ lam =
      (∫ π, Real.exp (-1) * boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) ∂S_I)⁻¹ := by rfl

theorem paperNormalizer_eq_exp_one_mul_inv (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) :
    paperNormalizer S_I π_I μ₀ ν₀ lam =
      Real.exp 1 * (gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ := by
  rw [paperNormalizer_def, gibbsPartitionIntegral_def, integral_const_mul, mul_inv,
    ← Real.exp_neg, neg_neg]

/-- Normalized HFPD-OT Gibbs hyperprior `S^o_λ` for potentials
`lam : Fin 2 → ℝ≥0`, obtained by normalizing `boltzmannWeight (gibbsEnergyExtended ...)` against
`S_I`. -/
def gibbsHyperprior (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) :
    Measure (ProbabilityMeasure (ΩX × ΩY)) :=
  S_I.withDensity (fun π ↦
    ENNReal.ofReal ((gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ *
      boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π)))

theorem gibbsHyperprior_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) :
    gibbsHyperprior S_I π_I μ₀ ν₀ lam =
      S_I.withDensity (fun π ↦
        ENNReal.ofReal ((gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)⁻¹ *
          boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π))) := by rfl

/-- Literal dual objective `log(N(λ)) - λᵀ θ` from `\label{eq:dual}` (`main.tex` line 399). -/
def paperDualObjective (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ≥0) : ℝ :=
  Real.log (paperNormalizer S_I π_I μ₀ ν₀ lam) - ((lam 0 : ℝ) * η + (lam 1 : ℝ) * ζ)

theorem paperDualObjective_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ≥0) :
    paperDualObjective S_I π_I μ₀ ν₀ η ζ lam =
      Real.log (paperNormalizer S_I π_I μ₀ ν₀ lam) - ((lam 0 : ℝ) * η + (lam 1 : ℝ) * ζ) := by rfl

/-- Offset-repaired dual objective `-log(Z₀(λ)) - λᵀ θ = log(N(λ)) - 1 - λᵀ θ` whose maximum value
equals the primal minimum `(hfpdPrimalObjective S^o π_I S_I).toReal` with zero additive offset. -/
def repairedDualObjective (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ≥0) : ℝ :=
  -Real.log (gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) - ((lam 0 : ℝ) * η + (lam 1 : ℝ) * ζ)

theorem repairedDualObjective_def (S_I : Measure (ProbabilityMeasure (ΩX × ΩY)))
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (η ζ : ℝ) (lam : Fin 2 → ℝ≥0) :
    repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam =
      -Real.log (gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) - ((lam 0 : ℝ) * η + (lam 1 : ℝ) * ζ) :=
  by rfl

/-- Whenever `0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam`, the literal dual objective
`paperDualObjective` equals `repairedDualObjective + 1`. -/
theorem paperDualObjective_eq_repairedDualObjective_add_one
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))}
    {π_I : Measure (ΩX × ΩY)} {μ₀ : Measure ΩX} {ν₀ : Measure ΩY}
    {η ζ : ℝ} {lam : Fin 2 → ℝ≥0}
    (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    paperDualObjective S_I π_I μ₀ ν₀ η ζ lam =
      repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam + 1 := by
  rw [paperDualObjective, repairedDualObjective_def, paperNormalizer_eq_exp_one_mul_inv,
    Real.log_mul (Real.exp_pos 1).ne' (inv_pos.mpr hZ).ne', Real.log_exp, Real.log_inv]
  ring

end Hierarchical

end Papers.arxiv_2408_02701
