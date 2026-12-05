module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananda Theertha Suresh, Andrew Thangaraj,
   Aditya Nanda Kishore Khandavally, "Rate of Model Collapse in Recursive Training",
   arXiv:2412.17646 (v1), https://arxiv.org/abs/2412.17646. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Measurability

/-!
# Recursive Training Process, Martingale Property, and Model Collapse

This module formalizes the general recursive training recursion, its Markov chain and martingale
convergence properties for unbiased parameter functionals, and the formal definition of model
collapse, together with a nontrivial binary Bernoulli recursive training check under standard Lean
axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2412_17646

section RecursiveTrainingChain

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]

/-- The `n`-sample i.i.d. sampling kernel induced by a parameterized family `P : Kernel Θ 𝒳`.
Given parameter `θ`, it produces the product law of `n` i.i.d. draws from `P θ`. -/
def recursiveTrainSampleKernel (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P] :
    Kernel Θ (Fin n → 𝒳) :=
  (TauCeti.MeasureTheory.iidBlockKernel n).comap P.probabilityMeasure
    P.measurable_probabilityMeasure

/-- Unapplied definition of `recursiveTrainSampleKernel`. -/
theorem recursiveTrainSampleKernel_def (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P] :
    recursiveTrainSampleKernel n P =
      (TauCeti.MeasureTheory.iidBlockKernel n).comap P.probabilityMeasure
        P.measurable_probabilityMeasure := by
  unfold recursiveTrainSampleKernel
  rfl

instance instIsMarkovKernelRecursiveTrainSampleKernel (n : ℕ) (P : Kernel Θ 𝒳)
    [IsMarkovKernel P] : IsMarkovKernel (recursiveTrainSampleKernel n P) := by
  unfold recursiveTrainSampleKernel
  infer_instance

/-- Evaluating `recursiveTrainSampleKernel` at parameter `θ` yields the product measure of `n`
independent copies of `P θ`. -/
@[simp]
theorem recursiveTrainSampleKernel_apply (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P] (θ : Θ) :
    recursiveTrainSampleKernel n P θ = Measure.pi fun _ : Fin n ↦ P θ := by
  rw [recursiveTrainSampleKernel_def, Kernel.comap_apply,
    TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
  simp_rw [Kernel.probabilityMeasure_toMeasure]

/-- Evaluating `recursiveTrainSampleKernel` at parameter `θ` as the underlying measure of
`ProbabilityMeasure.pi`. -/
theorem recursiveTrainSampleKernel_apply_pi (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P] (θ : Θ) :
    recursiveTrainSampleKernel n P θ =
      (ProbabilityMeasure.pi fun _ : Fin n ↦ (P θ).toProbabilityMeasure).toMeasure := by
  rw [recursiveTrainSampleKernel_apply, ProbabilityMeasure.toMeasure_pi]
  simp only [Measure.coe_toProbabilityMeasure]

/-- One-step transition kernel on parameter space for recursive training with sample size `n`,
sampling kernel `P`, and measurable estimator `θHat`. -/
def recursiveTrainKernel (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) : Kernel Θ Θ :=
  (recursiveTrainSampleKernel n P).mapOfMeasurable θHat hθ

/-- Unapplied definition of `recursiveTrainKernel` as a kernel map. -/
theorem recursiveTrainKernel_def (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    recursiveTrainKernel n P θHat hθ = (recursiveTrainSampleKernel n P).map θHat := by
  unfold recursiveTrainKernel
  exact Kernel.mapOfMeasurable_eq_map _ hθ

instance instIsMarkovKernelRecursiveTrainKernel (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    IsMarkovKernel (recursiveTrainKernel n P θHat hθ) := by
  rw [recursiveTrainKernel_def]
  exact Kernel.IsMarkovKernel.map _ hθ

/-- Evaluating `recursiveTrainKernel` at parameter `θ` pushes the `n`-fold i.i.d. product of
`P θ` forward along the estimator `θHat`. -/
@[simp]
theorem recursiveTrainKernel_apply (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) (θ : Θ) :
    recursiveTrainKernel n P θHat hθ θ = (Measure.pi fun _ : Fin n ↦ P θ).map θHat := by
  rw [recursiveTrainKernel_def, Kernel.map_apply _ hθ, recursiveTrainSampleKernel_apply]

/-- Path law on `ℕ → Θ` of the homogeneous Markov chain generated by recursive training from
initial parameter distribution `ν`. -/
def recursiveTrainChain (ν : Measure Θ) (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) : Measure (ℕ → Θ) :=
  TauCeti.Probability.markovChainLaw ν (recursiveTrainKernel n P θHat hθ)

/-- Unapplied definition of `recursiveTrainChain`. -/
theorem recursiveTrainChain_def (ν : Measure Θ) (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    recursiveTrainChain ν n P θHat hθ =
      TauCeti.Probability.markovChainLaw ν (recursiveTrainKernel n P θHat hθ) := by
  unfold recursiveTrainChain
  rfl

instance instIsProbabilityMeasureRecursiveTrainChain (ν : Measure Θ) [IsProbabilityMeasure ν]
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    IsProbabilityMeasure (recursiveTrainChain ν n P θHat hθ) := by
  rw [recursiveTrainChain_def]
  infer_instance

instance instIsFiniteMeasureRecursiveTrainChain (ν : Measure Θ) [IsFiniteMeasure ν]
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    IsFiniteMeasure (recursiveTrainChain ν n P θHat hθ) := by
  rw [recursiveTrainChain_def]
  infer_instance

instance instSFiniteRecursiveTrainChain (ν : Measure Θ) [SFinite ν]
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    SFinite (recursiveTrainChain ν n P θHat hθ) := by
  rw [recursiveTrainChain_def]
  infer_instance

/-- The coordinate process under `recursiveTrainChain` is a homogeneous Markov chain with
respect to the history filtration `Filtration.piLE`. -/
theorem isMarkovChain_recursiveTrainChain (ν : Measure Θ) [IsFiniteMeasure ν]
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    TauCeti.Probability.IsMarkovChain Filtration.piLE (fun k (ω : ℕ → Θ) ↦ ω k)
      (recursiveTrainKernel n P θHat hθ) (recursiveTrainChain ν n P θHat hθ) := by
  rw [recursiveTrainChain_def]
  exact TauCeti.Probability.isMarkovChain_markovChainLaw ν (recursiveTrainKernel n P θHat hθ)

/-- Time-zero marginal of `recursiveTrainChain` equals the initial distribution `ν`. -/
@[simp]
theorem map_eval_zero_recursiveTrainChain (ν : Measure Θ)
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) :
    (recursiveTrainChain ν n P θHat hθ).map (fun ω ↦ ω 0) = ν := by
  rw [recursiveTrainChain_def]
  exact TauCeti.Probability.markovChainLaw_map_eval_zero ν (recursiveTrainKernel n P θHat hθ)

/-- Time-`k` marginal of `recursiveTrainChain` equals the `k`-step kernel iterate composed
with `ν`. -/
theorem map_eval_recursiveTrainChain (ν : Measure Θ)
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) (k : ℕ) :
    (recursiveTrainChain ν n P θHat hθ).map (fun ω ↦ ω k) =
      ((recursiveTrainKernel n P θHat hθ ^ k : Kernel Θ Θ) ∘ₘ ν) := by
  rw [recursiveTrainChain_def]
  exact Measure.markovChainLaw_map_eval ν (recursiveTrainKernel n P θHat hθ) k

/-- The coordinate at round `k` under `recursiveTrainChain` has law
`((recursiveTrainKernel n P θHat hθ) ^ k) ∘ₘ ν`. -/
theorem hasLaw_eval_recursiveTrainChain (ν : Measure Θ)
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) (k : ℕ) :
    HasLaw (fun ω : ℕ → Θ ↦ ω k) ((recursiveTrainKernel n P θHat hθ ^ k : Kernel Θ Θ) ∘ₘ ν)
      (recursiveTrainChain ν n P θHat hθ) where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := map_eval_recursiveTrainChain ν n P θHat hθ k

end RecursiveTrainingChain

section Martingale

variable {Θ : Type*} [MeasurableSpace Θ]

/-- A norm-bounded measurable functional `f : Θ → ℝ` that is unbiased for a Markov kernel `κ`
yields a martingale `k ↦ f (ω k)` under `markovChainLaw ν κ`. -/
theorem martingale_of_kernel_unbiased_of_norm_bdd (κ : Kernel Θ Θ) [IsMarkovKernel κ]
    (ν : Measure Θ) [IsFiniteMeasure ν] {f : Θ → ℝ} (hf : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ θ, ‖f θ‖ ≤ C)
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) :
    MeasureTheory.Martingale (fun k (ω : ℕ → Θ) ↦ f (ω k)) Filtration.piLE
      (TauCeti.Probability.markovChainLaw ν κ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hmc := TauCeti.Probability.isMarkovChain_markovChainLaw ν κ
  refine martingale_nat ?_ ?_ ?_
  · intro k
    exact hf.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE k)
  · intro k
    have hmeas : Measurable (fun ω : ℕ → Θ ↦ f (ω k)) := hf.comp (measurable_pi_apply k)
    exact ⟨hmeas.aestronglyMeasurable, .of_bounded (Eventually.of_forall fun ω ↦ hC (ω k))⟩
  · intro k
    filter_upwards [hmc.condExp_add k 1 hf ⟨C, hC⟩] with ω hω
    simpa only [pow_one, hunbiased (ω k)] using hω.symm

/-- A nonnegative bounded measurable functional `f : Θ → ℝ` that is unbiased for a Markov kernel
`κ` yields a martingale `k ↦ f (ω k)` under `markovChainLaw ν κ`. -/
theorem martingale_of_kernel_unbiased (κ : Kernel Θ Θ) [IsMarkovKernel κ]
    (ν : Measure Θ) [IsFiniteMeasure ν] {f : Θ → ℝ} (hf : Measurable f)
    (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_bdd : ∃ C : ℝ, ∀ θ, f θ ≤ C)
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) :
    MeasureTheory.Martingale (fun k (ω : ℕ → Θ) ↦ f (ω k)) Filtration.piLE
      (TauCeti.Probability.markovChainLaw ν κ) := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine martingale_of_kernel_unbiased_of_norm_bdd κ ν hf ⟨C, fun θ ↦ ?_⟩ hunbiased
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg θ)]
  exact hC θ

/-- Under `markovChainLaw ν κ`, a norm-bounded unbiased functional converges almost surely along
sample paths. -/
theorem ae_tendsto_of_kernel_unbiased_of_norm_bdd (κ : Kernel Θ Θ) [IsMarkovKernel κ]
    (ν : Measure Θ) [IsFiniteMeasure ν] {f : Θ → ℝ} (hf : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ θ, ‖f θ‖ ≤ C)
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν κ),
      ∃ c, Filter.Tendsto (fun k ↦ f (ω k)) Filter.atTop (𝓝 c) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hmart := martingale_of_kernel_unbiased_of_norm_bdd κ ν hf ⟨C, hC⟩ hunbiased
  let P := TauCeti.Probability.markovChainLaw ν κ
  let R : ℝ≥0 := ‖C‖₊ * (P Set.univ).toNNReal
  refine hmart.submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (b := (R : ℝ≥0∞)) (iSup_le fun k ↦ ?_) ENNReal.coe_lt_top)
  have hm : AEStronglyMeasurable (fun ω : ℕ → Θ ↦ f (ω k)) P :=
    (hf.comp (measurable_pi_apply k)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  have hle : ∀ ω : ℕ → Θ, ‖f (ω k)‖ₑ ≤ (‖C‖₊ : ℝ≥0∞) := by
    intro ω
    rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
    have hnn : ‖f (ω k)‖ ≤ (‖C‖₊ : ℝ) := (hC (ω k)).trans (le_abs_self C)
    calc
      ENNReal.ofReal ‖f (ω k)‖ ≤ ENNReal.ofReal (‖C‖₊ : ℝ) := ENNReal.ofReal_le_ofReal hnn
      _ = (‖C‖₊ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  calc
    ∫⁻ ω, ‖f (ω k)‖ₑ ∂P ≤ ∫⁻ _, (‖C‖₊ : ℝ≥0∞) ∂P := lintegral_mono hle
    _ = (‖C‖₊ : ℝ≥0∞) * P Set.univ := lintegral_const _
    _ = (R : ℝ≥0∞) := by
      simp only [R, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top P Set.univ)]

/-- Under `markovChainLaw ν κ`, a nonnegative bounded unbiased functional converges almost surely
along sample paths. -/
theorem ae_tendsto_of_kernel_unbiased (κ : Kernel Θ Θ) [IsMarkovKernel κ]
    (ν : Measure Θ) [IsFiniteMeasure ν] {f : Θ → ℝ} (hf : Measurable f)
    (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_bdd : ∃ C : ℝ, ∀ θ, f θ ≤ C)
    (hunbiased : ∀ θ, ∫ θ', f θ' ∂κ θ = f θ) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν κ),
      ∃ c, Filter.Tendsto (fun k ↦ f (ω k)) Filter.atTop (𝓝 c) := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine ae_tendsto_of_kernel_unbiased_of_norm_bdd κ ν hf ⟨C, fun θ ↦ ?_⟩ hunbiased
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg θ)]
  exact hC θ

/-- Conditional expectation identity for a bounded measurable functional under one step of
`recursiveTrainKernel`: integrating `f` against `recursiveTrainKernel n P θHat hθ θ` equals
integrating the plugin estimator `f ∘ θHat` under the `n`-fold product of `P θ`. -/
theorem integral_recursiveTrainKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat)
    {f : Θ → ℝ} (hf : Measurable f) (θ : Θ) :
    ∫ θ', f θ' ∂recursiveTrainKernel n P θHat hθ θ =
      ∫ s, f (θHat s) ∂(Measure.pi fun _ : Fin n ↦ P θ) := by
  rw [recursiveTrainKernel_apply,
    integral_map hθ.aemeasurable hf.aestronglyMeasurable]

/-- Martingale property along `recursiveTrainChain` when the plugin estimator `f ∘ θHat` is
unbiased for `f`. -/
theorem martingale_recursiveTrainChain {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure Θ) [IsFiniteMeasure ν] (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) {f : Θ → ℝ} (hf : Measurable f)
    (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_bdd : ∃ C : ℝ, ∀ θ, f θ ≤ C)
    (hunbiased : ∀ θ, ∫ s, f (θHat s) ∂(Measure.pi fun _ : Fin n ↦ P θ) = f θ) :
    MeasureTheory.Martingale (fun k (ω : ℕ → Θ) ↦ f (ω k)) Filtration.piLE
      (recursiveTrainChain ν n P θHat hθ) := by
  refine martingale_of_kernel_unbiased (recursiveTrainKernel n P θHat hθ) ν hf
    hf_nonneg hf_bdd fun θ ↦ ?_
  rw [integral_recursiveTrainKernel n P θHat hθ hf θ, hunbiased θ]

/-- Almost sure convergence along `recursiveTrainChain` when the plugin estimator `f ∘ θHat` is
unbiased for `f`. -/
theorem ae_tendsto_recursiveTrainChain {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure Θ) [IsFiniteMeasure ν] (n : ℕ) (P : Kernel Θ 𝒳) [IsMarkovKernel P]
    (θHat : (Fin n → 𝒳) → Θ) (hθ : Measurable θHat) {f : Θ → ℝ} (hf : Measurable f)
    (hf_nonneg : ∀ θ, 0 ≤ f θ) (hf_bdd : ∃ C : ℝ, ∀ θ, f θ ≤ C)
    (hunbiased : ∀ θ, ∫ s, f (θHat s) ∂(Measure.pi fun _ : Fin n ↦ P θ) = f θ) :
    ∀ᵐ ω ∂(recursiveTrainChain ν n P θHat hθ),
      ∃ c, Filter.Tendsto (fun k ↦ f (ω k)) Filter.atTop (𝓝 c) := by
  refine ae_tendsto_of_kernel_unbiased (recursiveTrainKernel n P θHat hθ) ν hf
    hf_nonneg hf_bdd fun θ ↦ ?_
  rw [integral_recursiveTrainKernel n P θHat hθ hf θ, hunbiased θ]

end Martingale

section ModelCollapse

/-- Almost sure collapse of a real-valued parameter process `X` to `0`. -/
def CollapsesToZeroAE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) :
    Prop :=
  ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ X k ω) Filter.atTop (𝓝 0)

@[simp]
theorem collapsesToZeroAE_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) :
    CollapsesToZeroAE P X ↔ ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ X k ω) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Almost sure collapse of a metric-valued process `X` to a target set `S`: almost every sample
path converges to some point of `S`. -/
def CollapsesToSetAE {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (S : Set E) : Prop :=
  ∀ᵐ ω ∂P, ∃ s ∈ S, Filter.Tendsto (fun k ↦ X k ω) Filter.atTop (𝓝 s)

@[simp]
theorem collapsesToSetAE_iff {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (S : Set E) :
    CollapsesToSetAE P X S ↔
      ∀ᵐ ω ∂P, ∃ s ∈ S, Filter.Tendsto (fun k ↦ X k ω) Filter.atTop (𝓝 s) :=
  Iff.rfl

/-- Distance-to-set formulation of almost sure collapse: almost every sample path has distance to
`S` tending to `0`. -/
def CollapsesToSetDistAE {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (S : Set E) : Prop :=
  ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ Metric.infDist (X k ω) S) Filter.atTop (𝓝 0)

@[simp]
theorem collapsesToSetDistAE_iff {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (S : Set E) :
    CollapsesToSetDistAE P X S ↔
      ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ Metric.infDist (X k ω) S) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Pathwise limit into `S` implies distance to `S` tends to `0`. -/
theorem CollapsesToSetAE.collapsesToSetDistAE {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    {P : Measure Ω} {X : ℕ → Ω → E} {S : Set E} (h : CollapsesToSetAE P X S) :
    CollapsesToSetDistAE P X S := by
  filter_upwards [h] with ω ⟨s, hs, hlim⟩
  have hdist : Filter.Tendsto (fun k ↦ dist (X k ω) s) Filter.atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
    (fun k ↦ Metric.infDist_nonneg) (fun k ↦ Metric.infDist_le_dist_of_mem hs)

/-- For a singleton target set `{s}`, distance collapse is equivalent to point convergence to
`s`. -/
theorem collapsesToSetDistAE_singleton_iff {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (s : E) :
    CollapsesToSetDistAE P X {s} ↔ CollapsesToSetAE P X {s} := by
  constructor
  · intro h
    filter_upwards [h] with ω hω
    refine ⟨s, Set.mem_singleton s, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Metric.infDist_singleton] using hω
  · exact CollapsesToSetAE.collapsesToSetDistAE

/-- Enlarging the target set preserves `CollapsesToSetAE`. -/
theorem collapsesToSetAE_mono {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    {P : Measure Ω} {X : ℕ → Ω → E} {S T : Set E} (hST : S ⊆ T)
    (h : CollapsesToSetAE P X S) : CollapsesToSetAE P X T := by
  filter_upwards [h] with ω ⟨s, hs, hlim⟩
  exact ⟨s, hST hs, hlim⟩

/-- Collapse to `{0}` is equivalent to `CollapsesToZeroAE`. -/
theorem collapsesToSetAE_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) :
    CollapsesToSetAE P X {0} ↔ CollapsesToZeroAE P X := by
  simp [CollapsesToSetAE, CollapsesToZeroAE]

/-- Distance collapse to `{0}` is equivalent to `CollapsesToZeroAE`. -/
theorem collapsesToSetDistAE_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) :
    CollapsesToSetDistAE P X {0} ↔ CollapsesToZeroAE P X := by
  rw [collapsesToSetDistAE_singleton_iff, collapsesToSetAE_zero]

/-- Model collapse when the estimator range `R` is infinite: sample paths collapse almost surely
to a finite set `S`. -/
def IsModelCollapseInfiniteRange {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (R : Set E) : Prop :=
  R.Infinite ∧ ∃ S : Set E, S.Finite ∧ CollapsesToSetAE P X S

@[simp]
theorem isModelCollapseInfiniteRange_iff {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    (P : Measure Ω) (X : ℕ → Ω → E) (R : Set E) :
    IsModelCollapseInfiniteRange P X R ↔
      R.Infinite ∧ ∃ S : Set E, S.Finite ∧ CollapsesToSetAE P X S :=
  Iff.rfl

/-- Almost sure collapse to `0` implies infinite-range model collapse whenever the range `R` is
infinite. -/
theorem isModelCollapseInfiniteRange_of_collapsesToZeroAE {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {R : Set ℝ}
    (hR : R.Infinite) (h0 : CollapsesToZeroAE P X) :
    IsModelCollapseInfiniteRange P X R :=
  ⟨hR, {0}, Set.finite_singleton 0, (collapsesToSetAE_zero P X).mpr h0⟩

/-- Model collapse for a family of processes indexed by sample size `n` with finite estimator
ranges `R n`: sample paths collapse almost surely to subsets `S n ⊆ R n` whose cardinalities
satisfy `|S n| = o(|R n|)` as `n → ∞`. -/
def IsModelCollapseFiniteRange {E : Type*} [MetricSpace E]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, ℕ → Ω n → E)
    (R : ℕ → Finset E) (S : ℕ → Finset E) : Prop :=
  (∀ n, S n ⊆ R n) ∧
  (∀ n, CollapsesToSetAE (P n) (X n) (S n : Set E)) ∧
  ((fun n ↦ ((S n).card : ℝ)) =o[Filter.atTop] fun n ↦ ((R n).card : ℝ))

@[simp]
theorem isModelCollapseFiniteRange_iff {E : Type*} [MetricSpace E]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, ℕ → Ω n → E)
    (R : ℕ → Finset E) (S : ℕ → Finset E) :
    IsModelCollapseFiniteRange Ω P X R S ↔
      (∀ n, S n ⊆ R n) ∧
      (∀ n, CollapsesToSetAE (P n) (X n) (S n : Set E)) ∧
      ((fun n ↦ ((S n).card : ℝ)) =o[Filter.atTop] fun n ↦ ((R n).card : ℝ)) :=
  Iff.rfl

/-- Unified model collapse predicate for a parameter coordinate family `X` with ranges `R`:
collapse occurs if the coordinate converges to `0` almost surely, collapses to a finite set when
the range is infinite, or collapses to subsets of size `o(|R n|)` when the ranges are finite. -/
def IsModelCollapse (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, ℕ → Ω n → ℝ) (R : ℕ → Set ℝ) : Prop :=
  (∀ n, CollapsesToZeroAE (P n) (X n)) ∨
  (∀ n, IsModelCollapseInfiniteRange (P n) (X n) (R n)) ∨
  (∃ Rfin Sfin : ℕ → Finset ℝ,
    (∀ n, R n = (Rfin n : Set ℝ)) ∧ IsModelCollapseFiniteRange Ω P X Rfin Sfin)

@[simp]
theorem isModelCollapse_iff (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, ℕ → Ω n → ℝ) (R : ℕ → Set ℝ) :
    IsModelCollapse Ω P X R ↔
      (∀ n, CollapsesToZeroAE (P n) (X n)) ∨
      (∀ n, IsModelCollapseInfiniteRange (P n) (X n) (R n)) ∨
      (∃ Rfin Sfin : ℕ → Finset ℝ,
        (∀ n, R n = (Rfin n : Set ℝ)) ∧ IsModelCollapseFiniteRange Ω P X Rfin Sfin) :=
  Iff.rfl

/-- Collapse to `0` at every sample size implies `IsModelCollapse`. -/
theorem isModelCollapse_of_collapsesToZeroAE {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℝ} {R : ℕ → Set ℝ}
    (h : ∀ n, CollapsesToZeroAE (P n) (X n)) : IsModelCollapse Ω P X R :=
  Or.inl h

/-- Infinite-range finite-set collapse at every sample size implies `IsModelCollapse`. -/
theorem isModelCollapse_of_infiniteRange {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℝ} {R : ℕ → Set ℝ}
    (h : ∀ n, IsModelCollapseInfiniteRange (P n) (X n) (R n)) : IsModelCollapse Ω P X R :=
  Or.inr (Or.inl h)

/-- Finite-range `o(|R|)` collapse implies `IsModelCollapse`. -/
theorem isModelCollapse_of_finiteRange {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℝ} {R : ℕ → Set ℝ}
    {Rfin Sfin : ℕ → Finset ℝ} (hR : ∀ n, R n = (Rfin n : Set ℝ))
    (h : IsModelCollapseFiniteRange Ω P X Rfin Sfin) : IsModelCollapse Ω P X R :=
  Or.inr (Or.inr ⟨Rfin, Sfin, hR, h⟩)

end ModelCollapse

section SanityCheck

private theorem measure_pi_dirac {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (f : ∀ i, α i) :
    Measure.pi (fun i ↦ Measure.dirac (f i)) = Measure.dirac f := by
  refine Measure.pi_eq fun s hs ↦ ?_
  classical
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_apply,
    Set.mem_univ_pi, Pi.one_apply]
  by_cases h : ∀ i, f i ∈ s i
  · simp [h, Measure.dirac_apply' _ (hs _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hi (h' i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Measure.dirac_apply' _ (hs i), hi])).symm

/-- Bernoulli sampling kernel mapping `p ∈ [0, 1]` to `Ber(true, false, p)` on `Bool`. -/
def bernoulliSamplingKernel : Kernel unitInterval Bool where
  toFun p := bernoulliMeasure true false p
  measurable' := Measurable.bernoulliMeasure measurable_const measurable_const measurable_id

instance instIsMarkovKernelBernoulliSamplingKernel :
    IsMarkovKernel bernoulliSamplingKernel :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false _))⟩

@[simp]
theorem bernoulliSamplingKernel_apply (p : unitInterval) :
    bernoulliSamplingKernel p = bernoulliMeasure true false p := by
  unfold bernoulliSamplingKernel
  rfl

/-- Empirical mean estimator on `n + 1` Boolean samples valued in `unitInterval`. -/
def bernoulliEmpiricalEstimator (n : ℕ) (x : Fin (n + 1) → Bool) : unitInterval :=
  ⟨(∑ i : Fin (n + 1), if x i then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ),
    unitInterval.div_mem
      (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)
      (Nat.cast_nonneg _)
      (by
        calc
          ∑ i : Fin (n + 1), (if x i then (1 : ℝ) else 0)
            ≤ ∑ _ : Fin (n + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
          _ = ((n + 1 : ℕ) : ℝ) := by simp)⟩

theorem bernoulliEmpiricalEstimator_coe (n : ℕ) (x : Fin (n + 1) → Bool) :
    (bernoulliEmpiricalEstimator n x : ℝ) =
      (∑ i : Fin (n + 1), if x i then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) := by
  unfold bernoulliEmpiricalEstimator
  rfl

theorem measurable_bernoulliEmpiricalEstimator (n : ℕ) :
    Measurable (bernoulliEmpiricalEstimator n) :=
  Measurable.of_discrete

/-- Unbiasedness of the empirical mean estimator under `n + 1` i.i.d. Bernoulli draws. -/
theorem integral_bernoulliEmpiricalEstimator (n : ℕ) (p : unitInterval) :
    ∫ x, (bernoulliEmpiricalEstimator n x : ℝ)
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ bernoulliSamplingKernel p) = (p : ℝ) := by
  let μ : Measure (Fin (n + 1) → Bool) :=
    Measure.pi fun _ : Fin (n + 1) ↦ bernoulliSamplingKernel p
  have hterm : ∀ i : Fin (n + 1),
      ∫ x, (if x i then (1 : ℝ) else 0) ∂μ = (p : ℝ) := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ bernoulliSamplingKernel p) i
    change ∫ x, (fun b : Bool ↦ if b then (1 : ℝ) else 0) (Function.eval i x) ∂μ = (p : ℝ)
    have hm : AEStronglyMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (Measure.map (Function.eval i) μ) :=
      Measurable.of_discrete.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hm,
      hmp.map_eq, bernoulliSamplingKernel_apply, integral_bernoulliMeasure]
    simp
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Integrable (fun x : Fin (n + 1) → Bool ↦ if x i then (1 : ℝ) else 0) μ :=
    fun _ _ ↦ Integrable.of_finite
  simp_rw [bernoulliEmpiricalEstimator_coe]
  rw [integral_div, integral_finsetSum _ hint]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)

/-- Unbiasedness of the coordinate `p ↦ (p : ℝ)` under the Bernoulli recursive training
kernel. -/
theorem integral_bernoulliRecursiveKernel (n : ℕ) (p : unitInterval) :
    ∫ q, (q : ℝ) ∂recursiveTrainKernel (n + 1) bernoulliSamplingKernel
        (bernoulliEmpiricalEstimator n) (measurable_bernoulliEmpiricalEstimator n) p =
      (p : ℝ) := by
  rw [integral_recursiveTrainKernel (n + 1) bernoulliSamplingKernel
      (bernoulliEmpiricalEstimator n) (measurable_bernoulliEmpiricalEstimator n)
      measurable_subtype_coe p,
    integral_bernoulliEmpiricalEstimator]

/-- The Bernoulli recursive training process `k ↦ (Θ_k : ℝ)` is a martingale relative to
`Filtration.piLE`. -/
theorem martingale_bernoulliRecursiveTrainChain (n : ℕ) (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] :
    MeasureTheory.Martingale (fun k (ω : ℕ → unitInterval) ↦ ((ω k : unitInterval) : ℝ))
      Filtration.piLE
      (recursiveTrainChain ν (n + 1) bernoulliSamplingKernel
        (bernoulliEmpiricalEstimator n) (measurable_bernoulliEmpiricalEstimator n)) := by
  refine martingale_recursiveTrainChain ν (n + 1) bernoulliSamplingKernel
    (bernoulliEmpiricalEstimator n) (measurable_bernoulliEmpiricalEstimator n)
    measurable_subtype_coe (fun p ↦ p.2.1) ⟨1, fun p ↦ p.2.2⟩
    (integral_bernoulliEmpiricalEstimator n)

/-- The Bernoulli recursive training process converges almost surely along sample paths. -/
theorem ae_tendsto_bernoulliRecursiveTrainChain (n : ℕ) (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(recursiveTrainChain ν (n + 1) bernoulliSamplingKernel
        (bernoulliEmpiricalEstimator n) (measurable_bernoulliEmpiricalEstimator n)),
      ∃ c, Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 c) := by
  refine ae_tendsto_recursiveTrainChain ν (n + 1) bernoulliSamplingKernel
    (bernoulliEmpiricalEstimator n) (measurable_bernoulliEmpiricalEstimator n)
    measurable_subtype_coe (fun p ↦ p.2.1) ⟨1, fun p ↦ p.2.2⟩
    (integral_bernoulliEmpiricalEstimator n)

private theorem bernoulliTwoKernel_zero :
    recursiveTrainKernel 2 bernoulliSamplingKernel
        (bernoulliEmpiricalEstimator 1) (measurable_bernoulliEmpiricalEstimator 1) 0 =
      Measure.dirac 0 := by
  rw [recursiveTrainKernel_apply]
  have hpi : (Measure.pi fun _ : Fin 2 ↦ bernoulliSamplingKernel 0) =
      Measure.dirac (fun _ : Fin 2 ↦ false) := by
    simp only [bernoulliSamplingKernel_apply, bernoulliMeasure_zero]
    exact measure_pi_dirac (fun _ : Fin 2 ↦ false)
  rw [hpi, Measure.map_dirac' (measurable_bernoulliEmpiricalEstimator 1)]
  congr 1
  ext
  simp [bernoulliEmpiricalEstimator_coe]

private theorem bernoulliTwoKernel_one :
    recursiveTrainKernel 2 bernoulliSamplingKernel
        (bernoulliEmpiricalEstimator 1) (measurable_bernoulliEmpiricalEstimator 1) 1 =
      Measure.dirac 1 := by
  rw [recursiveTrainKernel_apply]
  have hpi : (Measure.pi fun _ : Fin 2 ↦ bernoulliSamplingKernel 1) =
      Measure.dirac (fun _ : Fin 2 ↦ true) := by
    simp only [bernoulliSamplingKernel_apply, bernoulliMeasure_one]
    exact measure_pi_dirac (fun _ : Fin 2 ↦ true)
  rw [hpi, Measure.map_dirac' (measurable_bernoulliEmpiricalEstimator 1)]
  congr 1
  ext
  simp [bernoulliEmpiricalEstimator_coe]

private theorem bernoulliTwoKernel_compl_endpoints_le (p : unitInterval) :
    recursiveTrainKernel 2 bernoulliSamplingKernel
        (bernoulliEmpiricalEstimator 1) (measurable_bernoulliEmpiricalEstimator 1) p
        ({(0 : unitInterval), 1}ᶜ) ≤ 1 / 2 := by
  let κ := recursiveTrainKernel 2 bernoulliSamplingKernel
    (bernoulliEmpiricalEstimator 1) (measurable_bernoulliEmpiricalEstimator 1)
  have hS : MeasurableSet ({(0 : unitInterval), 1} : Set unitInterval) :=
    (Set.toFinite _).measurableSet
  have hsub : ({(fun _ : Fin 2 ↦ false), (fun _ : Fin 2 ↦ true)} :
      Set (Fin 2 → Bool)) ⊆ (bernoulliEmpiricalEstimator 1) ⁻¹' {(0 : unitInterval), 1} := by
    rintro x (rfl | rfl)
    · left
      ext
      simp [bernoulliEmpiricalEstimator_coe]
    · right
      ext
      simp [bernoulliEmpiricalEstimator_coe]
  have hne : (fun _ : Fin 2 ↦ false) ≠ (fun _ : Fin 2 ↦ true) := by
    intro h
    have := congrFun h 0
    simp at this
  have hsum :
      (Measure.pi fun _ : Fin 2 ↦ bernoulliSamplingKernel p)
          {(fun _ : Fin 2 ↦ false), (fun _ : Fin 2 ↦ true)} =
        ENNReal.ofReal ((1 - (p : ℝ)) ^ 2 + (p : ℝ) ^ 2) := by
    rw [Set.insert_eq, measure_union (Set.disjoint_singleton.mpr hne)
      (measurableSet_singleton _), Measure.pi_singleton, Measure.pi_singleton]
    simp only [bernoulliSamplingKernel_apply]
    rw [bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) p
        (measurableSet_singleton false) (by decide) rfl,
      bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) p
        (measurableSet_singleton true) rfl (by decide)]
    simp only [Finset.prod_const, Finset.card_fin]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    rw [← ENNReal.coe_pow, ← ENNReal.coe_pow]
    have hcoeσ : ((unitInterval.toNNReal (unitInterval.symm p) ^ 2 : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal ((1 - (p : ℝ)) ^ 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      simp [unitInterval.coe_symm_eq]
    have hcoep : ((unitInterval.toNNReal p ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      simp
    rw [hcoeσ, hcoep, ← ENNReal.ofReal_add (pow_nonneg hp1 2) (pow_nonneg hp0 2)]
  have hreal : (1 / 2 : ℝ) ≤ (1 - (p : ℝ)) ^ 2 + (p : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hlower : (1 / 2 : ℝ≥0∞) ≤ κ p {(0 : unitInterval), 1} := by
    have h1 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    dsimp only [κ]
    rw [h1, recursiveTrainKernel_apply,
      Measure.map_apply (measurable_bernoulliEmpiricalEstimator 1) hS]
    refine le_trans (ENNReal.ofReal_le_ofReal hreal) ?_
    rw [← hsum]
    exact measure_mono hsub
  have huniv : κ p Set.univ = 1 := measure_univ
  rw [measure_compl hS (measure_ne_top (κ p) _), huniv]
  refine tsub_le_iff_left.mpr ?_
  calc
    (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
    _ ≤ κ p {(0 : unitInterval), 1} + 1 / 2 := add_le_add hlower le_rfl

/-- Non-vacuity check: the `n = 2` Bernoulli recursive training chain collapses almost surely to
`{0, 1}` for any initial probability distribution `ν`. -/
theorem collapsesToSetAE_bernoulliTwoSampleChain (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] :
    CollapsesToSetAE
      (recursiveTrainChain ν 2 bernoulliSamplingKernel
        (bernoulliEmpiricalEstimator 1) (measurable_bernoulliEmpiricalEstimator 1))
      (fun k (ω : ℕ → unitInterval) ↦ ((ω k : unitInterval) : ℝ))
      ({0, 1} : Set ℝ) := by
  let κ := recursiveTrainKernel 2 bernoulliSamplingKernel
    (bernoulliEmpiricalEstimator 1) (measurable_bernoulliEmpiricalEstimator 1)
  let P := recursiveTrainChain ν 2 bernoulliSamplingKernel
    (bernoulliEmpiricalEstimator 1) (measurable_bernoulliEmpiricalEstimator 1)
  let E : Set unitInterval := {0, 1}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  -- Once in `{0, 1}`, the chain remains constant almost surely.
  have habsorb : ∀ k : ℕ, ∀ᵐ ω ∂P, ω k ∈ E → ω (k + 1) = ω k := by
    intro k
    let Sbad : Set (unitInterval × unitInterval) :=
      {z | z.1 ∈ E ∧ z.2 ≠ z.1}
    have hSbad : MeasurableSet Sbad :=
      (hE.preimage measurable_fst).inter
        (measurableSet_eq_fun measurable_snd measurable_fst).compl
    have hpair : Measurable fun ω : ℕ → unitInterval ↦ (ω k, ω (k + 1)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
    have hnull : P {ω | ω k ∈ E ∧ ω (k + 1) ≠ ω k} = 0 := by
      have hpre : {ω : ℕ → unitInterval | ω k ∈ E ∧ ω (k + 1) ≠ ω k} =
          (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' Sbad := rfl
      dsimp only [P]
      rw [hpre, ← Measure.map_apply hpair hSbad, recursiveTrainChain_def,
        TauCeti.Probability.markovChainLaw_map_pair_succ ν κ k,
        Measure.compProd_apply hSbad]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSbad)).mpr ?_
      refine Eventually.of_forall fun p ↦ ?_
      dsimp only
      rw [Pi.zero_apply]
      by_cases hp0 : p = 0
      · subst hp0
        have hf0 : Prod.mk (0 : unitInterval) ⁻¹' Sbad = {(0 : unitInterval)}ᶜ := by
          ext q; simp [Sbad, E]
        rw [hf0, bernoulliTwoKernel_zero,
          Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        simp
      · by_cases hp1 : p = 1
        · subst hp1
          have hf1 : Prod.mk (1 : unitInterval) ⁻¹' Sbad = {(1 : unitInterval)}ᶜ := by
            ext q; simp [Sbad, E]
          rw [hf1, bernoulliTwoKernel_one,
            Measure.dirac_apply' _ (measurableSet_singleton _).compl]
          simp
        · have hfne : Prod.mk p ⁻¹' Sbad = ∅ := by
            ext q; simp [Sbad, E, hp0, hp1]
          rw [hfne, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    simpa [not_and, not_not] using hω
  -- The chain cannot avoid `{0, 1}` indefinitely.
  let B : ℕ → Set (ℕ → unitInterval) := fun m ↦ {ω | ∀ i ≤ m, ω i ∉ E}
  have hBm : ∀ m : ℕ, MeasurableSet[Filtration.piLE m] (B m) := by
    intro m
    have hset : B m = ⋂ i : Fin (m + 1), (fun ω : ℕ → unitInterval ↦ ω i.1) ⁻¹' Eᶜ := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2),
        fun h i hi ↦ h ⟨i, Nat.lt_succ_iff.mpr hi⟩⟩
    rw [hset]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact hE.compl.preimage
      ((Filtration.adapted_piLE i.1).mono
        (Filtration.piLE.mono (Nat.lt_succ_iff.mp i.2)) le_rfl)
  have hBprob : ∀ m : ℕ, P (B m) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    induction m with
    | zero =>
      simpa only [pow_zero] using (measure_mono (Set.subset_univ (B 0))).trans_eq measure_univ
    | succ m ih =>
      have hsucc : B (m + 1) = B m ∩ (fun ω : ℕ → unitInterval ↦ ω (m + 1)) ⁻¹' Eᶜ := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
        constructor
        · intro h
          exact ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (m + 1) le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.le_succ_iff_eq_or_le.mp hi with rfl | hi'
          · exact h2
          · exact h1 i hi'
      dsimp only [P]
      rw [hsucc, recursiveTrainChain_def,
        Measure.markovChainLaw_inter_preimage_eval_succ ν κ m (hBm m) hE.compl]
      calc
        ∫⁻ ω in B m, κ (ω m) Eᶜ ∂TauCeti.Probability.markovChainLaw ν κ
          ≤ ∫⁻ _ in B m, (1 / 2 : ℝ≥0∞) ∂TauCeti.Probability.markovChainLaw ν κ :=
            setLIntegral_mono_ae' (Filtration.piLE.le m (B m) (hBm m))
              (Eventually.of_forall fun ω _ ↦ bernoulliTwoKernel_compl_endpoints_le (ω m))
        _ = (1 / 2 : ℝ≥0∞) * P (B m) := by
            rw [setLIntegral_const]
            dsimp only [P, κ]
            rw [recursiveTrainChain_def]
        _ ≤ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m := mul_le_mul_right ih _
        _ = (1 / 2 : ℝ≥0∞) ^ (m + 1) := by rw [pow_succ']
  have havoid : P (⋂ m, B m) = 0 := by
    refine le_antisymm ?_ bot_le
    have htend : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m) Filter.atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact ge_of_tendsto htend
      (Eventually.of_forall fun m ↦ (measure_mono (Set.iInter_subset B m)).trans (hBprob m))
  have hhit : ∀ᵐ ω ∂P, ∃ m, ω m ∈ E := by
    have hcomp : (⋂ m, B m)ᶜ = {ω : ℕ → unitInterval | ∃ m, ω m ∈ E} := by
      ext ω
      simp only [B, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_not]
      exact ⟨fun ⟨_, m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, m, le_rfl, hm⟩⟩
    have hae : ∀ᵐ ω ∂P, ω ∈ (⋂ m, B m)ᶜ := compl_mem_ae_iff.mpr havoid
    rw [hcomp] at hae
    exact hae
  filter_upwards [hhit, ae_all_iff.mpr habsorb] with ω ⟨m, hm⟩ hstab
  have hconst : ∀ k ≥ m, ω k = ω m := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, hstab (m + d) (ih (Nat.le_add_right m d) ▸ hm),
        ih (Nat.le_add_right m d)]
  refine ⟨((ω m : unitInterval) : ℝ), ?_, ?_⟩
  · rcases hm with hm0 | hm1
    · left; simp [hm0]
    · right; simp [Set.mem_singleton_iff.mp hm1]
  · refine tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ ?_
    rw [hconst k hk]

end SanityCheck

end Papers.arxiv_2412_17646
