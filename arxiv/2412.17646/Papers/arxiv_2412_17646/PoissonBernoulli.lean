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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2412_17646.IteratedExp
public import Papers.arxiv_2412_17646.RecursiveTraining
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.Binomial.Measurability
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Poisson and Bernoulli Recursive Training Models

This module formalizes the Poisson and Bernoulli recursive training processes and their exact and
non-asymptotic collapse rates under standard Lean axioms.

## Main declarations
- Poisson recursive training model: `poissonSamplingKernel`, `poissonMLEstimator`,
  `poissonTrainKernel`, `poissonTrainChain`, `poissonCountKernel`, `poissonCountChain`,
  `scalePoisson`, `martingale_poissonCountChain`, `martingale_poissonTrainChain`,
  `poissonCountChain_eval_eq_zero`, `poissonTrainChain_eval_ne_zero`, `thm_poisson`,
  `collapsesToZeroAE_poissonTrainChain`,
  `poissonTrainChain_eval_ne_zero_lt_of_sample_complexity`.
- Bernoulli recursive training model: `bernoulliMLEstimator`, `bernoulliTrainKernel`,
  `bernoulliTrainChain`, `scaleBernoulli`, `bernoulliCountKernel`, `bernoulliCountChain`,
  `bernoulliCountChain_eval_add_eq_zero_bounds`, `th_discrete_main`, `th_discrete_main_tight`,
  `th_discrete_main_symm`, `th_discrete_main_tight_symm`.
- Bernoulli absorption and intermediate-state bounds: `bernoulliHarmonic_step`,
  `bernoulliHarmonic_init`, `collapsesToSetAE_bernoulliTrainChain`,
  `bernoulliTrainChain_tendsto_zero_and_one_real`, `bernoulliAbsorption_cond_zero`,
  `bernoulli_not_mem_zero_one_bounds`.

## Source correspondence
- `arXiv:2412.17646v1` (`content_arxiv.tex`):
  - Section 3.1 (`\label{th:discrete_main}`): `th_discrete_main`, `th_discrete_main_tight`,
    `th_discrete_main_symm`, `th_discrete_main_tight_symm`.
  - Section 3.2 (`\label{sec:poisson}`, `\label{thm:poisson}`, `\eqref{eq:poissonind}`,
    `\eqref{eq:poissonfinal}`): `martingale_poissonCountChain`, `martingale_poissonTrainChain`,
    `poissonCountChain_eval_eq_zero`, `poissonTrainChain_eval_ne_zero`, `thm_poisson`,
    `collapsesToZeroAE_poissonTrainChain`,
    `poissonTrainChain_eval_ne_zero_lt_of_sample_complexity`.
  - Appendix B.1 (`\label{sec:bernoulliabsorption}`): `bernoulliHarmonic_step`,
    `bernoulliHarmonic_init`, `collapsesToSetAE_bernoulliTrainChain`,
    `bernoulliTrainChain_tendsto_zero_and_one_real`, `bernoulliAbsorption_cond_zero`.
  - Appendix B.2 (`\label{sec:seddick}`): `bernoulli_not_mem_zero_one_bounds`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2412_17646

section SharedHelpers

private lemma integrable_and_integral_comp_kernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} (κ : Kernel α β) {f : β → ℝ}
    (hf : Measurable f) (hf_int : ∀ a, Integrable f (κ a))
    (hnorm : Integrable (fun a ↦ ∫ b, ‖f b‖ ∂κ a) μ) :
    Integrable f (κ ∘ₘ μ) ∧ ∫ b, f b ∂(κ ∘ₘ μ) = ∫ a, (∫ b, f b ∂κ a) ∂μ := by
  have hcomp : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [ProbabilityTheory.integrable_comp_iff hf.aestronglyMeasurable]
    simpa [Kernel.const_apply] using ⟨Eventually.of_forall hf_int, hnorm⟩
  refine ⟨by rwa [Measure.comp_eq_comp_const_apply], ?_⟩
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hcomp, Kernel.const_apply]

private lemma integrable_and_integral_markov_unbiased {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ a, 0 ≤ f a)
    (hker_int : ∀ a, Integrable f (κ a)) (hker_mean : ∀ a, ∫ b, f b ∂κ a = f a)
    (hν : Integrable f ν) (k : ℕ) :
    Integrable (fun ω : ℕ → α ↦ f (ω k)) (TauCeti.Probability.markovChainLaw ν κ) ∧
      ∫ ω, f (ω k) ∂TauCeti.Probability.markovChainLaw ν κ = ∫ a, f a ∂ν := by
  let P := TauCeti.Probability.markovChainLaw ν κ
  induction k with
  | zero =>
    have h0 := TauCeti.Probability.markovChainLaw_map_eval_zero ν κ
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp (h0.symm ▸ hν), ?_⟩
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable, h0]
  | succ k ih =>
    let μk : Measure α := P.map (fun ω ↦ ω k)
    have hμk : Integrable f μk :=
      (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mpr ih.1
    have hsucc := TauCeti.Probability.markovChainLaw_map_eval_succ ν κ k
    have hstep := integrable_and_integral_comp_kernel (μ := μk) κ hf hker_int
      (hμk.congr (Eventually.of_forall fun a ↦ by
        rw [show (fun b ↦ ‖f b‖) = f by ext b; rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn b)]]
        exact (hker_mean a).symm))
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply (k + 1)).aemeasurable).mp (hsucc.symm ▸ hstep.1), ?_⟩
    rw [← integral_map (measurable_pi_apply (k + 1)).aemeasurable hf.aestronglyMeasurable,
      hsucc, hstep.2]; simp_rw [hker_mean]
    rw [← integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable] at ih
    exact ih.2

private lemma martingale_markov_unbiased {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ a, 0 ≤ f a)
    (hker_int : ∀ a, Integrable f (κ a)) (hker_mean : ∀ a, ∫ b, f b ∂κ a = f a)
    (hν : Integrable f ν) :
    MeasureTheory.Martingale (fun k (ω : ℕ → α) ↦ f (ω k)) Filtration.piLE
      (TauCeti.Probability.markovChainLaw ν κ) := by
  refine martingale_nat
    (fun k ↦ hf.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE k))
    (fun k ↦ (integrable_and_integral_markov_unbiased ν κ hf hf_nn hker_int hker_mean hν k).1)
    fun k ↦ ?_
  let μk : Measure α := ((κ ^ k : Kernel α α) ∘ₘ ν)
  have hμk : Integrable f μk := by
    change Integrable f ((κ ^ k : Kernel α α) ∘ₘ ν)
    rw [← Measure.markovChainLaw_map_eval ν κ k]
    exact (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).mpr
      (integrable_and_integral_markov_unbiased ν κ hf hf_nn hker_int hker_mean hν k).1
  have hsi := (integrable_and_integral_markov_unbiased μk κ hf hf_nn hker_int hker_mean hμk 1).1
  filter_upwards [Measure.condExp_shift_iterate_markovChainLaw ν κ k hsi] with ω hω
  rw [show (fun x : ℕ → α ↦ f ((TauCeti.Probability.shift α)^[k] x 1)) =
      (fun x : ℕ → α ↦ f (x (k + 1))) by
      ext x; simp [TauCeti.Probability.shift_iterate_apply, Nat.add_comm],
    (integrable_and_integral_markov_unbiased _ κ hf hf_nn hker_int hker_mean
      (integrable_dirac (by simp)) 1).2, integral_dirac] at hω
  exact hω.symm

private lemma markovChainLaw_shift_one_map_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (x₀ : α) (κ : Kernel α α) [IsMarkovKernel κ]
    (η : Kernel β β) [IsMarkovKernel η] (ν₀ : Measure β) [IsFiniteMeasure ν₀]
    {g : β → α} (hg : Measurable g) (hinit : κ x₀ = ν₀.map g)
    (hcomm : ∀ b, (η b).map g = κ (g b)) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ).map (fun ω k ↦ ω (k + 1)) =
      (TauCeti.Probability.markovChainLaw ν₀ η).map (fun ω k ↦ g (ω k)) := by
  have hshift := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x₀) κ 1
  rw [TauCeti.Probability.shift_iterate_eq_reindex, pow_one,
    Measure.dirac_bind κ.measurable, hinit] at hshift
  exact hshift.trans (Measure.markovChainLaw_map_comp ν₀ η κ hg hcomm).symm

private lemma map_eval_succ_of_shift {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure (ℕ → α)} {Q : Measure (ℕ → β)} {g : β → α} (hg : Measurable g)
    (hshift : P.map (fun ω m ↦ ω (m + 1)) = Q.map (fun ω m ↦ g (ω m))) {k : ℕ} (hk : 1 ≤ k) :
    P.map (fun ω ↦ ω k) = (Q.map (fun ω ↦ ω (k - 1))).map g := by
  have hm1 : Measurable (fun (ω : ℕ → α) m ↦ ω (m + 1)) :=
    measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + 1)
  have hm2 : Measurable (fun (ω : ℕ → β) m ↦ g (ω m)) :=
    measurable_pi_iff.mpr fun m ↦ hg.comp (measurable_pi_apply m)
  have hev : Measurable (fun η : ℕ → α ↦ η (k - 1)) := measurable_pi_apply (k - 1)
  calc P.map (fun ω ↦ ω k)
      = P.map ((fun η : ℕ → α ↦ η (k - 1)) ∘ (fun ω m ↦ ω (m + 1))) := by
          congr 1; ext ω; simp [Nat.sub_add_cancel hk]
    _ = (P.map (fun ω m ↦ ω (m + 1))).map (fun η ↦ η (k - 1)) := (Measure.map_map hev hm1).symm
    _ = (Q.map (fun ω m ↦ g (ω m))).map (fun η ↦ η (k - 1)) := by rw [hshift]
    _ = Q.map ((fun η : ℕ → α ↦ η (k - 1)) ∘ (fun ω m ↦ g (ω m))) := Measure.map_map hev hm2
    _ = (Q.map (fun ω ↦ ω (k - 1))).map g := (Measure.map_map hg (measurable_pi_apply (k - 1))).symm

private lemma integrable_unit_exp {μ : Measure ℕ} [IsFiniteMeasure μ] (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun k : ℕ ↦ Real.exp (-(k : ℝ) * c)) μ :=
  ⟨Measurable.of_discrete.aestronglyMeasurable, .of_bounded (C := 1)
    (Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))⟩

private lemma markovChainLaw_ae_absorbing {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableEq α] (ν : Measure α) [SFinite ν] (κ : Kernel α α)
    [IsMarkovKernel κ] (E : Set α) (hE : MeasurableSet E)
    (hκ : ∀ x ∈ E, κ x = Measure.dirac x) (k : ℕ) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ, ω k ∈ E → ω (k + 1) = ω k := by
  let Sbad : Set (α × α) := {z | z.1 ∈ E ∧ z.2 ≠ z.1}
  have hSbad : MeasurableSet Sbad :=
    (hE.preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd measurable_fst).compl
  have hnull : TauCeti.Probability.markovChainLaw ν κ {ω | ω k ∈ E ∧ ω (k + 1) ≠ ω k} = 0 := by
    rw [show {ω : ℕ → α | ω k ∈ E ∧ ω (k + 1) ≠ ω k} = (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' Sbad from
        rfl,
      ← Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))) hSbad,
      TauCeti.Probability.markovChainLaw_map_pair_succ _ _ k, Measure.compProd_apply hSbad]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hSbad)).mpr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Pi.zero_apply]
    by_cases hx : x ∈ E
    · rw [show Prod.mk x ⁻¹' Sbad = {x}ᶜ by ext y; simp [Sbad, hx], hκ x hx,
        Measure.dirac_apply' _ (measurableSet_singleton x).compl]; simp
    · rw [show Prod.mk x ⁻¹' Sbad = ∅ by ext y; simp [Sbad, hx], measure_empty]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω; simpa [not_and, not_not] using hω

private lemma ae_eventually_const_of_absorbing_of_hit {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} {E : Set α} (hhit : ∀ᵐ ω ∂P, ∃ m, ω m ∈ E)
    (habsorb : ∀ k : ℕ, ∀ᵐ ω ∂P, ω k ∈ E → ω (k + 1) = ω k) :
    ∀ᵐ ω ∂P, ∃ m, ω m ∈ E ∧ ∀ k ≥ m, ω k = ω m := by
  filter_upwards [hhit, ae_all_iff.mpr habsorb] with ω ⟨m, hm⟩ hstab
  refine ⟨m, hm, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, hstab (m + d) (ih ▸ hm), ih]

end SharedHelpers

/-! ### 1. Poisson Recursive Training Model -/

section PoissonModel

/-- Sampling kernel mapping arrival rate `lam : ℝ≥0` to `poissonMeasure lam`. -/
def poissonSamplingKernel : Kernel ℝ≥0 ℕ where
  toFun lam := poissonMeasure lam
  measurable' := TauCeti.Probability.measurable_poissonMeasure
instance instIsMarkovKernelPoissonSamplingKernel : IsMarkovKernel poissonSamplingKernel :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (poissonMeasure _))⟩
@[simp] theorem poissonSamplingKernel_apply (lam : ℝ≥0) :
    poissonSamplingKernel lam = poissonMeasure lam := by unfold poissonSamplingKernel; rfl
/-- Maximum likelihood estimator `(x_1 + ... + x_n) / n` in `ℝ≥0` for `n` Poisson samples. -/
def poissonMLEstimator (n : ℕ) (x : Fin n → ℕ) : ℝ≥0 := ((∑ i : Fin n, x i : ℕ) : ℝ≥0) / (n : ℝ≥0)
@[simp] theorem poissonMLEstimator_apply (n : ℕ) (x : Fin n → ℕ) :
    poissonMLEstimator n x = ((∑ i : Fin n, x i : ℕ) : ℝ≥0) / (n : ℝ≥0) := by
  unfold poissonMLEstimator; rfl
theorem measurable_poissonMLEstimator (n : ℕ) : Measurable (poissonMLEstimator n) :=
  Measurable.of_discrete
/-- One-step transition kernel on `ℝ≥0` for Poisson recursive training with `n` samples. -/
def poissonTrainKernel (n : ℕ) : Kernel ℝ≥0 ℝ≥0 :=
  recursiveTrainKernel n poissonSamplingKernel (poissonMLEstimator n)
    (measurable_poissonMLEstimator n)
theorem poissonTrainKernel_def (n : ℕ) :
    poissonTrainKernel n = recursiveTrainKernel n poissonSamplingKernel (poissonMLEstimator n)
      (measurable_poissonMLEstimator n) := by unfold poissonTrainKernel; rfl
instance instIsMarkovKernelPoissonTrainKernel (n : ℕ) : IsMarkovKernel (poissonTrainKernel n) :=
  inferInstanceAs (IsMarkovKernel (recursiveTrainKernel n _ _ _))
@[simp] theorem poissonTrainKernel_apply (n : ℕ) (lam : ℝ≥0) :
    poissonTrainKernel n lam =
      (Measure.pi fun _ : Fin n ↦ poissonMeasure lam).map (poissonMLEstimator n) := by
  rw [poissonTrainKernel_def, recursiveTrainKernel_apply]; simp only [poissonSamplingKernel_apply]
/-- Scaling map `k ↦ (k : ℝ≥0) / (n : ℝ≥0)` embedding integer counts into `ℝ≥0`. -/
def scalePoisson (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n : ℝ≥0)
@[simp] theorem scalePoisson_apply (n k : ℕ) : scalePoisson n k = (k : ℝ≥0) / (n : ℝ≥0) := by
  unfold scalePoisson; rfl
theorem measurable_scalePoisson (n : ℕ) : Measurable (scalePoisson n) := Measurable.of_discrete
/-- One step of `poissonTrainKernel n` from `lam` has the law of `(1 / n) * Poisson(n * lam)`. -/
theorem poissonTrainKernel_eq_map_poissonMeasure (n : ℕ) (lam : ℝ≥0) :
    poissonTrainKernel n lam = (poissonMeasure ((n : ℝ≥0) * lam)).map (scalePoisson n) := by
  rw [poissonTrainKernel_apply]
  have hcomp : poissonMLEstimator n = scalePoisson n ∘ fun x : Fin n → ℕ ↦ ∑ i, x i := by
    ext x; simp [poissonMLEstimator_apply, scalePoisson_apply]
  rw [hcomp, ← Measure.map_map (measurable_scalePoisson n) Measurable.of_discrete,
    TauCeti.Probability.map_sum_pi_poissonMeasure]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
/-- `0` is an absorbing state of `poissonTrainKernel n`. -/
theorem poissonTrainKernel_zero (n : ℕ) : poissonTrainKernel n 0 = Measure.dirac 0 := by
  rw [poissonTrainKernel_eq_map_poissonMeasure, mul_zero,
    TauCeti.Probability.poissonMeasure_zero, Measure.map_dirac' (measurable_scalePoisson n)]
  simp [scalePoisson_apply]

/-- Path law on `ℕ → ℝ≥0` of the `n`-sample Poisson recursive training process started at `ν`. -/
def poissonTrainChain (ν : Measure ℝ≥0) (n : ℕ) : Measure (ℕ → ℝ≥0) :=
  recursiveTrainChain ν n poissonSamplingKernel (poissonMLEstimator n)
    (measurable_poissonMLEstimator n)
theorem poissonTrainChain_def (ν : Measure ℝ≥0) (n : ℕ) :
    poissonTrainChain ν n = recursiveTrainChain ν n poissonSamplingKernel
      (poissonMLEstimator n) (measurable_poissonMLEstimator n) := by unfold poissonTrainChain; rfl
private lemma poissonTrainChain_eq_markovChainLaw (ν : Measure ℝ≥0) (n : ℕ) :
    poissonTrainChain ν n = TauCeti.Probability.markovChainLaw ν (poissonTrainKernel n) :=
  recursiveTrainChain_def ν n poissonSamplingKernel _ _
instance instIsProbabilityMeasurePoissonTrainChain (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (n : ℕ) : IsProbabilityMeasure (poissonTrainChain ν n) := by
  rw [poissonTrainChain_def]; infer_instance
instance instIsFiniteMeasurePoissonTrainChain (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (poissonTrainChain ν n) := by rw [poissonTrainChain_def]; infer_instance
/-- Transition kernel on `ℕ` for the integer-valued Poisson count chain `N_{k+1} ~ Poisson(N_k)`. -/
def poissonCountKernel : Kernel ℕ ℕ where
  toFun l := poissonMeasure (l : ℝ≥0)
  measurable' := Measurable.of_discrete
instance instIsMarkovKernelPoissonCountKernel : IsMarkovKernel poissonCountKernel :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (poissonMeasure _))⟩
@[simp] theorem poissonCountKernel_apply (l : ℕ) :
    poissonCountKernel l = poissonMeasure (l : ℝ≥0) := by unfold poissonCountKernel; rfl
/-- `0` is an absorbing state of `poissonCountKernel`. -/
theorem poissonCountKernel_zero : poissonCountKernel 0 = Measure.dirac 0 := by
  rw [poissonCountKernel_apply, Nat.cast_zero, TauCeti.Probability.poissonMeasure_zero]
/-- Path law on `ℕ → ℕ` of the Poisson count Markov chain initialized at `ν`. -/
def poissonCountChain (ν : Measure ℕ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw ν poissonCountKernel
theorem poissonCountChain_def (ν : Measure ℕ) :
    poissonCountChain ν = TauCeti.Probability.markovChainLaw ν poissonCountKernel := by
  unfold poissonCountChain; rfl
instance instIsProbabilityMeasurePoissonCountChain (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (poissonCountChain ν) := by rw [poissonCountChain_def]; infer_instance
instance instIsFiniteMeasurePoissonCountChain (ν : Measure ℕ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (poissonCountChain ν) := by rw [poissonCountChain_def]; infer_instance
/-- Exact commutation between `poissonCountKernel` and `poissonTrainKernel n` for `1 ≤ n`. -/
theorem poissonCountKernel_map_scalePoisson {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (poissonCountKernel l).map (scalePoisson n) = poissonTrainKernel n (scalePoisson n l) := by
  rw [poissonCountKernel_apply, poissonTrainKernel_eq_map_poissonMeasure]
  congr 1; simp [scalePoisson_apply, mul_div_cancel₀ _ (by positivity : (n : ℝ≥0) ≠ 0)]
/-- Pushing forward `poissonCountChain ν₀` along `scalePoisson n` yields `poissonTrainChain`
started from `ν₀.map (scalePoisson n)` whenever `1 ≤ n`. -/
theorem poissonCountChain_map_scalePoisson (ν₀ : Measure ℕ) [IsFiniteMeasure ν₀]
    {n : ℕ} (hn : 1 ≤ n) :
    (poissonCountChain ν₀).map (fun η k ↦ scalePoisson n (η k)) =
      poissonTrainChain (ν₀.map (scalePoisson n)) n := by
  rw [poissonCountChain_def, poissonTrainChain_eq_markovChainLaw]
  exact Measure.markovChainLaw_map_comp ν₀ poissonCountKernel _ (measurable_scalePoisson n)
    (poissonCountKernel_map_scalePoisson hn)
/-- For `1 ≤ n` and `lam0 : ℝ≥0`, the shifted Poisson recursive training path `k ↦ Λ_{k + 1}` has
the law of `k ↦ (1 / n) * N_k` with `N_0 ~ Poisson(n * lam0)` and `N_{k+1} ~ Poisson(N_k)`. -/
theorem poissonTrainChain_shift_one_eq_map_poissonCountChain {n : ℕ} (hn : 1 ≤ n) (lam0 : ℝ≥0) :
    (poissonTrainChain (Measure.dirac lam0) n).map (fun ω k ↦ ω (k + 1)) =
      (poissonCountChain (poissonMeasure ((n : ℝ≥0) * lam0))).map
        (fun η k ↦ scalePoisson n (η k)) := by
  rw [poissonTrainChain_eq_markovChainLaw, poissonCountChain_def]
  exact markovChainLaw_shift_one_map_comp lam0 (poissonTrainKernel n) poissonCountKernel
    (poissonMeasure ((n : ℝ≥0) * lam0)) (measurable_scalePoisson n)
    (poissonTrainKernel_eq_map_poissonMeasure n lam0) (poissonCountKernel_map_scalePoisson hn)
/-- Marginal law of `Λ_k` at round `1 ≤ k` in `n`-sample Poisson recursive training (`1 ≤ n`). -/
theorem poissonTrainChain_map_eval_succ {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (lam0 : ℝ≥0) :
    (poissonTrainChain (Measure.dirac lam0) n).map (fun ω ↦ ω k) =
      ((poissonCountChain (poissonMeasure ((n : ℝ≥0) * lam0))).map (fun η ↦ η (k - 1))).map
        (scalePoisson n) :=
  map_eval_succ_of_shift (measurable_scalePoisson n)
    (poissonTrainChain_shift_one_eq_map_poissonCountChain hn lam0) hk
private lemma poissonCountKernel_integrable_and_mean (l : ℕ) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (poissonCountKernel l) ∧
      ∫ m : ℕ, (m : ℝ) ∂poissonCountKernel l = (l : ℝ) :=
  ⟨by rw [poissonCountKernel_apply]
      exact (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (l : ℝ≥0)
        zero_le_one).congr (Eventually.of_forall fun m ↦ by simp),
   by simp [poissonCountKernel_apply, TauCeti.Probability.integral_natCast_poissonMeasure]⟩
/-- Integrability and expectation `E[N_k] = E[N_0]` along `poissonCountChain`. -/
theorem integrable_and_integral_eval_poissonCountChain {ν : Measure ℕ}
    (hν : Integrable (fun l : ℕ ↦ (l : ℝ)) ν) (k : ℕ) :
    Integrable (fun η : ℕ → ℕ ↦ (η k : ℝ)) (poissonCountChain ν) ∧
      ∫ η, (η k : ℝ) ∂poissonCountChain ν = ∫ l, (l : ℝ) ∂ν := by
  rw [poissonCountChain_def]
  exact integrable_and_integral_markov_unbiased ν poissonCountKernel Measurable.of_discrete
    Nat.cast_nonneg (fun l ↦ (poissonCountKernel_integrable_and_mean l).1)
    (fun l ↦ (poissonCountKernel_integrable_and_mean l).2) hν k
/-- The Poisson count process `k ↦ (η k : ℝ)` is a nonnegative martingale relative to `piLE`. -/
theorem martingale_poissonCountChain {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hν : Integrable (fun l : ℕ ↦ (l : ℝ)) ν) :
    MeasureTheory.Martingale (fun k (η : ℕ → ℕ) ↦ (η k : ℝ)) Filtration.piLE
      (poissonCountChain ν) := by
  rw [poissonCountChain_def]
  exact martingale_markov_unbiased ν poissonCountKernel Measurable.of_discrete Nat.cast_nonneg
    (fun l ↦ (poissonCountKernel_integrable_and_mean l).1)
    (fun l ↦ (poissonCountKernel_integrable_and_mean l).2) hν
/-- Almost sure convergence of sample paths of `poissonCountChain`. -/
theorem ae_tendsto_poissonCountChain {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hν : Integrable (fun l : ℕ ↦ (l : ℝ)) ν) :
    ∀ᵐ η ∂poissonCountChain ν, ∃ c, Filter.Tendsto (fun k ↦ (η k : ℝ)) Filter.atTop (𝓝 c) := by
  let R : ℝ≥0 := ⟨∫ l, (l : ℝ) ∂ν, integral_nonneg fun l ↦ Nat.cast_nonneg l⟩
  refine (martingale_poissonCountChain hν).submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (b := (R : ℝ≥0∞)) (iSup_le fun k ↦ ?_) ENNReal.coe_lt_top)
  obtain ⟨hint, heq⟩ := integrable_and_integral_eval_poissonCountChain hν k
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    show ∫⁻ η, ‖(η k : ℝ)‖ₑ ∂poissonCountChain ν =
      ENNReal.ofReal (∫ η, (η k : ℝ) ∂poissonCountChain ν) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)], heq]
  exact (show ENNReal.ofReal (R : ℝ) = (R : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).le
private lemma poissonTrainKernel_integrable_and_mean {n : ℕ} (hn : 1 ≤ n) (lam : ℝ≥0) :
    Integrable (fun q : ℝ≥0 ↦ (q : ℝ)) (poissonTrainKernel n lam) ∧
      ∫ q : ℝ≥0, (q : ℝ) ∂poissonTrainKernel n lam = (lam : ℝ) := by
  rw [poissonTrainKernel_eq_map_poissonMeasure]
  refine ⟨(integrable_map_measure measurable_coe_nnreal_real.aestronglyMeasurable
      (measurable_scalePoisson n).aemeasurable).mpr ?_, ?_⟩
  · have hint := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      ((n : ℝ≥0) * lam) zero_le_one
    change Integrable (fun m : ℕ ↦ ((scalePoisson n m : ℝ≥0) : ℝ)) _
    rw [show (fun m : ℕ ↦ ((scalePoisson n m : ℝ≥0) : ℝ)) = fun m : ℕ ↦ (1 / (n : ℝ)) * (m : ℝ) by
      ext m; simp [scalePoisson_apply, div_eq_mul_inv, mul_comm]]
    exact (hint.congr (Eventually.of_forall fun m ↦ by simp)).const_mul _
  · rw [integral_map (measurable_scalePoisson n).aemeasurable
      measurable_coe_nnreal_real.aestronglyMeasurable]
    simp_rw [show (fun m : ℕ ↦ ((scalePoisson n m : ℝ≥0) : ℝ)) =
        fun m : ℕ ↦ (m : ℝ) / (n : ℝ) by ext m; simp [scalePoisson_apply],
      integral_div, TauCeti.Probability.integral_natCast_poissonMeasure,
      NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)
/-- Integrability and unbiased expectation `E[Λ_k] = E[Λ_0]` along `poissonTrainChain`. -/
theorem integrable_and_integral_eval_poissonTrainChain {n : ℕ} (hn : 1 ≤ n)
    {ν : Measure ℝ≥0} (hν : Integrable (fun lam : ℝ≥0 ↦ (lam : ℝ)) ν)
    (k : ℕ) :
    Integrable (fun ω : ℕ → ℝ≥0 ↦ (ω k : ℝ)) (poissonTrainChain ν n) ∧
      ∫ ω, (ω k : ℝ) ∂poissonTrainChain ν n = ∫ lam, (lam : ℝ) ∂ν := by
  rw [poissonTrainChain_eq_markovChainLaw]
  exact integrable_and_integral_markov_unbiased ν (poissonTrainKernel n)
    measurable_coe_nnreal_real NNReal.coe_nonneg
    (fun lam ↦ (poissonTrainKernel_integrable_and_mean hn lam).1)
    (fun lam ↦ (poissonTrainKernel_integrable_and_mean hn lam).2) hν k
/-- For `1 ≤ n`, `k ↦ (Λ_k : ℝ)` is a nonnegative martingale along `poissonTrainChain`. -/
theorem martingale_poissonTrainChain {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℝ≥0} [IsFiniteMeasure ν]
    (hν : Integrable (fun lam : ℝ≥0 ↦ (lam : ℝ)) ν) :
    MeasureTheory.Martingale (fun k (ω : ℕ → ℝ≥0) ↦ (ω k : ℝ)) Filtration.piLE
      (poissonTrainChain ν n) := by
  rw [poissonTrainChain_eq_markovChainLaw]
  exact martingale_markov_unbiased ν (poissonTrainKernel n) measurable_coe_nnreal_real
    NNReal.coe_nonneg (fun lam ↦ (poissonTrainKernel_integrable_and_mean hn lam).1)
    (fun lam ↦ (poissonTrainKernel_integrable_and_mean hn lam).2) hν
private lemma integral_exp_neg_mul_poissonMeasure (r : ℝ≥0) (c : ℝ) :
    ∫ k : ℕ, Real.exp (-(k : ℝ) * c) ∂poissonMeasure r =
      Real.exp (-(r : ℝ) * (1 - Real.exp (-c))) := by
  rw [integral_poissonMeasure r (fun k : ℕ ↦ Real.exp (-(k : ℝ) * c)),
    show (fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) •
        Real.exp (-(k : ℝ) * c)) = fun k : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) * (Real.exp (-c)) ^ k by
      ext k; rw [smul_eq_mul, ← Real.exp_nat_mul]; congr 2; ring,
    (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp (-c))).tsum_eq]
  congr 1; ring
/-- Induction formula `\eqref{eq:poissonind}`: for `d : ℕ` and `1 ≤ j`,
`P(N_{d + j} = 0) = E[exp(-N_d * g_j)]` under `poissonCountChain ν`. -/
theorem poissonCountChain_eval_add_eq_zero {ν : Measure ℕ} [IsFiniteMeasure ν]
    (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (poissonCountChain ν).real {η | η (d + j) = 0} =
      ∫ l : ℕ, Real.exp (-(l : ℝ) * gSeq j) ∂((poissonCountChain ν).map (fun η ↦ η d)) := by
  induction j, hj using Nat.le_induction generalizing d with
  | base =>
    let μd := (poissonCountChain ν).map (fun η ↦ η d)
    have hmap : (poissonCountChain ν).map (fun η ↦ η (d + 1)) = poissonCountKernel ∘ₘ μd := by
      rw [poissonCountChain_def]; exact TauCeti.Probability.markovChainLaw_map_eval_succ _ _ d
    rw [show (poissonCountChain ν).real {η | η (d + 1) = 0} =
          ((poissonCountChain ν).map (fun η ↦ η (d + 1))).real {0} from
        (map_measureReal_apply (measurable_pi_apply (d + 1)) (measurableSet_singleton 0)).symm,
      hmap, Measure.real, Measure.bind_apply (measurableSet_singleton 0)
        poissonCountKernel.measurable.aemeasurable,
      show ∫⁻ l : ℕ, poissonCountKernel l {0} ∂μd =
          ∫⁻ l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ) * gSeq 1)) ∂μd from
        lintegral_congr fun l ↦ by
          rw [poissonCountKernel_apply, poissonMeasure_singleton (l : ℝ≥0) 0]; simp [gSeq_one],
      ← ofReal_integral_eq_lintegral_ofReal (integrable_unit_exp (gSeq 1) (gSeq_nonneg 1))
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  | succ j hj ih =>
    rw [show d + (j + 1) = (d + 1) + j by omega, ih (d + 1)]
    let μd := (poissonCountChain ν).map (fun η ↦ η d)
    have hmap : (poissonCountChain ν).map (fun η ↦ η (d + 1)) = poissonCountKernel ∘ₘ μd := by
      rw [poissonCountChain_def]; exact TauCeti.Probability.markovChainLaw_map_eval_succ _ _ d
    have hstep := integrable_and_integral_comp_kernel (μ := μd) poissonCountKernel
      (f := fun k : ℕ ↦ Real.exp (-(k : ℝ) * gSeq j)) Measurable.of_discrete
      (fun _ ↦ integrable_unit_exp (gSeq j) (gSeq_nonneg j))
      ⟨Measurable.of_discrete.aestronglyMeasurable, .of_bounded (C := 1)
        (Eventually.of_forall fun l ↦ by
          simpa only [probReal_univ, mul_one] using
            norm_integral_le_of_norm_le_const (μ := poissonCountKernel l)
              (f := fun k : ℕ ↦ ‖Real.exp (-(k : ℝ) * gSeq j)‖) (C := 1)
              (Eventually.of_forall fun k ↦ by
                rw [norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_one_iff.mpr
                  (by nlinarith [Nat.cast_nonneg (α := ℝ) k, gSeq_nonneg j])))⟩
    rw [hmap, hstep.2]
    refine integral_congr_ae (Eventually.of_forall fun l ↦ ?_)
    dsimp only; rw [poissonCountKernel_apply, integral_exp_neg_mul_poissonMeasure,
      NNReal.coe_natCast, gSeq_succ_of_pos hj]
/-- Exact formula `\eqref{eq:poissonfinal}` for `poissonCountChain (poissonMeasure r)` at `1 ≤ k`:
`P(N_{k - 1} = 0) = exp(-r * g_k)`. -/
theorem poissonCountChain_eval_eq_zero (r : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    (poissonCountChain (poissonMeasure r)).real {η | η (k - 1) = 0} =
      Real.exp (-(r : ℝ) * gSeq k) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, gSeq_one, mul_one]
    rw [show {η : ℕ → ℕ | η 0 = 0} = (fun η ↦ η 0) ⁻¹' {0} from rfl,
      ← map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      poissonCountChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
    exact TauCeti.Probability.poissonMeasure_real_singleton_zero r
  · have hpos : 1 ≤ k - 1 := by omega
    have h1 := poissonCountChain_eval_add_eq_zero (ν := poissonMeasure r) 0 hpos
    rw [zero_add, poissonCountChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero] at h1
    rw [poissonCountChain_def, h1, integral_exp_neg_mul_poissonMeasure r (gSeq (k - 1)),
      ← gSeq_succ_of_pos hpos, Nat.sub_add_cancel hk]
/-- Exact zero-absorption probability `Pr(Λ_k = 0) = exp(-n * lam0 * g_k)` in `n`-sample Poisson
recursive training (`1 ≤ n`, `1 ≤ k`). -/
theorem poissonTrainChain_eval_eq_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (lam0 : ℝ≥0) :
    (poissonTrainChain (Measure.dirac lam0) n).real {ω | ω k = 0} =
      Real.exp (-(n : ℝ) * (lam0 : ℝ) * gSeq k) := by
  have hn0 : (n : ℝ≥0) ≠ 0 := by positivity
  rw [show {ω : ℕ → ℝ≥0 | ω k = 0} = (fun ω ↦ ω k) ⁻¹' {0} from rfl,
    ← map_measureReal_apply (measurable_pi_apply k) (measurableSet_singleton 0),
    poissonTrainChain_map_eval_succ hn hk lam0,
    map_measureReal_apply (measurable_scalePoisson n) (measurableSet_singleton 0),
    show scalePoisson n ⁻¹' ({0} : Set ℝ≥0) = {0} by ext l; simp [scalePoisson_apply, hn0],
    map_measureReal_apply (measurable_pi_apply (k - 1)) (measurableSet_singleton 0)]
  change (poissonCountChain (poissonMeasure ((n : ℝ≥0) * lam0))).real {η | η (k - 1) = 0} = _
  rw [poissonCountChain_eval_eq_zero ((n : ℝ≥0) * lam0) hk]; congr 1; push_cast; ring
/-- Exact non-collapse probability `Pr(Λ_k ≠ 0) = 1 - exp(-n * lam0 * g_k)` (`1 ≤ n`, `1 ≤ k`). -/
theorem poissonTrainChain_eval_ne_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (lam0 : ℝ≥0) :
    (poissonTrainChain (Measure.dirac lam0) n).real {ω | ω k ≠ 0} =
      1 - Real.exp (-(n : ℝ) * (lam0 : ℝ) * gSeq k) := by
  have hm : MeasurableSet {ω : ℕ → ℝ≥0 | ω k = 0} :=
    (measurable_pi_apply k) (measurableSet_singleton 0)
  rw [show {ω : ℕ → ℝ≥0 | ω k ≠ 0} = {ω : ℕ → ℝ≥0 | ω k = 0}ᶜ from rfl,
    probReal_compl_eq_one_sub hm, poissonTrainChain_eval_eq_zero hn hk lam0]
/-- **Theorem 2 (`thm:poisson`)**: For `n`-sample Poisson recursive training with `1 ≤ n` and
initial parameter `lam0 : ℝ≥0`, at every round `1 ≤ k`,
`1 - exp(-n * lam0 / k) ≤ Pr(Λ_k ≠ 0) ≤ 1 - exp(-3 * n * lam0 / k)`. -/
theorem thm_poisson {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (lam0 : ℝ≥0) :
    1 - Real.exp (-(n : ℝ) * (lam0 : ℝ) / (k : ℝ)) ≤
        (poissonTrainChain (Measure.dirac lam0) n).real {ω | ω k ≠ 0} ∧
      (poissonTrainChain (Measure.dirac lam0) n).real {ω | ω k ≠ 0} ≤
        1 - Real.exp (-3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ)) := by
  rw [poissonTrainChain_eval_ne_zero hn hk lam0]
  obtain ⟨hlo, hhi⟩ := lemma_poisson1 hk; have hc : 0 ≤ (n : ℝ) * (lam0 : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := neg_le_neg (mul_le_mul_of_nonneg_left hlo hc)
    linarith [Real.exp_le_exp.mpr (by linarith [show -(n : ℝ) * (lam0 : ℝ) / (k : ℝ) =
      -((n : ℝ) * (lam0 : ℝ) * (1 / (k : ℝ))) by ring] :
      -(n : ℝ) * (lam0 : ℝ) * gSeq k ≤ -(n : ℝ) * (lam0 : ℝ) / (k : ℝ))]
  · have h2 := neg_le_neg (mul_le_mul_of_nonneg_left hhi hc)
    linarith [Real.exp_le_exp.mpr (by linarith [show -3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ) =
      -((n : ℝ) * (lam0 : ℝ) * (3 / (k : ℝ))) by ring] :
      -3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ) ≤ -(n : ℝ) * (lam0 : ℝ) * gSeq k)]
/-- Almost sure collapse of the `n`-sample Poisson recursive training process to `0` (`1 ≤ n`). -/
theorem collapsesToZeroAE_poissonTrainChain {n : ℕ} (hn : 1 ≤ n) (lam0 : ℝ≥0) :
    CollapsesToZeroAE (poissonTrainChain (Measure.dirac lam0) n)
      (fun k (ω : ℕ → ℝ≥0) ↦ ((ω k : ℝ≥0) : ℝ)) := by
  rw [collapsesToZeroAE_iff]
  let P := poissonTrainChain (Measure.dirac lam0) n
  have habsorb : ∀ k : ℕ, ∀ᵐ ω ∂P, ω k ∈ ({0} : Set ℝ≥0) → ω (k + 1) = ω k := fun k ↦ by
    have h := markovChainLaw_ae_absorbing (Measure.dirac lam0) (poissonTrainKernel n)
      ({0} : Set ℝ≥0) (measurableSet_singleton 0)
      (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, poissonTrainKernel_zero]) k
    rwa [← poissonTrainChain_eq_markovChainLaw] at h
  have hlim : Filter.Tendsto (fun k : ℕ ↦ P {ω | ω k ≠ 0}) Filter.atTop (𝓝 0) := by
    have hg : Filter.Tendsto gSeq Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        (Eventually.of_forall gSeq_nonneg)
        (by filter_upwards [eventually_ge_atTop 1] with k hk using (lemma_poisson1 hk).2)
    have hreal : Filter.Tendsto
        (fun k : ℕ ↦ 1 - Real.exp (-(n : ℝ) * (lam0 : ℝ) * gSeq k)) Filter.atTop (𝓝 0) := by
      have hc := Real.continuous_exp.tendsto 0; rw [Real.exp_zero] at hc
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hc.comp (by simpa using hg.const_mul (-(n : ℝ) * (lam0 : ℝ))))
    have hofReal := ENNReal.tendsto_ofReal hreal; simp only [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr' ?_; filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [P]; rw [← poissonTrainChain_eval_ne_zero hn hk lam0, ofReal_measureReal]
  have havoid : P (⋂ k : ℕ, {ω : ℕ → ℝ≥0 | ω k ≠ 0}) = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun k ↦
      measure_mono (Set.iInter_subset (fun m ↦ {ω : ℕ → ℝ≥0 | ω m ≠ 0}) k))) bot_le
  have hhit : ∀ᵐ ω ∂P, ∃ m, ω m ∈ ({0} : Set ℝ≥0) := by
    have hae := compl_mem_ae_iff.mpr havoid
    rwa [show (⋂ k : ℕ, {ω : ℕ → ℝ≥0 | ω k ≠ 0})ᶜ =
      {ω : ℕ → ℝ≥0 | ∃ m, ω m ∈ ({0} : Set ℝ≥0)} by ext ω; simp] at hae
  filter_upwards [ae_eventually_const_of_absorbing_of_hit hhit habsorb] with ω ⟨m, hm, hconst⟩
  exact tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ by
    rw [hconst k hk, Set.mem_singleton_iff.mp hm]; rfl
/-- Sample complexity bound for Poisson recursive training: if `0 < δ < 1` and
`k > 3 * n * lam0 / log(1 / (1 - δ))`, then `Pr(Λ_k ≠ 0) < δ`. -/
theorem poissonTrainChain_eval_ne_zero_lt_of_sample_complexity {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (lam0 : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk_gt : 3 * (n : ℝ) * (lam0 : ℝ) / Real.log (1 / (1 - δ)) < (k : ℝ)) :
    (poissonTrainChain (Measure.dirac lam0) n).real {ω | ω k ≠ 0} < δ := by
  have hupper := (thm_poisson hn hk lam0).2
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlog : 0 < Real.log (1 / (1 - δ)) := Real.log_pos ((one_lt_div h1δ).mpr (sub_lt_self 1 hδ0))
  have hdiv : 3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ) < Real.log (1 / (1 - δ)) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < k)).mpr (by linarith [(div_lt_iff₀ hlog).mp hk_gt])
  have hneg : -Real.log (1 / (1 - δ)) < -3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ) := by
    linarith [neg_lt_neg hdiv, show -(3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ)) =
      -3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ) by ring]
  have hexp : 1 - δ < Real.exp (-3 * (n : ℝ) * (lam0 : ℝ) / (k : ℝ)) := by
    rw [← Real.exp_log h1δ, show Real.log (1 - δ) = -Real.log (1 / (1 - δ)) by
      rw [one_div, Real.log_inv, neg_neg]]
    exact Real.exp_lt_exp.mpr hneg
  linarith

end PoissonModel

/-! ### 2. Bernoulli Recursive Training Model and Theorem 1 -/

section BernoulliModel

/-- Maximum likelihood estimator `(x_1 + ... + x_n) / n` in `unitInterval` for `n` Boolean
samples (totalized to `0` when `n = 0`). -/
def bernoulliMLEstimator (n : ℕ) (x : Fin n → Bool) : unitInterval :=
  ⟨(∑ i : Fin n, if x i then (1 : ℝ) else 0) / (n : ℝ),
    unitInterval.div_mem (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (Nat.cast_nonneg n) (by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ if x i then (1 : ℝ) else 0) 1
          fun _ _ ↦ by split_ifs <;> norm_num)⟩
@[simp] theorem bernoulliMLEstimator_coe (n : ℕ) (x : Fin n → Bool) :
    (bernoulliMLEstimator n x : ℝ) = (∑ i : Fin n, if x i then (1 : ℝ) else 0) / (n : ℝ) := by
  unfold bernoulliMLEstimator; rfl
theorem measurable_bernoulliMLEstimator (n : ℕ) : Measurable (bernoulliMLEstimator n) :=
  Measurable.of_discrete

/-- One-step transition kernel on `unitInterval` for `n`-sample Bernoulli recursive training. -/
def bernoulliTrainKernel (n : ℕ) : Kernel unitInterval unitInterval :=
  recursiveTrainKernel n bernoulliSamplingKernel (bernoulliMLEstimator n)
    (measurable_bernoulliMLEstimator n)
theorem bernoulliTrainKernel_def (n : ℕ) :
    bernoulliTrainKernel n = recursiveTrainKernel n bernoulliSamplingKernel
      (bernoulliMLEstimator n) (measurable_bernoulliMLEstimator n) := by
  unfold bernoulliTrainKernel; rfl
instance instIsMarkovKernelBernoulliTrainKernel (n : ℕ) :
    IsMarkovKernel (bernoulliTrainKernel n) :=
  inferInstanceAs (IsMarkovKernel (recursiveTrainKernel n _ _ _))
@[simp] theorem bernoulliTrainKernel_apply (n : ℕ) (p : unitInterval) :
    bernoulliTrainKernel n p =
      (Measure.pi fun _ : Fin n ↦ bernoulliSamplingKernel p).map (bernoulliMLEstimator n) := by
  rw [bernoulliTrainKernel_def, recursiveTrainKernel_apply]

/-- Scaling map `i ↦ min ((i : ℝ) / n) 1` embedding integer counts into `unitInterval`. -/
def scaleBernoulli (n i : ℕ) : unitInterval :=
  ⟨min ((i : ℝ) / (n : ℝ)) 1,
    le_min (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n)) zero_le_one, min_le_right _ _⟩
@[simp] theorem scaleBernoulli_coe (n i : ℕ) :
    (scaleBernoulli n i : ℝ) = min ((i : ℝ) / (n : ℝ)) 1 := by unfold scaleBernoulli; rfl
theorem scaleBernoulli_coe_of_le {n i : ℕ} (hi : i ≤ n) :
    (scaleBernoulli n i : ℝ) = (i : ℝ) / (n : ℝ) := by
  rw [scaleBernoulli_coe, min_eq_left]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hi)
theorem measurable_scaleBernoulli (n : ℕ) : Measurable (scaleBernoulli n) := Measurable.of_discrete
@[simp] theorem scaleBernoulli_zero (n : ℕ) : scaleBernoulli n 0 = 0 := by ext; simp
theorem scaleBernoulli_self {n : ℕ} (hn : 1 ≤ n) : scaleBernoulli n n = 1 := by
  apply Subtype.ext; simp [div_self (by positivity : (n : ℝ) ≠ 0)]

/-- One step of `bernoulliTrainKernel n` from `p` has the law of `(1 / n) * Binomial(n, p)`. -/
theorem bernoulliTrainKernel_eq_map_binomial (n : ℕ) (p : unitInterval) :
    bernoulliTrainKernel n p = (binomial n p).map (scaleBernoulli n) := by
  rw [bernoulliTrainKernel_apply]
  let μ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernoulliSamplingKernel p
  let X : Fin n → (Fin n → Bool) → ℕ := fun i x ↦ if x i then 1 else 0
  have hindep : iIndepFun X μ := by
    simpa [μ, X] using iIndepFun_pi (μ := fun _ : Fin n ↦ bernoulliSamplingKernel p)
      (X := fun (_ : Fin n) (b : Bool) ↦ if b then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hlaw : ∀ i : Fin n, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p) μ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ bernoulliSamplingKernel p) i
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    rw [show X i = (fun b : Bool ↦ if b then (1 : ℕ) else 0) ∘ Function.eval i from rfl,
      ← Measure.map_map Measurable.of_discrete hmp.measurable, hmp.map_eq,
      bernoulliSamplingKernel_apply,
      map_bernoulliMeasure true false (fun b : Bool ↦ if b then (1 : ℕ) else 0) p]; rfl
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw
  simp only [Fintype.card_fin] at hsum
  have hcomp : bernoulliMLEstimator n = scaleBernoulli n ∘ fun x : Fin n → Bool ↦ ∑ i, X i x := by
    ext x
    have hsum_le : ∑ i : Fin n, X i x ≤ n := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ X i x) 1 fun i _ ↦ by
        dsimp [X]; split_ifs <;> norm_num
    have hcast : ((∑ i : Fin n, X i x : ℕ) : ℝ) = ∑ i : Fin n, if x i then (1 : ℝ) else 0 := by
      simp only [X, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [Function.comp_apply, scaleBernoulli_coe_of_le hsum_le, bernoulliMLEstimator_coe, hcast]
  rw [hcomp, ← Measure.map_map (measurable_scaleBernoulli n) Measurable.of_discrete, hsum.map_eq]

/-- Path law on `ℕ → unitInterval` of `n`-sample Bernoulli recursive training started at `ν`. -/
def bernoulliTrainChain (ν : Measure unitInterval) (n : ℕ) : Measure (ℕ → unitInterval) :=
  recursiveTrainChain ν n bernoulliSamplingKernel (bernoulliMLEstimator n)
    (measurable_bernoulliMLEstimator n)
theorem bernoulliTrainChain_def (ν : Measure unitInterval) (n : ℕ) :
    bernoulliTrainChain ν n = recursiveTrainChain ν n bernoulliSamplingKernel
      (bernoulliMLEstimator n) (measurable_bernoulliMLEstimator n) := by
  unfold bernoulliTrainChain; rfl
private lemma bernoulliTrainChain_eq_markovChainLaw (ν : Measure unitInterval) (n : ℕ) :
    bernoulliTrainChain ν n = TauCeti.Probability.markovChainLaw ν (bernoulliTrainKernel n) :=
  recursiveTrainChain_def ν n bernoulliSamplingKernel _ _
instance instIsProbabilityMeasureBernoulliTrainChain (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] (n : ℕ) : IsProbabilityMeasure (bernoulliTrainChain ν n) := by
  rw [bernoulliTrainChain_def]; infer_instance
instance instIsFiniteMeasureBernoulliTrainChain (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (n : ℕ) : IsFiniteMeasure (bernoulliTrainChain ν n) := by
  rw [bernoulliTrainChain_def]; infer_instance

/-- Transition kernel on `ℕ` for the Bernoulli count chain `n P_{k+1} ~ Binomial(n, P_k)`. -/
def bernoulliCountKernel (n : ℕ) : Kernel ℕ ℕ where
  toFun i := binomial n (scaleBernoulli n i)
  measurable' := Measurable.of_discrete
instance instIsMarkovKernelBernoulliCountKernel (n : ℕ) :
    IsMarkovKernel (bernoulliCountKernel n) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (binomial n _))⟩
@[simp] theorem bernoulliCountKernel_apply (n i : ℕ) :
    bernoulliCountKernel n i = binomial n (scaleBernoulli n i) := by
  unfold bernoulliCountKernel; rfl

/-- `0` is an absorbing state of `bernoulliCountKernel n`. -/
theorem bernoulliCountKernel_zero (n : ℕ) : bernoulliCountKernel n 0 = Measure.dirac 0 := by
  rw [bernoulliCountKernel_apply, scaleBernoulli_zero, binomial_eq_sum_dirac,
    Finset.sum_eq_single 0] <;> simp_all

/-- `n` is an absorbing state of `bernoulliCountKernel n` for `1 ≤ n`. -/
theorem bernoulliCountKernel_self {n : ℕ} (hn : 1 ≤ n) :
    bernoulliCountKernel n n = Measure.dirac n := by
  rw [bernoulliCountKernel_apply, scaleBernoulli_self hn, binomial_eq_sum_dirac,
    Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    simp [Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Finset.mem_Iic.mp hk) hkn)]
  · simp

/-- Commutation between `bernoulliCountKernel n` and `bernoulliTrainKernel n`. -/
theorem bernoulliCountKernel_map_scaleBernoulli (n i : ℕ) :
    (bernoulliCountKernel n i).map (scaleBernoulli n) =
      bernoulliTrainKernel n (scaleBernoulli n i) := by
  rw [bernoulliCountKernel_apply, bernoulliTrainKernel_eq_map_binomial]

/-- `0` is an absorbing state of `bernoulliTrainKernel n`. -/
theorem bernoulliTrainKernel_zero (n : ℕ) : bernoulliTrainKernel n 0 = Measure.dirac 0 := by
  rw [← scaleBernoulli_zero n, ← bernoulliCountKernel_map_scaleBernoulli,
    bernoulliCountKernel_zero, Measure.map_dirac' (measurable_scaleBernoulli n)]

/-- `1` is an absorbing state of `bernoulliTrainKernel n` for `1 ≤ n`. -/
theorem bernoulliTrainKernel_one {n : ℕ} (hn : 1 ≤ n) :
    bernoulliTrainKernel n 1 = Measure.dirac 1 := by
  rw [← scaleBernoulli_self hn, ← bernoulliCountKernel_map_scaleBernoulli,
    bernoulliCountKernel_self hn, Measure.map_dirac' (measurable_scaleBernoulli n)]

/-- Path law on `ℕ → ℕ` of the integer-valued Bernoulli count Markov chain initialized at `ν`. -/
def bernoulliCountChain (n : ℕ) (ν : Measure ℕ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw ν (bernoulliCountKernel n)
theorem bernoulliCountChain_def (n : ℕ) (ν : Measure ℕ) :
    bernoulliCountChain n ν = TauCeti.Probability.markovChainLaw ν (bernoulliCountKernel n) := by
  unfold bernoulliCountChain; rfl
instance instIsProbabilityMeasureBernoulliCountChain (n : ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (bernoulliCountChain n ν) := by
  rw [bernoulliCountChain_def]; infer_instance
instance instIsFiniteMeasureBernoulliCountChain (n : ℕ) (ν : Measure ℕ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (bernoulliCountChain n ν) := by rw [bernoulliCountChain_def]; infer_instance

/-- Pushing forward `bernoulliCountChain n ν₀` along `scaleBernoulli n` yields `bernoulliTrainChain`
started from `ν₀.map (scaleBernoulli n)`. -/
theorem bernoulliCountChain_map_scaleBernoulli (n : ℕ) (ν₀ : Measure ℕ) [IsFiniteMeasure ν₀] :
    (bernoulliCountChain n ν₀).map (fun η k ↦ scaleBernoulli n (η k)) =
      bernoulliTrainChain (ν₀.map (scaleBernoulli n)) n := by
  rw [bernoulliCountChain_def, bernoulliTrainChain_eq_markovChainLaw]
  exact Measure.markovChainLaw_map_comp ν₀ (bernoulliCountKernel n) _
    (measurable_scaleBernoulli n) (bernoulliCountKernel_map_scaleBernoulli n)

/-- For `p0 : unitInterval`, the shifted Bernoulli recursive training path `k ↦ P_{k + 1}` has the
law of `k ↦ (1 / n) * η_k` with `η_0 ~ Binomial(n, p0)` and `η_{k+1} ~ Binomial(n, η_k / n)`. -/
theorem bernoulliTrainChain_shift_one_eq_map_bernoulliCountChain (n : ℕ) (p0 : unitInterval) :
    (bernoulliTrainChain (Measure.dirac p0) n).map (fun ω k ↦ ω (k + 1)) =
      (bernoulliCountChain n (binomial n p0)).map (fun η k ↦ scaleBernoulli n (η k)) := by
  rw [bernoulliTrainChain_eq_markovChainLaw, bernoulliCountChain_def]
  exact markovChainLaw_shift_one_map_comp p0 (bernoulliTrainKernel n) (bernoulliCountKernel n)
    (binomial n p0) (measurable_scaleBernoulli n) (bernoulliTrainKernel_eq_map_binomial n p0)
    (bernoulliCountKernel_map_scaleBernoulli n)

/-- Marginal law of `P_k` at round `1 ≤ k` in `n`-sample Bernoulli recursive training. -/
theorem bernoulliTrainChain_map_eval_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p0 : unitInterval) :
    (bernoulliTrainChain (Measure.dirac p0) n).map (fun ω ↦ ω k) =
      ((bernoulliCountChain n (binomial n p0)).map (fun η ↦ η (k - 1))).map
        (scaleBernoulli n) :=
  map_eval_succ_of_shift (measurable_scaleBernoulli n)
    (bernoulliTrainChain_shift_one_eq_map_bernoulliCountChain n p0) hk

/-- Symmetry of `bernoulliTrainKernel n` under `unitInterval.symm` (`p ↦ 1 - p`) for `1 ≤ n`. -/
theorem bernoulliTrainKernel_map_symm {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    (bernoulliTrainKernel n p).map unitInterval.symm =
      bernoulliTrainKernel n (unitInterval.symm p) := by
  rw [bernoulliTrainKernel_eq_map_binomial, bernoulliTrainKernel_eq_map_binomial,
    Measure.map_map unitInterval.continuous_symm.measurable (measurable_scaleBernoulli n),
    ← TauCeti.Probability.map_sub_binomial n p,
    Measure.map_map (measurable_scaleBernoulli n) Measurable.of_discrete]
  refine Measure.map_congr ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial n p))] with i (hi : i ≤ n)
  apply Subtype.ext
  rw [Function.comp_apply, Function.comp_apply, unitInterval.coe_symm_eq,
    scaleBernoulli_coe_of_le hi, scaleBernoulli_coe_of_le (Nat.sub_le n i), Nat.cast_sub hi]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Symmetry of the `n`-sample Bernoulli recursive training chain under `p ↦ 1 - p` (`1 ≤ n`). -/
theorem bernoulliTrainChain_map_symm (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    (bernoulliTrainChain ν n).map (fun ω k ↦ unitInterval.symm (ω k)) =
      bernoulliTrainChain (ν.map unitInterval.symm) n := by
  rw [bernoulliTrainChain_eq_markovChainLaw, bernoulliTrainChain_eq_markovChainLaw]
  exact Measure.markovChainLaw_map_comp ν (bernoulliTrainKernel n) _
    unitInterval.continuous_symm.measurable (bernoulliTrainKernel_map_symm hn)

private noncomputable def tightA : ℕ → ℝ
  | 0 => 0 | 1 => 1
  | j + 2 => gSeq (j + 2) ^ 2 + tightA (j + 1) * Real.exp (2 * (gSeq (j + 2) - gSeq (j + 1)))
private noncomputable def tightB : ℕ → ℝ
  | 0 => 0 | 1 => 0
  | j + 2 => (tightB (j + 1) + tightA (j + 1)) * Real.exp (gSeq (j + 2) - gSeq (j + 1))
private lemma tightA_one : tightA 1 = 1 := by unfold tightA; rfl
private lemma tightB_one : tightB 1 = 0 := by unfold tightB; rfl
private lemma tightA_succ_of_pos {j : ℕ} (hj : 1 ≤ j) :
    tightA (j + 1) = gSeq (j + 1) ^ 2 + tightA j * Real.exp (2 * (gSeq (j + 1) - gSeq j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0); rfl
private lemma tightB_succ_of_pos {j : ℕ} (hj : 1 ≤ j) :
    tightB (j + 1) = (tightB j + tightA j) * Real.exp (gSeq (j + 1) - gSeq j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0); rfl
private lemma tightA_nonneg (j : ℕ) : 0 ≤ tightA j := by
  rcases j with _ | _ | m
  · unfold tightA; norm_num
  · rw [tightA_one]; norm_num
  · induction m with
    | zero => rw [tightA_succ_of_pos (by omega), tightA_one]; positivity
    | succ m ih => have h1 := ih; rw [tightA_succ_of_pos (by omega)]; positivity
private lemma tightB_nonneg (j : ℕ) : 0 ≤ tightB j := by
  rcases j with _ | _ | m
  · unfold tightB; norm_num
  · rw [tightB_one]
  · induction m with
    | zero => rw [tightB_succ_of_pos (by omega), tightB_one, tightA_one]; positivity
    | succ m _ => have hA := tightA_nonneg (m + 2); rw [tightB_succ_of_pos (by omega)]; positivity
private lemma tightA_le_one (j : ℕ) : tightA j ≤ 1 := by
  rcases j with _ | j
  · unfold tightA; norm_num
  · induction j with
    | zero => rw [tightA_one]
    | succ m _ =>
      rw [tightA_succ_of_pos (by omega)]
      have hexp : 0 ≤ Real.exp (2 * (gSeq (m + 2) - gSeq (m + 1))) := (Real.exp_pos _).le
      calc gSeq (m + 2) ^ 2 + tightA (m + 1) * Real.exp (2 * (gSeq (m + 2) - gSeq (m + 1)))
          ≤ gSeq (m + 2) ^ 2 + 1 * Real.exp (2 * (gSeq (m + 2) - gSeq (m + 1))) := by gcongr
        _ = (1 - Real.exp (-gSeq (m + 1))) ^ 2 +
              Real.exp (2 * (1 - Real.exp (-gSeq (m + 1)) - gSeq (m + 1))) := by
              rw [gSeq_succ_of_pos (by omega), one_mul]
        _ ≤ 1 := one_sub_exp_sq_add_exp_two_mul_le_one (gSeq_nonneg (m + 1))
private lemma tightB_le {j : ℕ} (hj : 1 ≤ j) : tightB j ≤ (j : ℝ) - 1 := by
  induction j, hj using Nat.le_induction with
  | base => rw [tightB_one]; norm_num
  | succ m hm ih =>
    rw [tightB_succ_of_pos hm]
    have hexp : Real.exp (gSeq (m + 1) - gSeq m) ≤ 1 :=
      Real.exp_le_one_iff.mpr (sub_nonpos.mpr (gSeq_succ_le hm))
    have hmul := mul_le_mul_of_nonneg_left hexp (add_nonneg (tightB_nonneg m) (tightA_nonneg m))
    have hA := tightA_le_one m; push_cast; linarith
private lemma bernoulliCountChain_map_eval_compl_Iic (n : ℕ) (p0 : unitInterval) (d : ℕ) :
    ((bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)) ((Set.Iic n)ᶜ) = 0 := by
  have hbin : ∀ p : unitInterval, binomial n p ((Set.Iic n)ᶜ) = 0 := fun p ↦
    ae_iff.mp (ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial n p)))
  induction d with
  | zero =>
    rw [bernoulliCountChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero]; exact hbin p0
  | succ d _ =>
    rw [bernoulliCountChain_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      Measure.bind_apply (MeasurableSet.compl measurableSet_Iic)
        (bernoulliCountKernel n).measurable.aemeasurable]
    refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr (Eventually.of_forall fun i ↦ ?_)
    change bernoulliCountKernel n i (Set.Iic n)ᶜ = 0
    rw [bernoulliCountKernel_apply]; exact hbin (scaleBernoulli n i)
private lemma integral_eq_sum_range_of_compl_Iic (μ : Measure ℕ) [IsFiniteMeasure μ] (n : ℕ)
    (hsupp : μ ((Set.Iic n)ᶜ) = 0) (f : ℕ → ℝ) :
    ∫ i : ℕ, f i ∂μ = ∑ i ∈ Finset.range (n + 1), μ.real {i} * f i := by
  have hae : f =ᵐ[μ] fun i ↦ ∑ j ∈ Finset.range (n + 1),
      ({j} : Set ℕ).indicator (fun _ ↦ f j) i := by
    filter_upwards [compl_mem_ae_iff.mpr hsupp] with i hi
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hji.symm) _
    · intro hi_not
      exact False.elim (hi_not (Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using hi))))
  rw [integral_congr_ae hae, integral_finsetSum _
    (fun i _ ↦ (integrable_const (f i)).indicator (measurableSet_singleton i))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_indicator_const _ (measurableSet_singleton i), smul_eq_mul]
private lemma bernoulliCountChain_eval_succ_prob {n : ℕ} (p0 : unitInterval) (d i : ℕ) :
    let μd := (bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)
    let μd1 := (bernoulliCountChain n (binomial n p0)).map (fun η ↦ η (d + 1))
    μd1.real {i} = ∑ l ∈ Finset.range (n + 1), μd.real {l} *
      ((n.choose i : ℝ) * ((l : ℝ) / (n : ℝ)) ^ i * (1 - (l : ℝ) / (n : ℝ)) ^ (n - i)) := by
  intro μd μd1
  have hmap : μd1 = bernoulliCountKernel n ∘ₘ μd := by
    dsimp only [μd1, μd]; rw [bernoulliCountChain_def]
    exact TauCeti.Probability.markovChainLaw_map_eval_succ _ _ d
  rw [hmap, Measure.real, Measure.bind_apply (measurableSet_singleton i)
    (bernoulliCountKernel n).measurable.aemeasurable,
    show ∫⁻ l : ℕ, bernoulliCountKernel n l {i} ∂μd =
      ∫⁻ l : ℕ, ENNReal.ofReal ((binomial n (scaleBernoulli n l)).real {i}) ∂μd from
      lintegral_congr fun l ↦ by rw [bernoulliCountKernel_apply, ofReal_measureReal],
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
      integral_eq_sum_range_of_compl_Iic μd n (bernoulliCountChain_map_eval_compl_Iic n p0 d)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [binomial_real_singleton,
      scaleBernoulli_coe_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
  · exact ⟨Measurable.of_discrete.aestronglyMeasurable, .of_bounded (C := 1)
      (Eventually.of_forall fun l ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
private lemma bernoulliCountChain_sum_succ_eq {n : ℕ} (p0 : unitInterval) (d : ℕ) (f : ℕ → ℝ) :
    let μd := (bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)
    let μd1 := (bernoulliCountChain n (binomial n p0)).map (fun η ↦ η (d + 1))
    ∑ i ∈ Finset.range (n + 1), μd1.real {i} * f i =
      ∑ l ∈ Finset.range (n + 1), μd.real {l} *
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((l : ℝ) / (n : ℝ)) ^ i *
          (1 - (l : ℝ) / (n : ℝ)) ^ (n - i) * f i) := by
  intro μd μd1
  calc ∑ i ∈ Finset.range (n + 1), μd1.real {i} * f i
      = ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), μd.real {l} *
          ((n.choose i : ℝ) * ((l : ℝ) / (n : ℝ)) ^ i * (1 - (l : ℝ) / (n : ℝ)) ^ (n - i)) *
          f i := Finset.sum_congr rfl fun i _ ↦ by
            rw [bernoulliCountChain_eval_succ_prob p0 d i, Finset.sum_mul]
    _ = ∑ l ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), μd.real {l} *
          ((n.choose i : ℝ) * ((l : ℝ) / (n : ℝ)) ^ i * (1 - (l : ℝ) / (n : ℝ)) ^ (n - i) *
            f i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ l ∈ Finset.range (n + 1), μd.real {l} *
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((l : ℝ) / (n : ℝ)) ^ i *
            (1 - (l : ℝ) / (n : ℝ)) ^ (n - i) * f i) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
private lemma bernoulliCountChain_eval_succ_eq_zero {n : ℕ} (p0 : unitInterval) (d : ℕ) :
    (bernoulliCountChain n (binomial n p0)).real {η | η (d + 1) = 0} =
      ∑ i ∈ Finset.range (n + 1),
        ((bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)).real {i} *
          (1 - (i : ℝ) / (n : ℝ)) ^ n := by
  rw [show {η : ℕ → ℕ | η (d + 1) = 0} = (fun η ↦ η (d + 1)) ⁻¹' {0} from rfl,
    ← map_measureReal_apply (measurable_pi_apply (d + 1)) (measurableSet_singleton 0),
    bernoulliCountChain_eval_succ_prob p0 d 0]; simp

private lemma bernoulliCountChain_quad_lower_and_upper {n : ℕ} (hn : 1 ≤ n) (p0 : unitInterval)
    {A B : ℕ → ℝ} (hA1 : 1 ≤ A 1) (hB1 : 0 ≤ B 1)
    (hstep : ∀ ⦃j : ℕ⦄, 1 ≤ j → ∀ ⦃lam : ℝ⦄, 0 ≤ lam → lam ≤ n →
      Real.exp (-lam * gSeq (j + 1)) * (1 - (A (j + 1) * lam ^ 2 + B (j + 1) * lam) / n) ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i * (1 - lam / n) ^ (n - i) *
          Real.exp (-(i : ℝ) * gSeq j) * (1 - (A j * (i : ℝ) ^ 2 + B j * (i : ℝ)) / n))
    (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    let μd := (bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)
    (∑ i ∈ Finset.range (n + 1), μd.real {i} * Real.exp (-(i : ℝ) * gSeq j) *
        (1 - (A j * (i : ℝ) ^ 2 + B j * (i : ℝ)) / (n : ℝ))) ≤
      (bernoulliCountChain n (binomial n p0)).real {η | η (d + j) = 0} ∧
    (bernoulliCountChain n (binomial n p0)).real {η | η (d + j) = 0} ≤
      ∑ i ∈ Finset.range (n + 1), μd.real {i} * Real.exp (-(i : ℝ) * gSeq j) := by
  induction j, hj using Nat.le_induction generalizing d with
  | base =>
    dsimp only; rw [bernoulliCountChain_eval_succ_eq_zero]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h01 : ∀ i ∈ Finset.range (n + 1), 0 ≤ (i : ℝ) / n ∧ (i : ℝ) / n ≤ 1 := fun i hi ↦
      ⟨div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n), (div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))⟩
    refine ⟨Finset.sum_le_sum fun i hi ↦ ?_, Finset.sum_le_sum fun i hi ↦ ?_⟩
    · have hb := (lemma_a_bound n hn (h01 i hi).1 (h01 i hi).2).1
      have hcoef : Real.exp (-(i : ℝ) * gSeq 1) * (1 - (A 1 * (i : ℝ) ^ 2 + B 1 * (i : ℝ)) / n) ≤
          Real.exp (-((i : ℝ) / n) * n) * (1 - n * ((i : ℝ) / n) ^ 2) := by
        rw [gSeq_one, mul_one, show -((i : ℝ) / n) * n = -(i : ℝ) by field_simp,
          show (n : ℝ) * ((i : ℝ) / n) ^ 2 = (i : ℝ) ^ 2 / n by field_simp]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hnum : (i : ℝ) ^ 2 ≤ A 1 * (i : ℝ) ^ 2 + B 1 * (i : ℝ) := by
          nlinarith [sq_nonneg (i : ℝ), Nat.cast_nonneg (α := ℝ) i]
        linarith [div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (α := ℝ) n)]
      have hmul := mul_le_mul_of_nonneg_left (hcoef.trans hb) (by positivity :
        0 ≤ ((bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)).real {i})
      linarith
    · have hb := (lemma_a_bound n hn (h01 i hi).1 (h01 i hi).2).2
      rw [show -((i : ℝ) / n) * n = -(i : ℝ) * gSeq 1 by rw [gSeq_one, mul_one]; field_simp] at hb
      exact mul_le_mul_of_nonneg_left hb measureReal_nonneg
  | succ j hj ih =>
    dsimp only; rw [show d + (j + 1) = (d + 1) + j by omega]
    obtain ⟨ih_lo, ih_hi⟩ := ih (d + 1)
    simp_rw [mul_assoc] at ih_lo ih_hi ⊢
    rw [bernoulliCountChain_sum_succ_eq p0 d] at ih_lo ih_hi
    refine ⟨le_trans (Finset.sum_le_sum fun l hl ↦ ?_) ih_lo,
      ih_hi.trans (Finset.sum_le_sum fun l hl ↦ ?_)⟩
    · have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hs := mul_le_mul_of_nonneg_left (hstep hj (Nat.cast_nonneg l) (Nat.cast_le.mpr hl'))
        (by positivity : 0 ≤ ((bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)).real {l})
      convert hs using 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact mul_le_mul_of_nonneg_left
        (lemma_upper_lambda (n := n) (j := j) hn hj (Nat.cast_nonneg l) (Nat.cast_le.mpr hl'))
        measureReal_nonneg

private lemma bernoulliCountChain_quad_zero_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p0 : unitInterval) {A B : ℕ → ℝ} (hA1 : 1 ≤ A 1) (hB1 : 0 ≤ B 1)
    (hstep : ∀ ⦃j : ℕ⦄, 1 ≤ j → ∀ ⦃lam : ℝ⦄, 0 ≤ lam → lam ≤ n →
      Real.exp (-lam * gSeq (j + 1)) * (1 - (A (j + 1) * lam ^ 2 + B (j + 1) * lam) / n) ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i * (1 - lam / n) ^ (n - i) *
          Real.exp (-(i : ℝ) * gSeq j) * (1 - (A j * (i : ℝ) ^ 2 + B j * (i : ℝ)) / n)) :
    Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) *
        (1 - (A k * ((n : ℝ) * (p0 : ℝ)) ^ 2 + B k * ((n : ℝ) * (p0 : ℝ))) / (n : ℝ)) ≤
      (bernoulliCountChain n (binomial n p0)).real {η | η (k - 1) = 0} ∧
    (bernoulliCountChain n (binomial n p0)).real {η | η (k - 1) = 0} ≤
      Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) := by
  have hp0_nn : 0 ≤ (p0 : ℝ) := p0.2.1; have hp0_le : (p0 : ℝ) ≤ 1 := p0.2.2
  have h0_le : 0 ≤ (n : ℝ) * (p0 : ℝ) := mul_nonneg (Nat.cast_nonneg n) hp0_nn
  have hn_le : (n : ℝ) * (p0 : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg n) hp0_le
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, gSeq_one, mul_one]
    rw [show {η : ℕ → ℕ | η 0 = 0} = (fun η ↦ η 0) ⁻¹' {0} from rfl,
      ← map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      bernoulliCountChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero, binomial_real_zero]
    obtain ⟨hlo, hhi⟩ := lemma_a_bound n hn hp0_nn hp0_le
    refine ⟨le_trans ?_ hlo, by convert hhi using 2; ring⟩
    rw [show -(n : ℝ) * (p0 : ℝ) = -(p0 : ℝ) * (n : ℝ) by ring,
      show (n : ℝ) * (p0 : ℝ) ^ 2 = ((n : ℝ) * (p0 : ℝ)) ^ 2 / (n : ℝ) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hnum : ((n : ℝ) * (p0 : ℝ)) ^ 2 ≤
        A 1 * ((n : ℝ) * (p0 : ℝ)) ^ 2 + B 1 * ((n : ℝ) * (p0 : ℝ)) := by
      nlinarith [sq_nonneg ((n : ℝ) * (p0 : ℝ))]
    linarith [div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (α := ℝ) n)]
  · have hpos : 1 ≤ k - 1 := by omega
    obtain ⟨hlo_ind, hhi_ind⟩ := bernoulliCountChain_quad_lower_and_upper hn p0 hA1 hB1 hstep 0 hpos
    rw [zero_add, bernoulliCountChain_def,
      TauCeti.Probability.markovChainLaw_map_eval_zero] at hlo_ind hhi_ind
    simp only [binomial_real_singleton] at hlo_ind hhi_ind
    rw [← bernoulliCountChain_def] at hlo_ind hhi_ind
    have hdiv_p : (n : ℝ) * (p0 : ℝ) / (n : ℝ) = (p0 : ℝ) := mul_div_cancel_left₀ _ hn0
    have hs_lo := hstep hpos h0_le hn_le
    have hs_hi := lemma_upper_lambda (n := n) (j := k - 1) hn hpos h0_le hn_le
    simp_rw [hdiv_p, Nat.sub_add_cancel hk] at hs_lo hs_hi
    rw [show -((n : ℝ) * (p0 : ℝ)) * gSeq k = -(n : ℝ) * (p0 : ℝ) * gSeq k by ring] at hs_lo hs_hi
    exact ⟨hs_lo.trans hlo_ind, hhi_ind.trans hs_hi⟩

private lemma paperQuad_step {n : ℕ} (hn : 1 ≤ n) ⦃j : ℕ⦄ (hj : 1 ≤ j) ⦃lam : ℝ⦄
    (hlam0 : 0 ≤ lam) (hlamn : lam ≤ n) :
    let S := fun m ↦ ∑ r ∈ Finset.Icc 1 m, gSeq r ^ 2
    Real.exp (-lam * gSeq (j + 1)) *
        (1 - (S (j + 1) * lam ^ 2 + ((j + 1 : ℕ) * S (j + 1)) * lam) / n) ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i * (1 - lam / n) ^ (n - i) *
        Real.exp (-(i : ℝ) * gSeq j) * (1 - (S j * (i : ℝ) ^ 2 + (j * S j) * (i : ℝ)) / n) := by
  intro S
  have h := lemma_lower_lambda (n := n) (j := j) hn hj (c₁ := 1) (c₂ := j)
    le_rfl (Nat.cast_nonneg j) hlam0 hlamn
  refine le_trans ?_ (h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  · apply le_of_eq; dsimp [S]; push_cast; ring
  · dsimp [S]; ring

/-- Inductive probability bounds `\eqref{eq:binomind}` for
`bernoulliCountChain n (binomial n p0)`. -/
theorem bernoulliCountChain_eval_add_eq_zero_bounds {n : ℕ} (hn : 1 ≤ n) (p0 : unitInterval)
    (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    let μd := (bernoulliCountChain n (binomial n p0)).map (fun η ↦ η d)
    (∑ i ∈ Finset.range (n + 1), μd.real {i} * Real.exp (-(i : ℝ) * gSeq j) *
        (1 - ((i : ℝ) ^ 2 + (j : ℝ) * (i : ℝ)) / (n : ℝ) *
          ∑ m ∈ Finset.Icc 1 j, gSeq m ^ 2)) ≤
      (bernoulliCountChain n (binomial n p0)).real {η | η (d + j) = 0} ∧
    (bernoulliCountChain n (binomial n p0)).real {η | η (d + j) = 0} ≤
      ∑ i ∈ Finset.range (n + 1), μd.real {i} * Real.exp (-(i : ℝ) * gSeq j) := by
  let S := fun m ↦ ∑ r ∈ Finset.Icc 1 m, gSeq r ^ 2; have hS1 : 1 ≤ S 1 := by simp [S]
  obtain ⟨hlo, hhi⟩ := bernoulliCountChain_quad_lower_and_upper (A := S) (B := fun m ↦ m * S m)
    hn p0 hS1 (by positivity) (paperQuad_step hn) d hj
  exact ⟨(Finset.sum_congr rfl fun _ _ ↦ by dsimp [S]; ring).trans_le hlo, hhi⟩

private lemma bernoulliTrainChain_eval_eq_zero_eq_count {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p0 : unitInterval) :
    (bernoulliTrainChain (Measure.dirac p0) n).real {ω | ω k = 0} =
      (bernoulliCountChain n (binomial n p0)).real {η | η (k - 1) = 0} := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hscale : scaleBernoulli n ⁻¹' ({0} : Set unitInterval) = {0} := by
    ext i; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, scaleBernoulli_coe]
    change min ((i : ℝ) / (n : ℝ)) 1 = 0 ↔ i = 0
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 : (i : ℝ) / (n : ℝ) ≤ 0 := by
      rcases min_choice ((i : ℝ) / (n : ℝ)) 1 with h' | h'
      · linarith
      · rw [h'] at h; norm_num at h
    exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp (le_antisymm h1
      (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n)))).resolve_right hn_pos.ne')
  rw [show {ω : ℕ → unitInterval | ω k = 0} = (fun ω ↦ ω k) ⁻¹' {0} from rfl,
    show {η : ℕ → ℕ | η (k - 1) = 0} = (fun η ↦ η (k - 1)) ⁻¹' {0} from rfl,
    ← map_measureReal_apply (measurable_pi_apply k) (measurableSet_singleton 0),
    bernoulliTrainChain_map_eval_succ hk n p0,
    map_measureReal_apply (measurable_scaleBernoulli n) (measurableSet_singleton 0), hscale,
    map_measureReal_apply (measurable_pi_apply (k - 1)) (measurableSet_singleton 0)]

/-- Two-sided bounds on `Pr(P_k = 0)` for `n`-sample Bernoulli recursive training
(`1 ≤ n`, `1 ≤ k`). -/
theorem bernoulliTrainChain_eval_eq_zero_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p0 : unitInterval) :
    (1 - 3 * (n : ℝ) * (p0 : ℝ) ^ 2 - 3 * (k : ℝ) * (p0 : ℝ)) *
        Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) ≤
      (bernoulliTrainChain (Measure.dirac p0) n).real {ω | ω k = 0} ∧
    max (1 - 3 * (n : ℝ) * (p0 : ℝ) ^ 2 - 3 * (k : ℝ) * (p0 : ℝ)) 0 *
        Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) ≤
      (bernoulliTrainChain (Measure.dirac p0) n).real {ω | ω k = 0} ∧
    (bernoulliTrainChain (Measure.dirac p0) n).real {ω | ω k = 0} ≤
      Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) := by
  rw [bernoulliTrainChain_eval_eq_zero_eq_count hn hk p0]
  let S := fun m ↦ ∑ r ∈ Finset.Icc 1 m, gSeq r ^ 2; have hS1 : 1 ≤ S 1 := by simp [S]
  obtain ⟨hb_lo, hb_hi⟩ := bernoulliCountChain_quad_zero_bounds
    (A := S) (B := fun m ↦ m * S m) hn hk p0 hS1 (by positivity) (paperQuad_step hn)
  have hp0_nn : 0 ≤ (p0 : ℝ) := p0.2.1; have hS3 : S k ≤ 3 := sum_gSeq_sq_le_three k
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hlow1 : (1 - 3 * (n : ℝ) * (p0 : ℝ) ^ 2 - 3 * (k : ℝ) * (p0 : ℝ)) *
      Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) ≤
      (bernoulliCountChain n (binomial n p0)).real {η | η (k - 1) = 0} := by
    refine le_trans ?_ hb_lo
    rw [show (S k * ((n : ℝ) * (p0 : ℝ)) ^ 2 + (k : ℝ) * S k * ((n : ℝ) * (p0 : ℝ))) / (n : ℝ) =
      ((n : ℝ) * (p0 : ℝ) ^ 2 + (k : ℝ) * (p0 : ℝ)) * S k by field_simp, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hnonneg : 0 ≤ (n : ℝ) * (p0 : ℝ) ^ 2 + (k : ℝ) * (p0 : ℝ) := by positivity
    nlinarith
  refine ⟨hlow1, ?_, hb_hi⟩
  by_cases hpos : 0 ≤ 1 - 3 * (n : ℝ) * (p0 : ℝ) ^ 2 - 3 * (k : ℝ) * (p0 : ℝ)
  · rw [max_eq_left hpos]; exact hlow1
  · push Not at hpos; rw [max_eq_right hpos.le, zero_mul]; exact measureReal_nonneg

private lemma bernoulli_ne_zero_prob_compl {n : ℕ} (k : ℕ) (p0 : unitInterval) :
    (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 0} =
      1 - (bernoulliTrainChain (Measure.dirac p0) n).real {ω | ω k = 0} := by
  have hm : MeasurableSet {ω : ℕ → unitInterval | ω k = 0} :=
    (measurable_pi_apply k) (measurableSet_singleton 0)
  rw [show {ω : ℕ → unitInterval | (ω k : ℝ) ≠ 0} = {ω : ℕ → unitInterval | ω k = 0}ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, unitInterval.coe_ne_zero],
    probReal_compl_eq_one_sub hm]

/-- **Theorem 1 (`th:discrete_main`, main bounds)**: For `n`-sample Bernoulli recursive training
with `1 ≤ n`, initial `p0 : unitInterval`, and `1 ≤ k`, `1 - exp(-n * p0 * g_k) ≤ Pr(P_k ≠ 0)`
and `Pr(P_k ≠ 0) ≤ 1 - (1 - 3 * n * p0^2 - 3 * k * p0) * exp(-n * p0 * g_k)`. -/
theorem th_discrete_main {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p0 : unitInterval) :
    1 - Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) ≤
        (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 0} ∧
      (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 0} ≤
        1 - (1 - 3 * (n : ℝ) * (p0 : ℝ) ^ 2 - 3 * (k : ℝ) * (p0 : ℝ)) *
          Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) := by
  rw [bernoulli_ne_zero_prob_compl]
  obtain ⟨hlo, _, hhi⟩ := bernoulliTrainChain_eval_eq_zero_bounds hn hk p0
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1 (`th:discrete_main`, sharp small-`p0` upper bound)**: If
`p0 ≤ min (1 / (6 * k)) (1 / Real.sqrt (6 * n))` (`1 ≤ n`, `1 ≤ k`), then
`Pr(P_k ≠ 0) ≤ 1 - 0.5 * exp(-n * p0 * g_k)`. -/
theorem th_discrete_main_tight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p0 : unitInterval)
    (hp0 : (p0 : ℝ) ≤ min (1 / (6 * (k : ℝ))) (1 / Real.sqrt (6 * (n : ℝ)))) :
    (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 0} ≤
      1 - 0.5 * Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) := by
  rw [bernoulli_ne_zero_prob_compl]
  suffices hzero : 0.5 * Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) ≤
      (bernoulliTrainChain (Measure.dirac p0) n).real {ω | ω k = 0} by linarith
  rw [bernoulliTrainChain_eval_eq_zero_eq_count hn hk p0]
  have htight := (bernoulliCountChain_quad_zero_bounds (A := tightA) (B := tightB) hn hk p0
    (by rw [tightA_one]) (by rw [tightB_one]) fun j hj lam h0 hn_l ↦ by
      have hs := binom_exp_quad_lower_step (n := n) (j := j) hn hj
        (tightA_nonneg j) (tightB_nonneg j) h0 hn_l
      rwa [← tightA_succ_of_pos hj, ← tightB_succ_of_pos hj] at hs).1
  have hp0_nn : 0 ≤ (p0 : ℝ) := p0.2.1; have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hkp : (k : ℝ) * (p0 : ℝ) ≤ 1 / 6 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 6 * k)).mp (hp0.trans (min_le_left _ _))]
  have hnp2 : (n : ℝ) * (p0 : ℝ) ^ 2 ≤ 1 / 6 := by
    have hsq : 0 < Real.sqrt (6 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1 := (le_div_iff₀ hsq).mp (hp0.trans (min_le_right _ _))
    have h2 : ((p0 : ℝ) * Real.sqrt (6 * (n : ℝ))) ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hp0_nn hsq.le]) h1
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h2; linarith
  have hA1 := mul_le_of_le_one_left (by positivity : 0 ≤ (n : ℝ) * (p0 : ℝ) ^ 2) (tightA_le_one k)
  have hB1 : tightB k * (p0 : ℝ) ≤ (k : ℝ) * (p0 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [tightB_le hk]) hp0_nn
  have hcoeff : 0.5 ≤
      1 - (tightA k * ((n : ℝ) * (p0 : ℝ)) ^ 2 + tightB k * ((n : ℝ) * (p0 : ℝ))) / (n : ℝ) := by
    rw [show (tightA k * ((n : ℝ) * (p0 : ℝ)) ^ 2 + tightB k * ((n : ℝ) * (p0 : ℝ))) / (n : ℝ) =
      tightA k * ((n : ℝ) * (p0 : ℝ) ^ 2) + tightB k * (p0 : ℝ) by field_simp]; linarith
  refine le_trans ?_ htight
  rw [mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le

private lemma bernoulliTrainChain_eval_eq_one_eq_symm_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (p0 : unitInterval) :
    (bernoulliTrainChain (Measure.dirac p0) n).real {ω | ω k = 1} =
      (bernoulliTrainChain (Measure.dirac (unitInterval.symm p0)) n).real {ω | ω k = 0} := by
  have hsm : Measurable (unitInterval.symm : unitInterval → unitInterval) :=
    unitInterval.continuous_symm.measurable
  have hpm : Measurable (fun (ω : ℕ → unitInterval) m ↦ unitInterval.symm (ω m)) :=
    measurable_pi_iff.mpr fun m ↦ hsm.comp (measurable_pi_apply m)
  have hm0 : MeasurableSet {ω : ℕ → unitInterval | ω k = 0} :=
    (measurable_pi_apply k) (measurableSet_singleton 0)
  have hmap : (bernoulliTrainChain (Measure.dirac p0) n).map
      (fun ω m ↦ unitInterval.symm (ω m)) =
      bernoulliTrainChain (Measure.dirac (unitInterval.symm p0)) n := by
    rw [bernoulliTrainChain_map_symm _ hn, Measure.map_dirac' hsm]
  rw [← hmap, map_measureReal_apply hpm hm0]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, unitInterval.symm_eq_zero]

private lemma bernoulliTrainChain_eval_ne_one_eq_symm {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (p0 : unitInterval) :
    (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 1} =
      (bernoulliTrainChain (Measure.dirac (unitInterval.symm p0)) n).real
        {ω | (ω k : ℝ) ≠ 0} := by
  have hm1 : MeasurableSet {ω : ℕ → unitInterval | ω k = 1} :=
    (measurable_pi_apply k) (measurableSet_singleton 1)
  rw [show {ω : ℕ → unitInterval | (ω k : ℝ) ≠ 1} = {ω : ℕ → unitInterval | ω k = 1}ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, unitInterval.coe_ne_one],
    probReal_compl_eq_one_sub hm1, bernoulli_ne_zero_prob_compl,
    bernoulliTrainChain_eval_eq_one_eq_symm_zero hn k p0]

/-- **Theorem 1 (`th:discrete_main`, symmetry for `Pr(P_k ≠ 1)`)**: Replacing `p0` with `1 - p0`
(`unitInterval.symm p0`) yields identical bounds for `Pr(P_k ≠ 1)` (`1 ≤ n`, `1 ≤ k`). -/
theorem th_discrete_main_symm {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p0 : unitInterval) :
    1 - Real.exp (-(n : ℝ) * (1 - (p0 : ℝ)) * gSeq k) ≤
        (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 1} ∧
      (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 1} ≤
        1 - (1 - 3 * (n : ℝ) * (1 - (p0 : ℝ)) ^ 2 - 3 * (k : ℝ) * (1 - (p0 : ℝ))) *
          Real.exp (-(n : ℝ) * (1 - (p0 : ℝ)) * gSeq k) := by
  rw [bernoulliTrainChain_eval_ne_one_eq_symm hn k p0]
  simpa only [unitInterval.coe_symm_eq] using th_discrete_main hn hk (unitInterval.symm p0)

/-- **Theorem 1 (`th:discrete_main`, tight upper bound for `Pr(P_k ≠ 1)`)**: If
`1 - p0 ≤ min (1 / (6 * k)) (1 / Real.sqrt (6 * n))` (`1 ≤ n`, `1 ≤ k`), then
`Pr(P_k ≠ 1) ≤ 1 - 0.5 * exp(-n * (1 - p0) * g_k)`. -/
theorem th_discrete_main_tight_symm {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p0 : unitInterval)
    (hp0 : 1 - (p0 : ℝ) ≤ min (1 / (6 * (k : ℝ))) (1 / Real.sqrt (6 * (n : ℝ)))) :
    (bernoulliTrainChain (Measure.dirac p0) n).real {ω | (ω k : ℝ) ≠ 1} ≤
      1 - 0.5 * Real.exp (-(n : ℝ) * (1 - (p0 : ℝ)) * gSeq k) := by
  rw [bernoulliTrainChain_eval_ne_one_eq_symm hn k p0]
  simpa only [unitInterval.coe_symm_eq] using
    th_discrete_main_tight hn hk (unitInterval.symm p0)
      (by simpa [unitInterval.coe_symm_eq] using hp0)

end BernoulliModel

/-! ### 3. Absorption Probabilities and Intermediate-State Bounds -/

section BernoulliAbsorptionAndIntermediate

/-- Initial expectation identity (`\label{sec:bernoulliabsorption}`):
`∑_{i=0}^n C(n, i) p0^i (1 - p0)^{n-i} ((n - i) / n) = 1 - p0` (`1 ≤ n`). -/
theorem bernoulliHarmonic_init {n : ℕ} (hn : 1 ≤ n) (p0 : unitInterval) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p0 : ℝ) ^ i *
        (1 - (p0 : ℝ)) ^ (n - i) * (((n : ℝ) - (i : ℝ)) / (n : ℝ)) =
      1 - (p0 : ℝ) := by
  have hint := integral_of_hasLaw_binomial (n := n) (p := p0)
    (X := (Nat.cast : ℕ → ℝ)) (P := binomial n p0) ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [integral_binomial] at hint
  have hsum_i : ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (p0 : ℝ) ^ k * (1 - (p0 : ℝ)) ^ (n - k) * (k : ℝ) =
        (p0 : ℝ) * (n : ℝ) := by rw [Nat.range_succ_eq_Iic]; simpa [smul_eq_mul] using hint
  have hsum_1 : ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (p0 : ℝ) ^ k * (1 - (p0 : ℝ)) ^ (n - k) = 1 := by
    rw [Finset.sum_congr rfl (fun k _ ↦ by ring :
      ∀ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (p0 : ℝ) ^ k * (1 - (p0 : ℝ)) ^ (n - k) =
        (p0 : ℝ) ^ k * (1 - (p0 : ℝ)) ^ (n - k) * (n.choose k : ℝ)), ← add_pow]; simp
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsplit : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p0 : ℝ) ^ i *
      (1 - (p0 : ℝ)) ^ (n - i) * (((n : ℝ) - (i : ℝ)) / (n : ℝ)) =
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p0 : ℝ) ^ i * (1 - (p0 : ℝ)) ^ (n - i)) -
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (p0 : ℝ) ^ i * (1 - (p0 : ℝ)) ^ (n - i) * (i : ℝ)) / (n : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  rw [hsplit, hsum_1, hsum_i]; field_simp

/-- Harmonic equation on `{0, ..., n}` (`\label{sec:bernoulliabsorption}`): for `1 ≤ n` and
`i ≤ n`, `a_i = (n - i) / n` satisfies `a_i = ∑_{j=0}^{n-1} C(n, j) (i/n)^j (1 - i/n)^{n-j} a_j`. -/
theorem bernoulliHarmonic_step {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    ∑ j ∈ Finset.range n, (n.choose j : ℝ) * ((i : ℝ) / (n : ℝ)) ^ j *
        (1 - (i : ℝ) / (n : ℝ)) ^ (n - j) * (((n : ℝ) - (j : ℝ)) / (n : ℝ)) =
      ((n : ℝ) - (i : ℝ)) / (n : ℝ) := by
  rw [← show ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((i : ℝ) / (n : ℝ)) ^ j *
      (1 - (i : ℝ) / (n : ℝ)) ^ (n - j) * (((n : ℝ) - (j : ℝ)) / (n : ℝ)) =
      ∑ j ∈ Finset.range n, (n.choose j : ℝ) * ((i : ℝ) / (n : ℝ)) ^ j *
        (1 - (i : ℝ) / (n : ℝ)) ^ (n - j) * (((n : ℝ) - (j : ℝ)) / (n : ℝ)) by
    rw [Finset.sum_range_succ]; simp]
  have hinit := bernoulliHarmonic_init hn (scaleBernoulli n i)
  rw [scaleBernoulli_coe_of_le hi] at hinit
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [hinit]; field_simp

private lemma bernoulliTrainKernel_endpoints_ge {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ((1 / 2 : ℝ≥0∞) ^ n) ≤ bernoulliTrainKernel n p {(0 : unitInterval), 1} := by
  have hS : MeasurableSet ({(0 : unitInterval), 1} : Set unitInterval) :=
    (Set.toFinite _).measurableSet
  have hsub : ({(0 : ℕ), n} : Set ℕ) ⊆ scaleBernoulli n ⁻¹' {(0 : unitInterval), 1} := by
    rintro k (rfl | rfl)
    · exact Or.inl (scaleBernoulli_zero n)
    · exact Or.inr (scaleBernoulli_self hn)
  have hsum : binomial n p {(0 : ℕ), n} = ENNReal.ofReal ((1 - (p : ℝ)) ^ n + (p : ℝ) ^ n) := by
    rw [Set.insert_eq, measure_union (Set.disjoint_singleton.mpr (by omega : (0 : ℕ) ≠ n))
      (measurableSet_singleton _), binomial_singleton, binomial_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, mul_one]
    exact (ENNReal.ofReal_add (pow_nonneg (unitInterval.one_sub_nonneg p) n)
      (pow_nonneg p.2.1 n)).symm
  have hreal : (1 / 2 : ℝ) ^ n ≤ (1 - (p : ℝ)) ^ n + (p : ℝ) ^ n := by
    rcases le_or_gt (1 / 2 : ℝ) (p : ℝ) with hp | hp
    · linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hp n,
        pow_nonneg (unitInterval.one_sub_nonneg p) n]
    · have hp' : (1 / 2 : ℝ) ≤ 1 - p := by linarith
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hp' n, pow_nonneg p.2.1 n]
  rw [show ((1 / 2 : ℝ≥0∞) ^ n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
    bernoulliTrainKernel_eq_map_binomial, Measure.map_apply (measurable_scaleBernoulli n) hS]
  exact (ENNReal.ofReal_le_ofReal hreal).trans (hsum.symm ▸ measure_mono hsub)

/-- Almost sure collapse of the `n`-sample Bernoulli recursive training chain to `{0, 1}` for any
`1 ≤ n` and any initial probability distribution `ν` (`\label{sec:bernoulliabsorption}`). -/
theorem collapsesToSetAE_bernoulliTrainChain (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    CollapsesToSetAE (bernoulliTrainChain ν n)
      (fun k (ω : ℕ → unitInterval) ↦ ((ω k : unitInterval) : ℝ)) ({0, 1} : Set ℝ) := by
  rw [collapsesToSetAE_iff]
  let P := bernoulliTrainChain ν n; let κ := bernoulliTrainKernel n
  let E : Set unitInterval := {0, 1}; have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have habsorb : ∀ k : ℕ, ∀ᵐ ω ∂P, ω k ∈ E → ω (k + 1) = ω k := fun k ↦ by
    have h := markovChainLaw_ae_absorbing ν κ E hE (fun p hp ↦ by
      rcases hp with rfl | hp1
      · exact bernoulliTrainKernel_zero n
      · rw [Set.mem_singleton_iff.mp hp1]; exact bernoulliTrainKernel_one hn) k
    rwa [← bernoulliTrainChain_eq_markovChainLaw] at h
  let q : ℝ≥0∞ := 1 - (1 / 2 : ℝ≥0∞) ^ n
  have hcompl_le : ∀ p : unitInterval, κ p Eᶜ ≤ q := fun p ↦ by
    rw [measure_compl hE (measure_ne_top (κ p) _), measure_univ]
    exact tsub_le_tsub_left (bernoulliTrainKernel_endpoints_ge hn p) 1
  have hq_lt_one : q < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (pow_ne_zero n (by norm_num))
  let B : ℕ → Set (ℕ → unitInterval) := fun m ↦ {ω | ∀ i ≤ m, ω i ∉ E}
  have hBm : ∀ m : ℕ, MeasurableSet[Filtration.piLE m] (B m) := fun m ↦ by
    have hset : B m = ⋂ i : Fin (m + 1), (fun ω : ℕ → unitInterval ↦ ω i.1) ⁻¹' Eᶜ := by
      ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2), fun h i hi ↦ h ⟨i, Nat.lt_succ_iff.mpr hi⟩⟩
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ hE.compl.preimage
      ((Filtration.adapted_piLE i.1).mono (Filtration.piLE.mono (Nat.lt_succ_iff.mp i.2)) le_rfl)
  have hBprob : ∀ m : ℕ, P (B m) ≤ q ^ m := fun m ↦ by
    induction m with
    | zero =>
      simpa only [pow_zero] using (measure_mono (Set.subset_univ (B 0))).trans_eq measure_univ
    | succ m ih =>
      have hsucc : B (m + 1) = B m ∩ (fun ω : ℕ → unitInterval ↦ ω (m + 1)) ⁻¹' Eᶜ := by
        ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_compl_iff]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (m + 1) le_rfl⟩,
          fun ⟨h1, h2⟩ i hi ↦ (Nat.le_succ_iff_eq_or_le.mp hi).elim (fun h ↦ h ▸ h2) (h1 i)⟩
      dsimp only [P]
      rw [hsucc, bernoulliTrainChain_eq_markovChainLaw,
        Measure.markovChainLaw_inter_preimage_eval_succ _ _ m (hBm m) hE.compl]
      calc ∫⁻ ω in B m, κ (ω m) Eᶜ ∂TauCeti.Probability.markovChainLaw ν κ
          ≤ ∫⁻ _ in B m, q ∂TauCeti.Probability.markovChainLaw ν κ :=
            setLIntegral_mono_ae' (Filtration.piLE.le m (B m) (hBm m))
              (Eventually.of_forall fun ω _ ↦ hcompl_le (ω m))
        _ = q * P (B m) := by rw [setLIntegral_const, ← bernoulliTrainChain_eq_markovChainLaw]
        _ ≤ q * q ^ m := mul_le_mul_right ih q
        _ = q ^ (m + 1) := by rw [pow_succ']
  have havoid : P (⋂ m, B m) = 0 :=
    le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one)
      (Eventually.of_forall fun m ↦ (measure_mono (Set.iInter_subset B m)).trans (hBprob m))) bot_le
  have hhit : ∀ᵐ ω ∂P, ∃ m, ω m ∈ E := by
    have hcomp : (⋂ m, B m)ᶜ = {ω : ℕ → unitInterval | ∃ m, ω m ∈ E} := by
      ext ω; simp only [B, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall,
        not_not]
      exact ⟨fun ⟨_, m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, m, le_rfl, hm⟩⟩
    have hae := compl_mem_ae_iff.mpr havoid; rwa [hcomp] at hae
  filter_upwards [ae_eventually_const_of_absorbing_of_hit hhit habsorb] with ω ⟨m, hm, hconst⟩
  refine ⟨((ω m : unitInterval) : ℝ), ?_,
    tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ by rw [hconst k hk]⟩
  rcases hm with hm0 | hm1
  · left; simp [hm0]
  · right; simp [Set.mem_singleton_iff.mp hm1]

private lemma measurableSet_tendsto_eval (c : ℝ) :
    MeasurableSet {ω : ℕ → unitInterval |
      Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 c)} := by
  have heq : {ω : ℕ → unitInterval |
      Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 c)} =
      ⋂ m : ℕ, ⋃ K : ℕ, ⋂ k ∈ Set.Ici K,
        (fun ω : ℕ → unitInterval ↦ ((ω k : unitInterval) : ℝ)) ⁻¹'
          Metric.ball c (1 / ((m : ℝ) + 1)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage,
      Metric.mem_ball, Metric.tendsto_atTop]
    refine ⟨fun h m ↦ h (1 / ((m : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨K, hK⟩ := h m
    exact ⟨K, fun k hk ↦ (hK k hk).trans hm⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ Metric.isOpen_ball.measurableSet.preimage
      (continuous_subtype_val.measurable.comp (measurable_pi_apply k))

/-- Eventual absorption probabilities (`\label{sec:bernoulliabsorption}`): for `1 ≤ n` and
`p0 : unitInterval`, `Pr(lim_{k → ∞} P_k = 0) = 1 - p0` and `Pr(lim_{k → ∞} P_k = 1) = p0`. -/
theorem bernoulliTrainChain_tendsto_zero_and_one_real {n : ℕ} (hn : 1 ≤ n) (p0 : unitInterval) :
    (bernoulliTrainChain (Measure.dirac p0) n).real
        {ω | Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 0)} =
      1 - (p0 : ℝ) ∧
    (bernoulliTrainChain (Measure.dirac p0) n).real
        {ω | Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 1)} =
      (p0 : ℝ) := by
  let P := bernoulliTrainChain (Measure.dirac p0) n
  let S0 : Set (ℕ → unitInterval) :=
    {ω | Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 0)}
  let S1 : Set (ℕ → unitInterval) :=
    {ω | Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 1)}
  have hS0 := measurableSet_tendsto_eval 0; have hS1 := measurableSet_tendsto_eval 1
  have hdisj : Disjoint S0 S1 :=
    Set.disjoint_left.mpr fun ω h0 h1 ↦ zero_ne_one (tendsto_nhds_unique h0 h1)
  have hcoll := (collapsesToSetAE_iff P
    (fun k (ω : ℕ → unitInterval) ↦ ((ω k : unitInterval) : ℝ)) ({0, 1} : Set ℝ)).mp
    (collapsesToSetAE_bernoulliTrainChain (Measure.dirac p0) hn)
  have hunion_ae : ∀ᵐ ω ∂P, ω ∈ S0 ∪ S1 := by
    filter_upwards [hcoll] with ω ⟨s, hs, hlim⟩
    rcases hs with hs0 | hs1
    · left; rwa [hs0] at hlim
    · right; rwa [Set.mem_singleton_iff.mp hs1] at hlim
  have hsum_real : P.real S0 + P.real S1 = 1 := by
    rw [← measureReal_union hdisj hS1]
    have h0_en : P (S0 ∪ S1)ᶜ = 0 := mem_ae_iff.mp hunion_ae
    have hc : P.real (S0 ∪ S1)ᶜ = 0 := by rw [Measure.real, h0_en, ENNReal.toReal_zero]
    linarith [probReal_compl_eq_one_sub (μ := P) (hS0.union hS1)]
  have hae_lim : ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop
      (𝓝 (S1.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
    filter_upwards [hunion_ae] with ω hω
    rcases hω with h0 | h1
    · dsimp only [S0] at h0; simpa [S1.indicator_of_notMem (Set.disjoint_left.mp hdisj h0)] using h0
    · dsimp only [S1] at h1; simpa [S1.indicator_of_mem h1] using h1
  have hdom : Filter.Tendsto (fun k : ℕ ↦ ∫ ω, ((ω k : unitInterval) : ℝ) ∂P) Filter.atTop
      (𝓝 (∫ ω, S1.indicator (fun _ ↦ (1 : ℝ)) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦
        (continuous_subtype_val.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (ω k).2.1]; exact (ω k).2.2) hae_lim
  have hconst_int : ∀ k : ℕ, ∫ ω, ((ω k : unitInterval) : ℝ) ∂P = (p0 : ℝ) := fun k ↦ by
    have hmart : MeasureTheory.Martingale
        (fun j (ω : ℕ → unitInterval) ↦ ((ω j : unitInterval) : ℝ)) Filtration.piLE P := by
      dsimp only [P]
      rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, bernoulliTrainChain_def]
      refine martingale_recursiveTrainChain (Measure.dirac p0) ((n - 1) + 1)
        bernoulliSamplingKernel (bernoulliMLEstimator ((n - 1) + 1))
        (measurable_bernoulliMLEstimator ((n - 1) + 1)) measurable_subtype_coe
        (fun p ↦ p.2.1) ⟨1, fun p ↦ p.2.2⟩ fun p ↦ ?_
      rw [show bernoulliMLEstimator ((n - 1) + 1) = bernoulliEmpiricalEstimator (n - 1) by
        ext x; simp [bernoulliMLEstimator_coe, bernoulliEmpiricalEstimator_coe]]
      exact integral_bernoulliEmpiricalEstimator (n - 1) p
    have heq0 := hmart.setIntegral_eq (Nat.zero_le k) MeasurableSet.univ
    simp only [setIntegral_univ] at heq0; rw [← heq0]
    have hmap0 : P.map (fun ω : ℕ → unitInterval ↦ ω 0) = Measure.dirac p0 := by
      dsimp only [P]; rw [bernoulliTrainChain_def]
      exact map_eval_zero_recursiveTrainChain _ _ _ _ _
    have hint0 := integral_map (μ := P) (φ := fun ω : ℕ → unitInterval ↦ ω 0)
      (f := fun q : unitInterval ↦ (q : ℝ)) (measurable_pi_apply 0).aemeasurable
      continuous_subtype_val.measurable.aestronglyMeasurable
    rw [hmap0, integral_dirac] at hint0; exact hint0.symm
  have hlim_val := tendsto_nhds_unique (by simpa only [hconst_int] using hdom) tendsto_const_nhds
  rw [integral_indicator_const (1 : ℝ) hS1, smul_eq_mul, mul_one] at hlim_val
  exact ⟨by linarith, hlim_val⟩

/-- Conditional absorption probability (`\label{sec:bernoulliabsorption}`): starting from state
`i / n` (`1 ≤ n`, `i ≤ n`), the probability of absorption to `0` is `(n - i) / n`. -/
theorem bernoulliAbsorption_cond_zero {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    (bernoulliTrainChain (Measure.dirac (scaleBernoulli n i)) n).real
        {ω | Filter.Tendsto (fun k ↦ ((ω k : unitInterval) : ℝ)) Filter.atTop (𝓝 0)} =
      ((n : ℝ) - (i : ℝ)) / (n : ℝ) := by
  rw [(bernoulliTrainChain_tendsto_zero_and_one_real hn (scaleBernoulli n i)).1,
    scaleBernoulli_coe_of_le hi]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Appendix B.2 (`sec:seddick`)**: Two-sided bounds on `Pr(P_k ∉ {0, 1})` for `1 ≤ n`, `1 ≤ k`,
and `p0 : unitInterval` obtained by combining the `Pr(P_k = 0)` and `Pr(P_k = 1)` bounds. -/
theorem bernoulli_not_mem_zero_one_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (p0 : unitInterval) :
    1 - (Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) +
        Real.exp (-(n : ℝ) * (1 - (p0 : ℝ)) * gSeq k)) ≤
      (bernoulliTrainChain (Measure.dirac p0) n).real
        {ω | ((ω k : unitInterval) : ℝ) ∉ ({0, 1} : Set ℝ)} ∧
    (bernoulliTrainChain (Measure.dirac p0) n).real
        {ω | ((ω k : unitInterval) : ℝ) ∉ ({0, 1} : Set ℝ)} ≤
      1 - (max (1 - 3 * (n : ℝ) * (p0 : ℝ) ^ 2 - 3 * (k : ℝ) * (p0 : ℝ)) 0 *
          Real.exp (-(n : ℝ) * (p0 : ℝ) * gSeq k) +
        max (1 - 3 * (n : ℝ) * (1 - (p0 : ℝ)) ^ 2 - 3 * (k : ℝ) * (1 - (p0 : ℝ))) 0 *
          Real.exp (-(n : ℝ) * (1 - (p0 : ℝ)) * gSeq k)) := by
  let A0 : Set (ℕ → unitInterval) := {ω | ω k = 0}
  let A1 : Set (ℕ → unitInterval) := {ω | ω k = 1}
  have hA0 : MeasurableSet A0 :=
    (measurableSet_singleton (0 : unitInterval)).preimage (measurable_pi_apply k)
  have hA1 : MeasurableSet A1 :=
    (measurableSet_singleton (1 : unitInterval)).preimage (measurable_pi_apply k)
  have hdisj : Disjoint A0 A1 := Set.disjoint_left.mpr fun _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1)
  have hcompl : {ω : ℕ → unitInterval | ((ω k : unitInterval) : ℝ) ∉ ({0, 1} : Set ℝ)} =
      (A0 ∪ A1)ᶜ := by
    ext ω; simp only [A0, A1, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_compl_iff, Set.mem_union, not_or, unitInterval.coe_ne_zero, unitInterval.coe_ne_one]
  have h0_bounds := bernoulliTrainChain_eval_eq_zero_bounds hn hk p0
  have h1_bounds := bernoulliTrainChain_eval_eq_zero_bounds hn hk (unitInterval.symm p0)
  rw [← bernoulliTrainChain_eval_eq_one_eq_symm_zero hn k p0,
    unitInterval.coe_symm_eq] at h1_bounds
  rw [hcompl, probReal_compl_eq_one_sub (hA0.union hA1), measureReal_union hdisj hA1]
  exact ⟨by linarith [h0_bounds.2.2, h1_bounds.2.2], by linarith [h0_bounds.2.1, h1_bounds.2.1]⟩

end BernoulliAbsorptionAndIntermediate

end Papers.arxiv_2412_17646
