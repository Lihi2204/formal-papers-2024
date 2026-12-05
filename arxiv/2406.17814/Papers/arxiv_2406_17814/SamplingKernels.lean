/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Robust.YatracosSelection
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2406_17814.Defs
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Sample Splitting, Finite Product Kernels, Two-Stage Selection, and Mixture Coupling

This module provides reusable measure-preserving sample-splitting equivalences, finite independent
kernel products (`kernelFinPi`, `subsetEvalKernel`), two-stage split-and-select learners
(`twoStageSelectKernel`), binomial product-sum and lower-tail Chernoff bounds
(`hasLaw_sum_pi_bernoulli`, `binomial_lower_tail_le_exp`), and the Bernoulli-mixture
clean-subsample coupling (`exists_candidate_good_of_mixProb`) shared across `AdditiveAndGeneral`,
`SampleCompression`, `Privacy`, and `KnownCorruption`.

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2406_17814

/-! ### 1. Sample splitting, block grouping, and embedding projections -/

section SampleMaps

/-- Measurable equivalence splitting an `(n₁ + n₂)`-tuple into an `n₁`-prefix and `n₂`-suffix. -/
def finSplitEquiv (n₁ n₂ : ℕ) (X : Type*) [MeasurableSpace X] :
    (Fin (n₁ + n₂) → X) ≃ᵐ (Fin n₁ → X) × (Fin n₂ → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ X) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ X))

/-- Unfolding formula for `finSplitEquiv`. -/
lemma finSplitEquiv_def (n₁ n₂ : ℕ) (X : Type*) [MeasurableSpace X] :
    finSplitEquiv n₁ n₂ X =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ X) finSumFinEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ X)) := by
  unfold finSplitEquiv
  rfl

/-- Splitting an i.i.d. product sample of size `n₁ + n₂` produces independent `n₁`- and
`n₂`-samples. -/
lemma measurePreserving_finSplitEquiv {X : Type*} [MeasurableSpace X] (n₁ n₂ : ℕ)
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (finSplitEquiv n₁ n₂ X)
      (Measure.pi fun _ : Fin (n₁ + n₂) ↦ μ)
      ((Measure.pi fun _ : Fin n₁ ↦ μ).prod (Measure.pi fun _ : Fin n₂ ↦ μ)) := by
  rw [finSplitEquiv_def]
  have h₁ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ X) finSumFinEquiv).symm
      (Measure.pi fun _ : Fin (n₁ + n₂) ↦ μ)
      (Measure.pi fun _ : Fin n₁ ⊕ Fin n₂ ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ μ) finSumFinEquiv).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ μ)
  exact h₂.comp h₁

/-- Measurable equivalence currying a `k * b`-sample into `k` blocks of size `b`. -/
def finBlocksEquiv (k b : ℕ) (X : Type*) [MeasurableSpace X] :
    (Fin (k * b) → X) ≃ᵐ (Fin k → Fin b → X) where
  toEquiv := (Equiv.piCongrLeft (fun _ ↦ X) finProdFinEquiv).symm.trans (Equiv.curry _ _ _)
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact measurable_pi_apply (finProdFinEquiv (i, j))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    have hm : Measurable (fun g : Fin k → Fin b → X ↦
        g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    simpa [Equiv.piCongrLeft, Equiv.curry] using hm

/-- Partitioning a `(k * b)`-sample into `k` blocks of size `b` preserves i.i.d. product law. -/
lemma measurePreserving_finBlocksEquiv {X : Type*} [MeasurableSpace X] (k b : ℕ)
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (finBlocksEquiv k b X)
      (Measure.pi fun _ : Fin (k * b) ↦ μ)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin b ↦ μ) := by
  let e : (Fin k → Fin b → X) ≃ᵐ (Fin (k * b) → X) := (finBlocksEquiv k b X).symm
  refine MeasurePreserving.symm e ?_
  refine ⟨e.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [e.map_apply]
  have hpre : e ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i : Fin k ↦ Set.univ.pi fun j : Fin b ↦ s (finProdFinEquiv (i, j)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e, finBlocksEquiv,
      MeasurableEquiv.symm_mk, Equiv.symm_trans_apply, Equiv.curry_symm_apply,
      MeasurableEquiv.coe_mk, Equiv.symm_symm]
    constructor
    · intro h i j
      exact by simpa [Equiv.piCongrLeft] using h (finProdFinEquiv (i, j))
    · intro h p
      have h' := h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      change _ ∈ s (finProdFinEquiv (finProdFinEquiv.symm p)) at h'
      rw [Equiv.apply_symm_apply] at h'
      simpa [Equiv.piCongrLeft, Function.uncurry] using h'
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ i : Fin k, (Measure.pi fun _ : Fin b ↦ μ)
        (Set.univ.pi fun j : Fin b ↦ s (finProdFinEquiv (i, j))) =
      ∏ i : Fin k, ∏ j : Fin b, μ (s (finProdFinEquiv (i, j))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.pi_pi]
  rw [hprod, ← Fintype.prod_prod_type', finProdFinEquiv.prod_comp (fun p ↦ μ (s p))]

/-- Precomposition along any finite index embedding `e : ι' ↪ ι` preserves product probability
measures. -/
lemma measurePreserving_precomp_embedding {X : Type*} [MeasurableSpace X]
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ↪ ι) (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun (S : ι → X) (j : ι') ↦ S (e j))
      (Measure.pi μ) (Measure.pi fun j ↦ μ (e j)) := by
  classical
  have hm : Measurable (fun (S : ι → X) (j : ι') ↦ S (e j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ι → Set X := fun i ↦ if h : ∃ j : ι', e j = i then s h.choose else Set.univ
  have hpre : (fun (S : ι → X) (j : ι') ↦ S (e j)) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext S
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hi : ∃ j : ι', e j = i
      · simp only [t, hi, ↓reduceDIte]
        simpa only [hi.choose_spec] using h hi.choose
      · simp only [t, hi, ↓reduceDIte]
        trivial
    · intro h j
      have hi : ∃ j' : ι', e j' = e j := ⟨j, rfl⟩
      have hchoice : hi.choose = j := e.injective hi.choose_spec
      have hj := h (e j)
      simp only [t, hi, ↓reduceDIte, hchoice] at hj
      exact hj
  rw [hpre, Measure.pi_pi]
  have hsplit : ∏ i : ι, μ i (t i) = ∏ i ∈ Finset.univ.image e, μ i (t i) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e))]
    intro i _ hi_mem
    have hnex : ¬ ∃ j : ι', e j = i := by
      rintro ⟨j, rfl⟩
      exact hi_mem (Finset.mem_image_of_mem e (Finset.mem_univ j))
    simp [t, hnex, measure_univ]
  rw [hsplit, Finset.prod_image (fun a _ b _ hab ↦ e.injective hab)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hi : ∃ j' : ι', e j' = e j := ⟨j, rfl⟩
  have hchoice : hi.choose = j := e.injective hi.choose_spec
  simp only [t, hi, ↓reduceDIte, hchoice]

/-- Restricting a sample tuple `S : Fin n → X` to the sorted elements of a subset
`s : Finset (Fin n)`. -/
def restrictSubset {X : Type*} {n : ℕ} (S : Fin n → X) (s : Finset (Fin n)) : Fin s.card → X :=
  fun j ↦ S (s.orderEmbOfFin rfl j)

/-- Measurability of `restrictSubset · s`. -/
lemma measurable_restrictSubset {X : Type*} [MeasurableSpace X] {n : ℕ} (s : Finset (Fin n)) :
    Measurable (fun S : Fin n → X ↦ restrictSubset S s) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (s.orderEmbOfFin rfl j)

/-- Restricting an i.i.d. sample `S ~ μ^n` to any fixed `s : Finset (Fin n)` yields an i.i.d.
sample of size `s.card`. -/
lemma measurePreserving_restrictSubset {X : Type*} [MeasurableSpace X] {n : ℕ}
    (s : Finset (Fin n)) (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun S : Fin n → X ↦ restrictSubset S s)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin s.card ↦ μ) :=
  measurePreserving_precomp_embedding (s.orderEmbOfFin rfl).toEmbedding (fun _ : Fin n ↦ μ)

end SampleMaps

/-! ### 2. Independent finite products of Markov kernels and two-stage selection -/

section KernelProducts

private def kernelFinPiAux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    (m : ℕ) → (Fin m → Kernel α β) → Kernel α (Fin m → β)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | m + 1, K =>
    ((K 0) ×ₖ kernelFinPiAux m (fun i ↦ K i.succ)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ β) 0).symm

/-- Independent product of `m` Markov kernels sharing the same input space `α`. -/
def kernelFinPi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    (K : Fin m → Kernel α β) : Kernel α (Fin m → β) :=
  kernelFinPiAux m K

private instance isMarkovKernel_kernelFinPiAux {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] :
    ∀ (m : ℕ) (K : Fin m → Kernel α β) [∀ i, IsMarkovKernel (K i)],
      IsMarkovKernel (kernelFinPiAux m K)
  | 0, _, _ => by
    unfold kernelFinPiAux
    exact Kernel.isMarkovKernel_deterministic measurable_const
  | m + 1, K, hK => by
    have _ : ∀ i : Fin m, IsMarkovKernel (K i.succ) := fun i ↦ hK i.succ
    have _ : IsMarkovKernel (kernelFinPiAux m (fun i ↦ K i.succ)) :=
      isMarkovKernel_kernelFinPiAux m _
    have _ : IsMarkovKernel (K 0) := hK 0
    unfold kernelFinPiAux
    exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- `kernelFinPi` of Markov kernels is a Markov kernel. -/
instance isMarkovKernel_kernelFinPi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} (K : Fin m → Kernel α β) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (kernelFinPi K) := by
  unfold kernelFinPi
  infer_instance

private lemma kernelFinPiAux_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (m : ℕ) (K : Fin m → Kernel α β) [∀ i, IsMarkovKernel (K i)] (a : α),
      kernelFinPiAux m K a = Measure.pi fun i ↦ K i a
  | 0, K, _, a => by
    unfold kernelFinPiAux
    rw [Kernel.deterministic_apply, Measure.pi_of_empty _ Fin.elim0]
  | m + 1, K, hK, a => by
    have _ : ∀ i : Fin m, IsMarkovKernel (K i.succ) := fun i ↦ hK i.succ
    have _ : IsMarkovKernel (kernelFinPiAux m (fun i ↦ K i.succ)) :=
      isMarkovKernel_kernelFinPiAux m _
    have _ : IsMarkovKernel (K 0) := hK 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0
    unfold kernelFinPiAux
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply,
      kernelFinPiAux_apply m (fun i ↦ K i.succ) a]
    have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) ↦ K i a) 0
    have hmp' : MeasurePreserving e
        (Measure.pi fun i : Fin (m + 1) ↦ K i a)
        ((K 0 a).prod (Measure.pi fun j : Fin m ↦ K (Fin.succ j) a)) := by
      simpa only [Fin.succAbove_zero] using hmp
    exact hmp'.symm.map_eq

/-- Value of `kernelFinPi K` at `a : α` equals the product measure `Measure.pi fun i ↦ K i a`. -/
lemma kernelFinPi_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    (K : Fin m → Kernel α β) [∀ i, IsMarkovKernel (K i)] (a : α) :
    kernelFinPi K a = Measure.pi fun i ↦ K i a :=
  kernelFinPiAux_apply m K a

/-- Marginal of `kernelFinPi K a` at coordinate `i` equals `K i a`. -/
lemma kernelFinPi_map_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    (K : Fin m → Kernel α β) [∀ i, IsMarkovKernel (K i)] (i : Fin m) (a : α) :
    (kernelFinPi K a).map (Function.eval i) = K i a := by
  rw [kernelFinPi_apply]
  exact (measurePreserving_eval (fun j ↦ K j a) i).map_eq

/-- Two-stage split-and-select Markov kernel: splits `n₁ + n₂` samples into `(S₁, S₂)`, runs
stage-1 kernel `K₁` on `S₁` to produce `m` candidate distributions, and applies deterministic
measurable selector `sel · S₂`. -/
def twoStageSelectKernel {X : Type*} [MeasurableSpace X] {n₁ n₂ m : ℕ}
    (K₁ : Kernel (Fin n₁ → X) (Fin m → ProbabilityMeasure X))
    (sel : (Fin m → ProbabilityMeasure X) → (Fin n₂ → X) → ProbabilityMeasure X)
    (_hsel : Measurable (fun q : (Fin m → ProbabilityMeasure X) × (Fin n₂ → X) ↦ sel q.1 q.2)) :
    Kernel (Fin (n₁ + n₂) → X) (ProbabilityMeasure X) :=
  ((K₁ ∥ₖ Kernel.id (α := Fin n₂ → X)).map (fun q ↦ sel q.1 q.2)).comap
    (finSplitEquiv n₁ n₂ X) (MeasurableEquiv.measurable _)

/-- `twoStageSelectKernel` is a Markov kernel whenever stage-1 `K₁` is a Markov kernel. -/
instance isMarkovKernel_twoStageSelectKernel {X : Type*} [MeasurableSpace X] {n₁ n₂ m : ℕ}
    (K₁ : Kernel (Fin n₁ → X) (Fin m → ProbabilityMeasure X)) [IsMarkovKernel K₁]
    (sel : (Fin m → ProbabilityMeasure X) → (Fin n₂ → X) → ProbabilityMeasure X)
    (hsel : Measurable (fun q : (Fin m → ProbabilityMeasure X) × (Fin n₂ → X) ↦ sel q.1 q.2)) :
    IsMarkovKernel (twoStageSelectKernel K₁ sel hsel) := by
  unfold twoStageSelectKernel
  have _ : IsMarkovKernel ((K₁ ∥ₖ Kernel.id (α := Fin n₂ → X)).map fun q ↦ sel q.1 q.2) :=
    Kernel.IsMarkovKernel.map _ hsel
  infer_instance

/-- Pushforward sample distribution of `twoStageSelectKernel` under `(p : Measure X)^(n₁ + n₂)`. -/
lemma twoStageSelectKernel_bind_pi {X : Type*} [MeasurableSpace X] {n₁ n₂ m : ℕ}
    (K₁ : Kernel (Fin n₁ → X) (Fin m → ProbabilityMeasure X)) [IsMarkovKernel K₁]
    (sel : (Fin m → ProbabilityMeasure X) → (Fin n₂ → X) → ProbabilityMeasure X)
    (hsel : Measurable (fun q : (Fin m → ProbabilityMeasure X) × (Fin n₂ → X) ↦ sel q.1 q.2))
    (p : ProbabilityMeasure X) :
    (Measure.pi fun _ : Fin (n₁ + n₂) ↦ (p : Measure X)).bind
        (twoStageSelectKernel K₁ sel hsel ·) =
      ((K₁ ∘ₘ (Measure.pi fun _ : Fin n₁ ↦ (p : Measure X))).prod
        (Measure.pi fun _ : Fin n₂ ↦ (p : Measure X))).map (fun q ↦ sel q.1 q.2) := by
  let μ₁₂ : Measure (Fin (n₁ + n₂) → X) := Measure.pi fun _ : Fin (n₁ + n₂) ↦ (p : Measure X)
  let μ₁ : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ (p : Measure X)
  let μ₂ : Measure (Fin n₂ → X) := Measure.pi fun _ : Fin n₂ ↦ (p : Measure X)
  have hsplit := measurePreserving_finSplitEquiv n₁ n₂ (p : Measure X)
  have hcomap : (twoStageSelectKernel K₁ sel hsel) ∘ₘ μ₁₂ =
      ((K₁ ∥ₖ @Kernel.id (Fin n₂ → X) inferInstance).map (fun q ↦ sel q.1 q.2)) ∘ₘ
        (μ₁.prod μ₂) := by
    let κ := (K₁ ∥ₖ @Kernel.id (Fin n₂ → X) inferInstance).map (fun q ↦ sel q.1 q.2)
    have heq : (κ.comap (finSplitEquiv n₁ n₂ X) (MeasurableEquiv.measurable _)) ∘ₘ μ₁₂ =
        κ ∘ₘ (μ₁₂.map (finSplitEquiv n₁ n₂ X)) := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs κ.aemeasurable,
        lintegral_map (Kernel.measurable_coe κ hs) (MeasurableEquiv.measurable _)]
      rfl
    change (κ.comap (finSplitEquiv n₁ n₂ X) (MeasurableEquiv.measurable _)) ∘ₘ μ₁₂ = _
    rw [heq, hsplit.map_eq]
  rw [show μ₁₂.bind (twoStageSelectKernel K₁ sel hsel ·) =
      (twoStageSelectKernel K₁ sel hsel) ∘ₘ μ₁₂ from rfl, hcomap,
    ← Measure.map_comp _ _ hsel, Measure.prod_comp_left]

/-- End-to-end learning transfer for `twoStageSelectKernel`: if stage-1 produces candidates in a
measurable good set `G₁` with probability at least `1 - δ₁`, and for every `H ∈ G₁` stage-2
selects a hypothesis within `ε` of `target` with probability at least `1 - δ₂`, then the
two-stage kernel achieves `LearnsDist` with accuracy `ε` and failure probability `δ₁ + δ₂`. -/
lemma learnsDist_twoStageSelectKernel {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {n₁ n₂ m : ℕ}
    (K₁ : Kernel (Fin n₁ → X) (Fin m → ProbabilityMeasure X)) [IsMarkovKernel K₁]
    (sel : (Fin m → ProbabilityMeasure X) → (Fin n₂ → X) → ProbabilityMeasure X)
    (hsel : Measurable (fun q : (Fin m → ProbabilityMeasure X) × (Fin n₂ → X) ↦ sel q.1 q.2))
    (p target : ProbabilityMeasure X) {ε δ₁ δ₂ : ℝ} (hδ1 : 0 ≤ δ₁) (hδ2 : 0 ≤ δ₂)
    (G₁ : Set (Fin m → ProbabilityMeasure X)) (hG₁ : MeasurableSet G₁)
    (h1 : 1 - δ₁ ≤ (K₁ ∘ₘ (Measure.pi fun _ : Fin n₁ ↦ (p : Measure X))).real G₁)
    (h2 : ∀ H ∈ G₁, 1 - δ₂ ≤ (Measure.pi fun _ : Fin n₂ ↦ (p : Measure X)).real
      {S₂ : Fin n₂ → X | probTvDist (sel H S₂ : Measure X) (target : Measure X) ≤ ε}) :
    LearnsDist (twoStageSelectKernel K₁ sel hsel) p target ε (δ₁ + δ₂) := by
  let μ₁' : Measure (Fin m → ProbabilityMeasure X) :=
    K₁ ∘ₘ (Measure.pi fun _ : Fin n₁ ↦ (p : Measure X))
  let μ₂ : Measure (Fin n₂ → X) := Measure.pi fun _ : Fin n₂ ↦ (p : Measure X)
  let E : Set (ProbabilityMeasure X) :=
    {r : ProbabilityMeasure X | probTvDist (r : Measure X) (target : Measure X) ≤ ε}
  have hE : MeasurableSet E := measurableSet_ball_probTvDist target ε
  let Ejoint : Set ((Fin m → ProbabilityMeasure X) × (Fin n₂ → X)) :=
    (fun q : (Fin m → ProbabilityMeasure X) × (Fin n₂ → X) ↦ sel q.1 q.2) ⁻¹' E
  have hEj : MeasurableSet Ejoint := hsel hE
  rw [learnsDist_iff, twoStageSelectKernel_bind_pi K₁ sel hsel p,
    map_measureReal_apply hsel hE, Measure.real, Measure.prod_apply hEj]
  have hconst_prod :
      ENNReal.ofReal (1 - δ₂) * ENNReal.ofReal (1 - δ₁) ≤
        ∫⁻ H, μ₂ (Prod.mk H ⁻¹' Ejoint) ∂μ₁' := by
    have hG₁_le : ENNReal.ofReal (1 - δ₁) ≤ μ₁' G₁ := by
      have h1' : ENNReal.ofReal (1 - δ₁) ≤ ENNReal.ofReal (μ₁'.real G₁) :=
        ENNReal.ofReal_le_ofReal h1
      simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ₁' G₁)] using h1'
    calc
      ENNReal.ofReal (1 - δ₂) * ENNReal.ofReal (1 - δ₁)
          ≤ ENNReal.ofReal (1 - δ₂) * μ₁' G₁ := mul_le_mul_of_nonneg_left hG₁_le (by positivity)
      _ = ∫⁻ _ in G₁, ENNReal.ofReal (1 - δ₂) ∂μ₁' := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ H in G₁, μ₂ (Prod.mk H ⁻¹' Ejoint) ∂μ₁' := by
          refine setLIntegral_mono' hG₁ fun H hH ↦ ?_
          have h2H : ENNReal.ofReal (1 - δ₂) ≤ ENNReal.ofReal (μ₂.real (Prod.mk H ⁻¹' Ejoint)) :=
            ENNReal.ofReal_le_ofReal (h2 H hH)
          simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ₂ _)] using h2H
      _ ≤ ∫⁻ H, μ₂ (Prod.mk H ⁻¹' Ejoint) ∂μ₁' := setLIntegral_le_lintegral _ _
  have hfin : (∫⁻ H, μ₂ (Prod.mk H ⁻¹' Ejoint) ∂μ₁') ≠ ⊤ := by
    rw [← Measure.prod_apply hEj]
    exact measure_ne_top _ _
  have htoReal := ENNReal.toReal_mono hfin hconst_prod
  by_cases h12 : 1 - δ₂ ≤ 0 ∨ 1 - δ₁ ≤ 0
  · have hbound : 1 - (δ₁ + δ₂) ≤ 0 := by
      rcases h12 with h | h <;> linarith
    exact hbound.trans ENNReal.toReal_nonneg
  · push Not at h12
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h12.1.le, ENNReal.toReal_ofReal h12.2.le]
      at htoReal
    have hmul : 1 - (δ₁ + δ₂) ≤ (1 - δ₂) * (1 - δ₁) := by
      nlinarith
    exact hmul.trans htoReal

end KernelProducts

/-! ### 3. Binomial product-sum law and lower-tail Chernoff bound -/

section BinomialChernoff

/-- Sum of `Fintype.card ι` i.i.d. `Ber(1, 0, p)` coordinates has law `Bin(Fintype.card ι, p)`. -/
lemma hasLaw_sum_pi_bernoulli (ι : Type*) [Fintype ι] (p : unitInterval) :
    HasLaw (fun ω : ι → ℕ ↦ ∑ i : ι, ω i) Bin(Fintype.card ι, p)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    fun i ↦ (measurePreserving_eval (fun _ : ι ↦ Ber((1 : ℕ), 0, p)) i).hasLaw

private lemma sq_div_two_le_add_one_sub_mul_log {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / 2 ≤ t + (1 - t) * Real.log (1 - t) := by
  let g : ℝ → ℝ := fun x ↦ x + (1 - x) * Real.log (1 - x) - x ^ 2 / 2
  have hg_cont : ContinuousOn g (Set.Ico 0 1) := by
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Ico 0 1) :=
      Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ (sub_pos.mpr hx.2).ne'
    exact (continuousOn_id.add ((continuousOn_const.sub continuousOn_id).mul hlog)).sub
      ((continuousOn_id.pow 2).div_const 2)
  have hg_deriv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivAt g (-Real.log (1 - x) - x) x := by
    intro x hx
    rw [interior_Ico] at hx
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (0 - 1)) x :=
      (Real.hasDerivAt_log hx1).comp x h1
    have hmul : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
        ((0 - 1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (0 - 1))) x :=
      h1.mul hlog
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((((2 : ℕ) : ℝ) * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have hcomb : HasDerivAt g
        (1 + ((0 - 1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (0 - 1))) -
          (((2 : ℕ) : ℝ) * x ^ (2 - 1)) / 2) x :=
      ((hasDerivAt_id x).add hmul).sub hsq
    convert hcomb using 1
    field_simp [hx1]
    ring
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ico (0 : ℝ) 1)) :=
    fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ deriv g x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Ico] at hx
    rw [(hg_deriv x hx).deriv]
    have hlog_le : Real.log (1 - x) ≤ (1 - x) - 1 :=
      Real.log_le_sub_one_of_pos (sub_pos.mpr hx'.2)
    linarith
  have hg_mono : MonotoneOn g (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hg_cont hg_diff hg_nonneg
  have hle : g 0 ≤ g t := hg_mono (Set.left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- Multiplicative lower-tail Chernoff bound for native binomial random variables. -/
lemma binomial_lower_tail_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℕ} {p : unitInterval} (hX : HasLaw X Bin(m, p) P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    P.real {ω | (X ω : ℝ) ≤ (1 - t) * ((p : ℝ) * (m : ℝ))} ≤
      Real.exp (-t ^ 2 * (m : ℝ) * (p : ℝ) / 2) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let u : ℝ := Real.log (1 - t)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1t_lt : 1 - t < 1 := sub_lt_self 1 ht0
  have hu_neg : u < 0 := Real.log_neg h1t_pos h1t_lt
  have hexp_u : Real.exp u = 1 - t := Real.exp_log h1t_pos
  have hnatCast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, p) Bin(m, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hX_real : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, m, p) P := hnatCast.fun_comp hX
  have hmgf_eq : ∫ ω, Real.exp (u * (X ω : ℝ)) ∂P = (1 - (p : ℝ) * t) ^ m := by
    have h1 : mgf (fun ω ↦ (X ω : ℝ)) P u = mgf id Bin(ℝ, m, p) u := by
      rw [← hX_real.map_eq, mgf_id_map hX_real.aemeasurable]
    change mgf (fun ω ↦ (X ω : ℝ)) P u = _
    rw [h1, TauCeti.Probability.mgf_id_map_cast_binomial, hexp_u]
    ring_nf
  have hpt_le : (p : ℝ) * t ≤ 1 := (mul_le_mul p.2.2 ht1.le ht0.le zero_le_one).trans_eq (mul_one 1)
  have hbase_nn : 0 ≤ 1 - (p : ℝ) * t := sub_nonneg.mpr hpt_le
  have hbase_le : 1 - (p : ℝ) * t ≤ Real.exp (-(p : ℝ) * t) := by
    have h := Real.add_one_le_exp (-(p : ℝ) * t)
    linarith
  have hint_le : ∫ ω, Real.exp (u * (X ω : ℝ)) ∂P ≤ Real.exp (-(m : ℝ) * (p : ℝ) * t) := by
    rw [hmgf_eq]
    calc
      (1 - (p : ℝ) * t) ^ m ≤ (Real.exp (-(p : ℝ) * t)) ^ m :=
        pow_le_pow_left₀ hbase_nn hbase_le m
      _ = Real.exp ((m : ℝ) * (-(p : ℝ) * t)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) * (p : ℝ) * t) := by ring_nf
  let S : Set Ω := {ω | (X ω : ℝ) ≤ (1 - t) * ((p : ℝ) * (m : ℝ))}
  let c : ℝ := Real.exp (u * ((1 - t) * ((p : ℝ) * (m : ℝ))))
  have hc_pos : 0 < c := Real.exp_pos _
  have hS_sub : S ⊆ {ω | c ≤ Real.exp (u * (X ω : ℝ))} := by
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω hu_neg.le)
  have hf_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (u * (X ω : ℝ))) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      (aemeasurable_const.mul hX_real.aemeasurable)).aestronglyMeasurable
  have hf_int : Integrable (fun ω ↦ Real.exp (u * (X ω : ℝ))) P :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (ae_of_all P fun ω ↦
      ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu_neg.le (Nat.cast_nonneg _))⟩)
  have hmarkov : c * P.real {ω | c ≤ Real.exp (u * (X ω : ℝ))} ≤
      ∫ ω, Real.exp (u * (X ω : ℝ)) ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ (Real.exp_pos _).le) hf_int c
  have hP_mul : c * P.real S ≤ Real.exp (-(m : ℝ) * (p : ℝ) * t) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hS_sub) hc_pos.le).trans (hmarkov.trans hint_le)
  have hP_le : P.real S ≤ Real.exp (-(m : ℝ) * (p : ℝ) * (t + (1 - t) * u)) := by
    have hdiv : P.real S ≤ c⁻¹ * Real.exp (-(m : ℝ) * (p : ℝ) * t) := by
      rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hc_pos]
      simpa only [mul_comm] using hP_mul
    refine hdiv.trans_eq ?_
    dsimp only [c]
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hmp_nn : 0 ≤ (m : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg m) p.2.1
  have hrate := sq_div_two_le_add_one_sub_mul_log ht0.le ht1
  have hexp_arg : -(m : ℝ) * (p : ℝ) * (t + (1 - t) * u) ≤ -t ^ 2 * (m : ℝ) * (p : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hrate hmp_nn
    dsimp only [u]
    linarith
  exact hP_le.trans (Real.exp_le_exp.mpr hexp_arg)

end BinomialChernoff

/-! ### 4. Subset evaluation kernel and Bernoulli-mixture clean-subsample coupling -/

section BernoulliMixtureCoupling

/-- Stage-1 kernel evaluating a size-indexed family `A_sub` on all `2^n₁` subsets of `S₁`. -/
def subsetEvalKernel {X : Type*} [MeasurableSpace X]
    (A_sub : (k : ℕ) → Kernel (Fin k → X) (ProbabilityMeasure X)) (n₁ : ℕ) :
    Kernel (Fin n₁ → X) (Fin (Fintype.card (Finset (Fin n₁))) → ProbabilityMeasure X) :=
  let e := Fintype.equivFin (Finset (Fin n₁))
  kernelFinPi fun i ↦
    (A_sub (e.symm i).card).comap (fun S ↦ restrictSubset S (e.symm i))
      (measurable_restrictSubset (e.symm i))

/-- `subsetEvalKernel` is a Markov kernel whenever each `A_sub k` is a Markov kernel. -/
instance isMarkovKernel_subsetEvalKernel {X : Type*} [MeasurableSpace X]
    (A_sub : (k : ℕ) → Kernel (Fin k → X) (ProbabilityMeasure X))
    [∀ k, IsMarkovKernel (A_sub k)] (n₁ : ℕ) :
    IsMarkovKernel (subsetEvalKernel A_sub n₁) := by
  unfold subsetEvalKernel
  infer_instance

private lemma bernoulliMeasure_symm_eq {η : I} :
    (Ber((1 : ℕ), 0, η)).map (fun k : ℕ ↦ if k = 0 then (1 : ℕ) else 0) =
      Ber((1 : ℕ), 0, σ η) := by
  have hm : Measurable (fun k : ℕ ↦ if k = 0 then (1 : ℕ) else 0) := Measurable.of_discrete
  rw [map_bernoulliMeasure' (1 : ℕ) (0 : ℕ) hm η]
  simp only [one_ne_zero, ↓reduceIte, bernoulliMeasure_def, unitInterval.symm_symm]
  rw [add_comm]

private lemma mixProb_eq_map_bernoulli_prod {X : Type*} [MeasurableSpace X]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q p : ProbabilityMeasure X) :
    let η_I : I := ⟨η, hη0, hη1⟩
    let step : ℕ × X × X → X := fun z ↦ if z.1 = 1 then z.2.1 else z.2.2
    ((Ber((1 : ℕ), 0, η_I)).prod ((q : Measure X).prod (p : Measure X))).map step =
      (mixProb η hη0 hη1 q p : Measure X) := by
  classical
  intro η_I step
  have hstep : Measurable step :=
    Measurable.ite (measurable_fst (measurableSet_singleton 1))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hstep hs, Measure.prod_apply (hstep hs)]
  have hslice : ∀ b : ℕ,
      ((q : Measure X).prod (p : Measure X)) (Prod.mk b ⁻¹' (step ⁻¹' s)) =
        if b = 1 then (q : Measure X) s else (p : Measure X) s := by
    intro b
    by_cases hb : b = 1
    · have hpre : Prod.mk b ⁻¹' (step ⁻¹' s) = s ×ˢ Set.univ := by
        ext ⟨x, y⟩; simp [step, hb]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, hpre, Measure.prod_prod, measure_univ, mul_one]
    · have hpre : Prod.mk b ⁻¹' (step ⁻¹' s) = Set.univ ×ˢ s := by
        ext ⟨x, y⟩; simp [step, hb]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, hpre, Measure.prod_prod, measure_univ, one_mul]
  simp_rw [hslice]
  have hber : Ber((1 : ℕ), 0, η_I) =
      ENNReal.ofReal η • Measure.dirac 1 + ENNReal.ofReal (1 - η) • Measure.dirac 0 := by
    rw [bernoulliMeasure_def, ENNReal.smul_def, ENNReal.smul_def]
    congr 1
    · rw [show ((unitInterval.toNNReal η_I : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal η by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl]
    · rw [show ((unitInterval.toNNReal (σ η_I) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - η) by
        rw [← ENNReal.ofReal_coe_nnreal]; rfl]
  rw [hber, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h zero_ne_one, toMeasure_mixProb]
  simp [smul_eq_mul]

private lemma measurePreserving_mergeMixture {X : Type*} [MeasurableSpace X]
    {n₁ : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q p : ProbabilityMeasure X) :
    let η_I : I := ⟨η, hη0, hη1⟩
    let Pb : Measure (Fin n₁ → ℕ) := Measure.pi fun _ : Fin n₁ ↦ Ber((1 : ℕ), 0, η_I)
    let Pq : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ (q : Measure X)
    let Pp : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ (p : Measure X)
    let merge : (Fin n₁ → ℕ) × (Fin n₁ → X) × (Fin n₁ → X) → (Fin n₁ → X) :=
      fun z i ↦ if z.1 i = 1 then z.2.1 i else z.2.2 i
    MeasurePreserving merge (Pb.prod (Pq.prod Pp))
      (Measure.pi fun _ : Fin n₁ ↦ (mixProb η hη0 hη1 q p : Measure X)) := by
  classical
  intro η_I Pb Pq Pp merge
  let e2 : (Fin n₁ → X × X) ≃ᵐ (Fin n₁ → X) × (Fin n₁ → X) :=
    MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n₁)
  let e1 : (Fin n₁ → ℕ × X × X) ≃ᵐ (Fin n₁ → ℕ) × (Fin n₁ → X × X) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℕ (X × X) (Fin n₁)
  let Pqp_pi : Measure (Fin n₁ → X × X) :=
    Measure.pi fun _ : Fin n₁ ↦ (q : Measure X).prod (p : Measure X)
  let Pbqp_pi : Measure (Fin n₁ → ℕ × X × X) :=
    Measure.pi fun _ : Fin n₁ ↦
      (Ber((1 : ℕ), 0, η_I)).prod ((q : Measure X).prod (p : Measure X))
  have hmp2 : MeasurePreserving e2.symm (Pq.prod Pp) Pqp_pi :=
    (measurePreserving_arrowProdEquivProdArrow X X (Fin n₁)
      (fun _ ↦ (q : Measure X)) (fun _ ↦ (p : Measure X))).symm
  have hmp1_prod : MeasurePreserving (Prod.map id e2.symm)
      (Pb.prod (Pq.prod Pp)) (Pb.prod Pqp_pi) :=
    (MeasurePreserving.id Pb).prod hmp2
  have hmp1 : MeasurePreserving e1.symm (Pb.prod Pqp_pi) Pbqp_pi :=
    (measurePreserving_arrowProdEquivProdArrow ℕ (X × X) (Fin n₁)
      (fun _ ↦ Ber((1 : ℕ), 0, η_I)) (fun _ ↦ (q : Measure X).prod (p : Measure X))).symm
  let step : ℕ × X × X → X := fun z ↦ if z.1 = 1 then z.2.1 else z.2.2
  have hstep_meas : Measurable step :=
    Measurable.ite (measurable_fst (measurableSet_singleton 1))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hmp_step : MeasurePreserving step
      ((Ber((1 : ℕ), 0, η_I)).prod ((q : Measure X).prod (p : Measure X)))
      (mixProb η hη0 hη1 q p : Measure X) :=
    ⟨hstep_meas, mixProb_eq_map_bernoulli_prod hη0 hη1 q p⟩
  have hmp_pi : MeasurePreserving (fun (w : Fin n₁ → ℕ × X × X) i ↦ step (w i))
      Pbqp_pi (Measure.pi fun _ : Fin n₁ ↦ (mixProb η hη0 hη1 q p : Measure X)) :=
    measurePreserving_pi _ _ fun _ ↦ hmp_step
  have hcomp := (hmp_pi.comp hmp1).comp hmp1_prod
  have hfun : ((fun (w : Fin n₁ → ℕ × X × X) i ↦ step (w i)) ∘ ⇑e1.symm) ∘ Prod.map id ⇑e2.symm =
      merge := by
    ext ⟨b, xq, xp⟩ i
    rfl
  rwa [hfun] at hcomp

/-- **Bernoulli clean-subsample candidate generation bound.** Evaluating `A_sub` across all `2^n₁`
subsets of `S₁ ~ (mixProb η q p)^n₁` with `0 ≤ η < 1 / 2` and
`n₁ ≥ max (4 * n₀) ⌈16 * log (1 / δ₀)⌉` produces at least one candidate within `r` of `target`
with probability at least `1 - (δ₀ + δ₁)` whenever `A_sub k` achieves `(r, δ₁)`-learning from `p`
for all `k ≥ n₀`. -/
lemma exists_candidate_good_of_mixProb {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {n₁ : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1 / 2)
    (q p target : ProbabilityMeasure X)
    (A_sub : (k : ℕ) → Kernel (Fin k → X) (ProbabilityMeasure X))
    [∀ k, IsMarkovKernel (A_sub k)]
    {n₀ : ℕ} {r δ₀ δ₁ : ℝ} (hδ0 : 0 < δ₀)
    (hδ1_0 : 0 ≤ δ₁) (hδ1_le : δ₁ ≤ 1)
    (hn₁ : max (4 * n₀) (Nat.ceil (16 * Real.log (1 / δ₀))) ≤ n₁)
    (hlearn : ∀ ⦃k : ℕ⦄, n₀ ≤ k → LearnsDist (A_sub k) p target r δ₁) :
    1 - (δ₀ + δ₁) ≤
      ((subsetEvalKernel A_sub n₁) ∘ₘ
          (Measure.pi fun _ : Fin n₁ ↦ (mixProb η hη0 (by linarith) q p : Measure X))).real
        {H : Fin (Fintype.card (Finset (Fin n₁))) → ProbabilityMeasure X |
          ∃ i, probTvDist (H i : Measure X) (target : Measure X) ≤ r} := by
  classical
  by_cases hδ0_one : 1 ≤ δ₀
  · have hnonpos : 1 - (δ₀ + δ₁) ≤ 0 := by linarith
    exact hnonpos.trans measureReal_nonneg
  · have hδ0_lt : δ₀ < 1 := lt_of_not_ge hδ0_one
    have hlog_pos : 0 < Real.log (1 / δ₀) := Real.log_pos (one_lt_one_div hδ0 hδ0_lt)
    have hn₁_pos : 0 < n₁ := by
      have hceil_pos : 0 < Nat.ceil (16 * Real.log (1 / δ₀)) :=
        Nat.ceil_pos.mpr (by positivity)
      exact lt_of_lt_of_le hceil_pos ((le_max_right _ _).trans hn₁)
    have hη_le : η ≤ 1 := by linarith
    let u := mixProb η hη0 hη_le q p
    let η_I : I := ⟨η, hη0, hη_le⟩
    let Pb : Measure (Fin n₁ → ℕ) := Measure.pi fun _ : Fin n₁ ↦ Ber((1 : ℕ), 0, η_I)
    let Pq : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ (q : Measure X)
    let Pp : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ (p : Measure X)
    let merge : (Fin n₁ → ℕ) × (Fin n₁ → X) × (Fin n₁ → X) → (Fin n₁ → X) :=
      fun z i ↦ if z.1 i = 1 then z.2.1 i else z.2.2 i
    have hmp_merge := measurePreserving_mergeMixture (n₁ := n₁) hη0 hη_le q p
    let m : ℕ := Fintype.card (Finset (Fin n₁))
    let e := Fintype.equivFin (Finset (Fin n₁))
    let K₁ := subsetEvalKernel A_sub n₁
    let E_ball : Set (ProbabilityMeasure X) :=
      {r' : ProbabilityMeasure X | probTvDist (r' : Measure X) (target : Measure X) ≤ r}
    have hE_ball : MeasurableSet E_ball := measurableSet_ball_probTvDist target r
    let Good : Set (Fin m → ProbabilityMeasure X) :=
      {H : Fin m → ProbabilityMeasure X |
        ∃ i : Fin m, probTvDist (H i : Measure X) (target : Measure X) ≤ r}
    have hGood : MeasurableSet Good := by
      have heq : Good = ⋃ i : Fin m, Function.eval i ⁻¹' E_ball := by
        ext H; simp [Good, E_ball]
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) hE_ball
    let F : (Fin n₁ → X) → ℝ := fun S ↦ (K₁ S).real Good
    have hF_meas : Measurable F := (Measure.measurable_coe hGood).ennreal_toReal.comp K₁.measurable
    have hF_int_u : Integrable F (Measure.pi fun _ : Fin n₁ ↦ (u : Measure X)) :=
      Integrable.of_mem_Icc 0 1 hF_meas.aemeasurable
        (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    have hcomp_eq :
        (K₁ ∘ₘ (Measure.pi fun _ : Fin n₁ ↦ (u : Measure X))).real Good =
          ∫ z : (Fin n₁ → ℕ) × (Fin n₁ → X) × (Fin n₁ → X),
            F (merge z) ∂(Pb.prod (Pq.prod Pp)) := by
      change ((Measure.pi fun _ : Fin n₁ ↦ (u : Measure X)).bind (K₁ ·)).real Good = _
      rw [Measure.bind_apply_real K₁.aemeasurable hGood
        (Filter.Eventually.of_forall fun S ↦ measure_ne_top (K₁ S) Good),
        ← hmp_merge.map_eq,
        integral_map hmp_merge.measurable.aemeasurable hF_meas.aestronglyMeasurable]
    have hF_int_prod : Integrable (fun z ↦ F (merge z)) (Pb.prod (Pq.prod Pp)) :=
      hmp_merge.integrable_comp_of_integrable hF_int_u
    let G : (Fin n₁ → ℕ) → ℝ := fun b ↦
      ∫ xy : (Fin n₁ → X) × (Fin n₁ → X), F (merge (b, xy)) ∂(Pq.prod Pp)
    have hG_int : (∫ z, F (merge z) ∂(Pb.prod (Pq.prod Pp))) = ∫ b, G b ∂Pb :=
      integral_prod (fun z ↦ F (merge z)) hF_int_prod
    have hG_meas : AEStronglyMeasurable G Pb := hF_int_prod.integral_prod_left.aestronglyMeasurable
    have hG_nonneg : ∀ b, 0 ≤ G b := fun b ↦ integral_nonneg fun _ ↦ measureReal_nonneg
    let cleanSet : (Fin n₁ → ℕ) → Finset (Fin n₁) := fun b ↦ Finset.univ.filter fun i ↦ b i = 0
    let Bgood : Set (Fin n₁ → ℕ) := {b : Fin n₁ → ℕ | n₀ ≤ (cleanSet b).card}
    have hBgood : MeasurableSet Bgood := by
      have : Measurable (fun b : Fin n₁ → ℕ ↦ (cleanSet b).card) := Measurable.of_discrete
      exact this measurableSet_Ici
    have hG_good : ∀ b ∈ Bgood, 1 - δ₁ ≤ G b := by
      intro b hb
      let s := cleanSet b
      let i₀ := e s
      have hs_card : n₀ ≤ s.card := hb
      have hsub_Good : ∀ H : Fin m → ProbabilityMeasure X, H i₀ ∈ E_ball → H ∈ Good :=
        fun H hH ↦ ⟨i₀, hH⟩
      have hF_ge : ∀ xq xp : Fin n₁ → X,
          (A_sub s.card (restrictSubset xp s)).real E_ball ≤
            F (merge (b, xq, xp)) := by
        intro xq xp
        have hF_mono : (K₁ (merge (b, xq, xp))).real (Function.eval i₀ ⁻¹' E_ball) ≤
            F (merge (b, xq, xp)) :=
          measureReal_mono fun H hH ↦ hsub_Good H hH
        have hmap_eval :
            (K₁ (merge (b, xq, xp))).real (Function.eval i₀ ⁻¹' E_ball) =
              ((K₁ (merge (b, xq, xp))).map (Function.eval i₀)).real E_ball :=
          (map_measureReal_apply (measurable_pi_apply i₀) hE_ball).symm
        have hmarg : (K₁ (merge (b, xq, xp))).map (Function.eval i₀) =
            A_sub s.card (restrictSubset (merge (b, xq, xp)) s) := by
          unfold K₁ subsetEvalKernel
          rw [kernelFinPi_map_eval]
          dsimp only [i₀, e]
          rw [Kernel.comap_apply, Equiv.symm_apply_apply]
        have hclean_eq : restrictSubset (merge (b, xq, xp)) s = restrictSubset xp s := by
          ext j
          have hj_mem : s.orderEmbOfFin rfl j ∈ s :=
            Finset.orderEmbOfFin_mem s rfl j
          have hbj : b (s.orderEmbOfFin rfl j) = 0 := (Finset.mem_filter.mp hj_mem).2
          simp [restrictSubset, merge, hbj]
        rw [hmap_eval, hmarg, hclean_eq] at hF_mono
        exact hF_mono
      have hm_xy : Measurable (fun xy : (Fin n₁ → X) × (Fin n₁ → X) ↦ merge (b, xy)) :=
        measurable_pi_iff.mpr fun i ↦ by
          by_cases hbi : b i = 1
          · simp only [merge, hbi, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_fst
          · simp only [merge, hbi, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_snd
      have hint_xy : Integrable (fun xy : (Fin n₁ → X) × (Fin n₁ → X) ↦ F (merge (b, xy)))
          (Pq.prod Pp) :=
        Integrable.of_mem_Icc 0 1 (hF_meas.comp hm_xy).aemeasurable
          (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      rw [show G b = ∫ xq, ∫ xp, F (merge (b, xq, xp)) ∂Pp ∂Pq from
        integral_prod _ hint_xy]
      have hinner : ∀ xq, 1 - δ₁ ≤ ∫ xp, F (merge (b, xq, xp)) ∂Pp := by
        intro xq
        let g : (Fin s.card → X) → ℝ := fun S ↦ (A_sub s.card S).real E_ball
        have hg_meas : Measurable g :=
          (Measure.measurable_coe hE_ball).ennreal_toReal.comp (A_sub s.card).measurable
        have hmp_sub := measurePreserving_restrictSubset s (p : Measure X)
        have hA_learns : 1 - δ₁ ≤
            ((Measure.pi fun _ : Fin s.card ↦ (p : Measure X)).bind (A_sub s.card ·)).real
              E_ball :=
          (learnsDist_iff _ _ _ _ _).mp (hlearn hs_card)
        have hbind_eq :
            ((Measure.pi fun _ : Fin s.card ↦ (p : Measure X)).bind (A_sub s.card ·)).real
                E_ball =
              ∫ xp, g (restrictSubset xp s) ∂Pp := by
          rw [Measure.bind_apply_real (A_sub s.card).aemeasurable hE_ball
            (Filter.Eventually.of_forall fun _ ↦ measure_ne_top _ _),
            ← hmp_sub.map_eq,
            integral_map (measurable_restrictSubset s).aemeasurable hg_meas.aestronglyMeasurable]
        have hg_int : Integrable (fun xp ↦ g (restrictSubset xp s)) Pp :=
          Integrable.of_mem_Icc 0 1 (hg_meas.comp (measurable_restrictSubset s)).aemeasurable
            (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
        have hF_int_xp : Integrable (fun xp ↦ F (merge (b, xq, xp))) Pp := by
          refine Integrable.of_mem_Icc 0 1 ?_
            (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
          have hm_xp : Measurable (fun xp : Fin n₁ → X ↦ merge (b, xq, xp)) :=
            measurable_pi_iff.mpr fun i ↦ by
              by_cases hbi : b i = 1
              · simp only [merge, hbi, ↓reduceIte]; exact measurable_const
              · simp only [merge, hbi, ↓reduceIte]; exact measurable_pi_apply i
          exact (hF_meas.comp hm_xp).aemeasurable
        calc
          1 - δ₁ ≤ ∫ xp, g (restrictSubset xp s) ∂Pp := hA_learns.trans_eq hbind_eq
          _ ≤ ∫ xp, F (merge (b, xq, xp)) ∂Pp :=
            integral_mono hg_int hF_int_xp (fun xp ↦ hF_ge xq xp)
      calc
        1 - δ₁ = ∫ _xq, (1 - δ₁) ∂Pq := by simp [probReal_univ]
        _ ≤ ∫ xq, ∫ xp, F (merge (b, xq, xp)) ∂Pp ∂Pq := by
          refine integral_mono (integrable_const _) hint_xy.integral_prod_left hinner
    have hint_Pb_ge : (1 - δ₁) * Pb.real Bgood ≤ ∫ b, G b ∂Pb := by
      have hG_integrable : Integrable G Pb := hF_int_prod.integral_prod_left
      calc
        (1 - δ₁) * Pb.real Bgood = ∫ _ in Bgood, (1 - δ₁) ∂Pb := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ b in Bgood, G b ∂Pb :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hG_integrable.integrableOn hBgood hG_good
        _ ≤ ∫ b, G b ∂Pb :=
          setIntegral_le_integral hG_integrable (ae_of_all _ hG_nonneg)
    -- Now lower bound `Pb.real Bgood ≥ 1 - δ₀` via `binomial_lower_tail_le_exp`
    have hPb_good : 1 - δ₀ ≤ Pb.real Bgood := by
      let flip01 : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 0
      let Pb' : Measure (Fin n₁ → ℕ) := Measure.pi fun _ : Fin n₁ ↦ Ber((1 : ℕ), 0, σ η_I)
      have hmp_flip : MeasurePreserving (fun (b : Fin n₁ → ℕ) i ↦ flip01 (b i)) Pb Pb' :=
        measurePreserving_pi _ _ fun _ ↦ ⟨Measurable.of_discrete, bernoulliMeasure_symm_eq⟩
      have hsum_law : HasLaw (fun b : Fin n₁ → ℕ ↦ (cleanSet b).card)
          Bin(n₁, σ η_I) Pb := by
        have hsum_eq : (fun b : Fin n₁ → ℕ ↦ (cleanSet b).card) =
            fun b : Fin n₁ → ℕ ↦ ∑ i : Fin n₁, flip01 (b i) := by
          ext b
          simp only [cleanSet, flip01]
          rw [Finset.card_filter]
        rw [hsum_eq]
        simpa only [Fintype.card_fin] using
          (hasLaw_sum_pi_bernoulli (Fin n₁) (σ η_I)).fun_comp hmp_flip.hasLaw
      have hcher :
          Pb.real {b : Fin n₁ → ℕ | ((cleanSet b).card : ℝ) ≤
              (1 - 1 / 2) * ((σ η_I : ℝ) * n₁)} ≤
            Real.exp (-((σ η_I : ℝ) * n₁) * (1 / 2 : ℝ) ^ 2 / 2) := by
        have h := binomial_lower_tail_le_exp hsum_law (t := 1 / 2) (by norm_num) (by norm_num)
        rwa [show -(1 / 2 : ℝ) ^ 2 * (n₁ : ℝ) * (σ η_I : ℝ) / 2 =
            -((σ η_I : ℝ) * n₁) * (1 / 2 : ℝ) ^ 2 / 2 by ring] at h
      have hη_gt : (1 / 2 : ℝ) < (σ η_I : ℝ) := by
        change (1 / 2 : ℝ) < 1 - η
        linarith
      have hn₁_real_ge : 16 * Real.log (1 / δ₀) ≤ (n₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr ((le_max_right _ _).trans hn₁))
      have hn₁_n₀ : 4 * n₀ ≤ n₁ := (le_max_left _ _).trans hn₁
      have hcompl_sub : Pb.real (Bgoodᶜ) ≤
          Pb.real {b : Fin n₁ → ℕ | ((cleanSet b).card : ℝ) ≤
            (1 - 1 / 2) * ((σ η_I : ℝ) * n₁)} := by
        refine measureReal_mono fun b hb ↦ ?_
        have hlt : (cleanSet b).card < n₀ := not_le.mp hb
        have hn₀_lt : ((cleanSet b).card : ℝ) < n₀ := by exact_mod_cast hlt
        have hn1_ge_n0 : (n₀ : ℝ) ≤ (1 - 1 / 2) * ((σ η_I : ℝ) * n₁) := by
          have hn4 : (4 : ℝ) * n₀ ≤ n₁ := by exact_mod_cast hn₁_n₀
          nlinarith
        exact hn₀_lt.le.trans hn1_ge_n0
      have hexp_le : Real.exp (-((σ η_I : ℝ) * n₁) * (1 / 2 : ℝ) ^ 2 / 2) ≤ δ₀ := by
        have harg : Real.log δ₀ ≥ -((σ η_I : ℝ) * n₁) * (1 / 2 : ℝ) ^ 2 / 2 := by
          rw [show Real.log δ₀ = -Real.log (1 / δ₀) by rw [one_div, Real.log_inv, neg_neg]]
          have hn_pos_r : (0 : ℝ) < n₁ := by exact_mod_cast hn₁_pos
          nlinarith
        calc
          Real.exp (-((σ η_I : ℝ) * n₁) * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (Real.log δ₀) :=
            Real.exp_le_exp.mpr harg
          _ = δ₀ := Real.exp_log hδ0
      have hbad_le : Pb.real (Bgoodᶜ) ≤ δ₀ := hcompl_sub.trans (hcher.trans hexp_le)
      have hcomp_sum : Pb.real Bgood + Pb.real (Bgoodᶜ) = 1 :=
        (measureReal_add_measureReal_compl hBgood).trans probReal_univ
      linarith
    have hmul_nonneg : 0 ≤ 1 - δ₁ := sub_nonneg.mpr hδ1_le
    have hprod_ge : (1 - δ₁) * (1 - δ₀) ≤ (1 - δ₁) * Pb.real Bgood :=
      mul_le_mul_of_nonneg_left hPb_good hmul_nonneg
    have hbound : 1 - (δ₀ + δ₁) ≤ (1 - δ₁) * (1 - δ₀) := by
      have h01 : 0 ≤ δ₀ * δ₁ := mul_nonneg hδ0.le hδ1_0
      nlinarith
    rw [hcomp_eq, hG_int]
    exact hbound.trans (hprod_ge.trans hint_Pb_ge)

end BernoulliMixtureCoupling

end Papers.arxiv_2406_17814

end
