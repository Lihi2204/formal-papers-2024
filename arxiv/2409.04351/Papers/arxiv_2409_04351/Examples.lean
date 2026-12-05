module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.TruncatedNormalTv
public import Papers.arxiv_2409_04351.HilbertContraction
public import Papers.arxiv_2409_04351.WassersteinContraction

import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.TruncatedNormal.Measurability

/-!
# Worked POMDP Examples for Expected and Uniform Filter Stability

Formalizes Section 6 (`L1157–1275`) of Demirci, Kara, and Yüksel (`arXiv:2409.04351v1`):
- `DiscreteState`: finite discrete metric state space $\mathbb{X} = \{0, \dots, n - 1\}$ with
  diameter $D = 1$ (`stateDiam_discreteState`, `L1159–1163`).
- `ex1Pomdp`, `dobrushinErgodicCoeff_ex1`, `mainAssumption_ex1`, and `ex1_policy_loss_bound`:
  4-state finite POMDP (`Example ex1`, `L1164–1204`) with $\delta(Q) = 2\varepsilon$, $\alpha = 1$,
  and finite-window policy loss bounded by
  $\frac{2 \|c\|_\infty}{(1 - \beta)^2} (1 - \varepsilon)^N$.
- `contEPomdp`, `stateDiam_unitIcc`, `mainAssumption_contE`, `contE_policy_loss_bound`, and
  `mixingKernelAssumption_contE_uniform`: uncountable state space $\mathbb{X} = [0, 1]$ with
  truncated Gaussian transitions (`Example ContE`, `L1208–1239`), establishing
  $\alpha = \frac{\sqrt{2}}{\sqrt{v}\sqrt{\pi}}$, the corresponding geometric finite-window policy
  loss bound for any finite observation channel, and projective mixing for uniform observation
  channels (`L1238–1239`).
- `ex3Pomdp`, `mixingKernelAssumption_ex3`, `ex3_action_contraction_rate_sup`, and
  `ex3_uniform_tv_bound`: 3-state finite POMDP (`Example ex3`, `L1244–1275`) satisfying projective
  mixing with $\varepsilon_0 = \sqrt{1/3}$, $\varepsilon_1 = 1/2$, uniform Hilbert contraction rate
  $r = \frac{4 - \varepsilon}{4 + \varepsilon}$, and geometric decay of uniform sample-path total
  variation stability $\bar{L}_{TV}^{N+1}$.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Section 6.1 (`L1159–1163`): `DiscreteState`, `stateDiam_discreteState`.
- Example `\label{ex1}` (`L1164–1204`): `ex1Pomdp`, `dobrushinErgodicCoeff_ex1`,
  `mainAssumption_ex1`, `ex1_policy_loss_bound`.
- Example `\label{ContE}` (`L1208–1239`): `contEPomdp`, `stateDiam_unitIcc`,
  `mainAssumption_contE`, `contE_policy_loss_bound`, `mixingKernelAssumption_contE_uniform`.
- Example `\label{ex3}` (`L1244–1275`): `ex3Pomdp`, `mixingKernelAssumption_ex3`,
  `ex3_action_contraction_rate_sup`, `ex3_uniform_tv_bound`.

## Formalization Notes

- In `L1198–1202` (`Example ex1`), the paper writes $\|c\|_\infty (2 - \beta)(1 - \varepsilon)^N$,
  omitting the $(1 - \beta)^{-2}$ factor from the discounted Wasserstein series (`Errata.lean`).
- In `L1231–1235` (`Example ContE`), the paper writes
  $(1 + (p - 1)\beta) (\alpha(2 - \delta(Q))/2)^N$, omitting $(1 - \beta)^{-2}$ and replacing
  $(1 - \beta) + \alpha \beta \max(1, p)$ by $1 + (p - 1)\beta$ (`Errata.lean`).
- In `L1273` (`Example ex3`), the paper evaluates
  $\sup_{u \in \{0, 1\}} \frac{1 - \varepsilon_u^2 \varepsilon}{1 + \varepsilon_u^2 \varepsilon}$
  for $\varepsilon_0 = \sqrt{1/3}$ and $\varepsilon_1 = 1/2$ as
  $\frac{3 - \varepsilon}{3 + \varepsilon}$ rather than $\frac{4 - \varepsilon}{4 + \varepsilon}$
  (`Errata.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

/-! ### Discrete Metric State Space (`L1159–1163`) -/

section DiscreteStateSpace

/-- Finite discrete state space $\mathbb{X} = \{0, \dots, n - 1\}$ equipped with the discrete
$\sigma$-algebra and discrete $0\text{–}1$ metric (`L1159–1162`). -/
structure DiscreteState (n : ℕ) where
  /-- Canonical index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq, Fintype

@[ext]
lemma DiscreteState.ext {n : ℕ} {x y : DiscreteState n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance (n : ℕ) [NeZero n] : Nonempty (DiscreteState n) :=
  ⟨⟨0⟩⟩

instance (n : ℕ) : MeasurableSpace (DiscreteState n) := ⊤

instance (n : ℕ) : MeasurableSingletonClass (DiscreteState n) :=
  ⟨fun _ ↦ trivial⟩

instance (n : ℕ) : MetricSpace (DiscreteState n) where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    split_ifs <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

/-- Definitional evaluation of the discrete metric on `DiscreteState n`. -/
@[simp]
lemma DiscreteState.dist_def {n : ℕ} (x y : DiscreteState n) :
    dist x y = if x = y then 0 else 1 := rfl

instance (n : ℕ) : DiscreteTopology (DiscreteState n) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [Metric.isOpen_iff]
  intro y hy
  obtain rfl : y = x := Set.mem_singleton_iff.mp hy
  refine ⟨1 / 2, by norm_num, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, DiscreteState.dist_def] at hz
  split_ifs at hz with hzx
  · exact Set.mem_singleton_iff.mpr hzx
  · linarith

instance (n : ℕ) : BorelSpace (DiscreteState n) where
  measurable_eq :=
    le_antisymm (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top

/-- Diameter of the discrete metric space $\mathbb{X} = \{0, \dots, n - 1\}$ for $n \ge 2$ is
$D = 1$ (`L1163`). -/
theorem stateDiam_discreteState (n : ℕ) (hn : 2 ≤ n) : stateDiam (DiscreteState n) = 1 := by
  rw [stateDiam_def]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rw [DiscreteState.dist_def]
    split_ifs <;> norm_num
  · let x₀ : DiscreteState n := ⟨⟨0, by omega⟩⟩
    let x₁ : DiscreteState n := ⟨⟨1, by omega⟩⟩
    have hne : x₀ ≠ x₁ := fun h ↦ by
      have hval : (x₀.val : ℕ) = (x₁.val : ℕ) := congrArg (fun z ↦ (z.val : ℕ)) h
      simp [x₀, x₁] at hval
    have hdist : dist x₀ x₁ = 1 := by simp [DiscreteState.dist_def, hne]
    calc
      (1 : ℝ) = dist x₀ x₁ := hdist.symm
      _ ≤ Metric.diam (Set.univ : Set (DiscreteState n)) :=
            Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
              (Set.mem_univ x₀) (Set.mem_univ x₁)

end DiscreteStateSpace

/-! ### Finite Stochastic Kernels and Total Variation Helpers -/

section KernelHelpers

/-- Discrete measure on `β` assigning weight `ENNReal.ofReal (p b)` to each singleton `{b}`. -/
@[expose]
noncomputable def finiteStochasticMeasure {β : Type*} [MeasurableSpace β] (p : β → ℝ) :
    Measure β :=
  Measure.sum fun b : β ↦ ENNReal.ofReal (p b) • Measure.dirac b

private lemma finiteStochasticMeasure_apply_singleton {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : β → ℝ) (b : β) :
    finiteStochasticMeasure p {b} = ENNReal.ofReal (p b) := by
  classical
  have := Fintype.ofFinite β
  rw [finiteStochasticMeasure, Measure.sum_apply _ (measurableSet_singleton b), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton b)]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro hb
    exact absurd (Finset.mem_univ b) hb

private lemma finiteStochasticMeasure_real_singleton {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {p : β → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (b : β) :
    (finiteStochasticMeasure p).real {b} = p b := by
  rw [measureReal_def, finiteStochasticMeasure_apply_singleton, ENNReal.toReal_ofReal (hp_nonneg b)]

private lemma isProbabilityMeasure_finiteStochasticMeasure {β : Type*} [Fintype β]
    [MeasurableSpace β] {p : β → ℝ}
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : β, p b = 1) :
    IsProbabilityMeasure (finiteStochasticMeasure p) where
  measure_univ := by
    rw [finiteStochasticMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hp_nonneg b), hp_sum, ENNReal.ofReal_one]

/-- Markov kernel on a countable domain `α` into a measurable space `β` defined by a
stochastic matrix `P : α → β → ℝ`. -/
@[expose]
noncomputable def finiteStochasticKernel {α β : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β]
    (P : α → β → ℝ) : Kernel α β :=
  Kernel.ofFunOfCountable fun a ↦ finiteStochasticMeasure (P a)

lemma isMarkovKernel_finiteStochasticKernel {α β : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β]
    {P : α → β → ℝ} (hnonneg : ∀ a b, 0 ≤ P a b) (hsum : ∀ a, ∑ b : β, P a b = 1) :
    IsMarkovKernel (finiteStochasticKernel P) :=
  ⟨fun a ↦ isProbabilityMeasure_finiteStochasticMeasure (hnonneg a) (hsum a)⟩

private lemma finiteStochasticKernel_real_singleton {α β : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : α → β → ℝ} (hnonneg : ∀ a b, 0 ≤ P a b) (a : α) (b : β) :
    (finiteStochasticKernel P a).real {b} = P a b :=
  finiteStochasticMeasure_real_singleton (hnonneg a) b

private lemma finite_measureReal_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  have hunion : (⋃ x ∈ s, ({x} : Set α)) = (s : Set α) := by
    ext x
    simp
  have hdisj : (s : Set α).PairwiseDisjoint (fun x : α ↦ ({x} : Set α)) :=
    fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy
  conv_lhs => rw [← hunion]
  exact measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)
    (fun x _ ↦ measure_ne_top μ {x})

private lemma tvDist_eq_sum_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = ∑ x : α, |μ.real {x} - ν.real {x}| := by
  classical
  let s : Set α := {x : α | μ.real {x} ≤ ν.real {x}}
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  have hle_on : μ.restrict s ≤ ν.restrict s := by
    rw [Measure.le_iff]
    intro A _
    rw [Measure.restrict_apply' hs, Measure.restrict_apply' hs]
    have h1 : μ (A ∩ s) = ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ s), μ {x} := by
      have hu : (⋃ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ s), ({x} : Set α)) = A ∩ s := by
        ext x; simp
      conv_lhs => rw [← hu]
      exact measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)
    have h2 : ν (A ∩ s) = ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ s), ν {x} := by
      have hu : (⋃ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ s), ({x} : Set α)) = A ∩ s := by
        ext x; simp
      conv_lhs => rw [← hu]
      exact measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)
    rw [h1, h2]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxs : x ∈ s := (Finset.mem_filter.mp hx).2.2
    have hreal : μ.real {x} ≤ ν.real {x} := hxs
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_le_toReal (measure_ne_top μ {x}) (measure_ne_top ν {x})] at hreal
  have hge_on_compl : ν.restrict sᶜ ≤ μ.restrict sᶜ := by
    rw [Measure.le_iff]
    intro A _
    rw [Measure.restrict_apply' hs.compl, Measure.restrict_apply' hs.compl]
    have h1 : ν (A ∩ sᶜ) = ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ sᶜ), ν {x} := by
      have hu : (⋃ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ sᶜ), ({x} : Set α)) = A ∩ sᶜ := by
        ext x; simp
      conv_lhs => rw [← hu]
      exact measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)
    have h2 : μ (A ∩ sᶜ) = ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ sᶜ), μ {x} := by
      have hu : (⋃ x ∈ Finset.univ.filter (fun x ↦ x ∈ A ∩ sᶜ), ({x} : Set α)) = A ∩ sᶜ := by
        ext x; simp
      conv_lhs => rw [← hu]
      exact measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)
    rw [h1, h2]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxs : x ∉ s := (Finset.mem_filter.mp hx).2.2
    have hreal : ν.real {x} ≤ μ.real {x} := le_of_not_ge hxs
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_le_toReal (measure_ne_top ν {x}) (measure_ne_top μ {x})] at hreal
  have hhahn : IsHahnDecomposition μ ν s := ⟨hs, hle_on, hge_on_compl⟩
  let fs : Finset α := Finset.univ.filter (fun x ↦ x ∈ s)
  have hfs_coe : (fs : Set α) = s := by
    ext x
    simp [fs]
  rw [hhahn.tvDist_eq, ← hfs_coe, ← Finset.coe_compl,
    finite_measureReal_eq_sum ν fs, finite_measureReal_eq_sum μ fs,
    finite_measureReal_eq_sum μ fsᶜ, finite_measureReal_eq_sum ν fsᶜ,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hs1 : ∑ x ∈ fs, (ν.real {x} - μ.real {x}) = ∑ x ∈ fs, |μ.real {x} - ν.real {x}| := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxs : μ.real {x} ≤ ν.real {x} := (Finset.mem_filter.mp hx).2
    rw [abs_of_nonpos (sub_nonpos.mpr hxs), neg_sub]
  have hs2 : ∑ x ∈ fsᶜ, (μ.real {x} - ν.real {x}) = ∑ x ∈ fsᶜ, |μ.real {x} - ν.real {x}| := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxs : ν.real {x} ≤ μ.real {x} := by
      have : x ∉ s := by simpa [fs] using hx
      exact le_of_not_ge this
    rw [abs_of_nonneg (sub_nonneg.mpr hxs)]
  rw [hs1, hs2]
  exact Finset.sum_add_sum_compl fs (fun x ↦ |μ.real {x} - ν.real {x}|)

private lemma tvDist_comap_subtype_Icc_le (μ' ν' : Measure ℝ)
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    tvDist (μ'.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (ν'.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ≤ tvDist μ' ν' := by
  classical
  let emb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let μ : Measure (Set.Icc (0 : ℝ) 1) := μ'.comap Subtype.val
  let ν : Measure (Set.Icc (0 : ℝ) 1) := ν'.comap Subtype.val
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [emb.comap_apply]
    exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ' Set.univ)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [emb.comap_apply]
    exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top ν' Set.univ)
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite ν := inferInstance
  let s : Set (Set.Icc (0 : ℝ) 1) :=
    {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}
  have hs : MeasurableSet s :=
    measurableSet_le (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
  have hle_on : μ.restrict s ≤ ν.restrict s := by
    have hμ_ac : μ ≪ μ + ν := (Measure.le_add_right le_rfl).absolutelyContinuous
    have hν_ac : ν ≪ μ + ν := (Measure.le_add_left le_rfl).absolutelyContinuous
    conv_lhs => rw [← μ.withDensity_rnDeriv_eq (μ + ν) hμ_ac]
    conv_rhs => rw [← ν.withDensity_rnDeriv_eq (μ + ν) hν_ac]
    rw [restrict_withDensity hs, restrict_withDensity hs]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    exact hx
  have hge_on_compl : ν.restrict sᶜ ≤ μ.restrict sᶜ := by
    have hμ_ac : μ ≪ μ + ν := (Measure.le_add_right le_rfl).absolutelyContinuous
    have hν_ac : ν ≪ μ + ν := (Measure.le_add_left le_rfl).absolutelyContinuous
    conv_lhs => rw [← ν.withDensity_rnDeriv_eq (μ + ν) hν_ac]
    conv_rhs => rw [← μ.withDensity_rnDeriv_eq (μ + ν) hμ_ac]
    rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    simp only [s, mem_compl_iff, mem_ofPred_eq, not_le] at hx
    exact hx.le
  have hhahn : IsHahnDecomposition μ ν s := ⟨hs, hle_on, hge_on_compl⟩
  have htv_eq : tvDist μ ν = ν.real s - μ.real s + (μ.real sᶜ - ν.real sᶜ) :=
    hhahn.tvDist_eq
  let A₁ : Set ℝ := Subtype.val '' s
  let A₂ : Set ℝ := Subtype.val '' sᶜ
  have hA₁_meas : MeasurableSet A₁ := emb.measurableSet_image.mpr hs
  have hA₂_meas : MeasurableSet A₂ := emb.measurableSet_image.mpr hs.compl
  have hdisj : Disjoint A₁ A₂ :=
    Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  have hμs : μ.real s = μ'.real A₁ := by
    rw [measureReal_def, measureReal_def, emb.comap_apply]
  have hνs : ν.real s = ν'.real A₁ := by
    rw [measureReal_def, measureReal_def, emb.comap_apply]
  have hμsc : μ.real sᶜ = μ'.real A₂ := by
    rw [measureReal_def, measureReal_def, emb.comap_apply]
  have hνsc : ν.real sᶜ = ν'.real A₂ := by
    rw [measureReal_def, measureReal_def, emb.comap_apply]
  let φ : ℝ → ℝ := fun x ↦ A₂.indicator (fun _ ↦ (1 : ℝ)) x - A₁.indicator (fun _ ↦ (1 : ℝ)) x
  have hφ_meas : Measurable φ :=
    (measurable_const.indicator hA₂_meas).sub (measurable_const.indicator hA₁_meas)
  have hφ_bound : ∀ x : ℝ, |φ x| ≤ 1 := by
    intro x
    dsimp only [φ]
    by_cases hx₁ : x ∈ A₁
    · have hx₂ : x ∉ A₂ := Set.disjoint_left.mp hdisj hx₁
      simp [hx₁, hx₂]
    · by_cases hx₂ : x ∈ A₂ <;> simp [hx₁, hx₂]
  have hφ_bm : IsBoundedMeasurable φ := ⟨hφ_meas, 1, hφ_bound⟩
  have heval_μ' : measureEval μ' φ = μ'.real A₂ - μ'.real A₁ := by
    rw [measureEval_apply]
    dsimp only [φ]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA₂_meas)
        ((integrable_const (1 : ℝ)).indicator hA₁_meas),
      integral_indicator hA₂_meas, integral_indicator hA₁_meas,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have heval_ν' : measureEval ν' φ = ν'.real A₂ - ν'.real A₁ := by
    rw [measureEval_apply]
    dsimp only [φ]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA₂_meas)
        ((integrable_const (1 : ℝ)).indicator hA₁_meas),
      integral_indicator hA₂_meas, integral_indicator hA₁_meas,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  calc
    tvDist μ ν = ν'.real A₁ - μ'.real A₁ + (μ'.real A₂ - ν'.real A₂) := by
          rw [htv_eq, hμs, hνs, hμsc, hνsc]
    _ = measureEval μ' φ - measureEval ν' φ := by
          rw [heval_μ', heval_ν']
          ring
    _ ≤ |measureEval μ' φ - measureEval ν' φ| := le_abs_self _
    _ ≤ tvDist μ' ν' * supNorm φ := abs_measureEval_sub_le_tvDist_mul_supNorm μ' ν' hφ_bm
    _ ≤ tvDist μ' ν' * 1 :=
          mul_le_mul_of_nonneg_left (supNorm_le_of_nonneg zero_le_one hφ_bound) tvDist_nonneg
    _ = tvDist μ' ν' := mul_one _

end KernelHelpers

/-! ### Example `ex1`: 4-State Finite POMDP (`L1164–1204`) -/

section Example1

/-- Controlled state transition probabilities $\mathcal{T}_0, \mathcal{T}_1$ for the
four-state POMDP example. -/
@[expose]
noncomputable def ex1TransProb (xu : DiscreteState 4 × Fin 2) (x' : DiscreteState 4) : ℝ :=
  match xu.2.val, xu.1.val.val, x'.val.val with
  | 0, 0, 0 => 1 / 2
  | 0, 0, 1 => 1 / 3
  | 0, 0, 2 => 1 / 6
  | 0, 0, _ => 0
  | 0, 1, 0 => 0
  | 0, 1, 1 => 1 / 2
  | 0, 1, 2 => 1 / 6
  | 0, 1, _ => 1 / 3
  | 0, 2, 0 => 1 / 2
  | 0, 2, 1 => 1 / 6
  | 0, 2, 2 => 0
  | 0, 2, _ => 1 / 3
  | 0, _, 0 => 1 / 3
  | 0, _, 1 => 1 / 3
  | 0, _, 2 => 1 / 3
  | 0, _, _ => 0
  | _, 0, 0 => 1 / 3
  | _, 0, 1 => 1 / 2
  | _, 0, 2 => 1 / 6
  | _, 0, _ => 0
  | _, 1, 0 => 0
  | _, 1, 1 => 1 / 3
  | _, 1, 2 => 1 / 2
  | _, 1, _ => 1 / 6
  | _, 2, 0 => 1 / 2
  | _, 2, 1 => 1 / 3
  | _, 2, 2 => 0
  | _, 2, _ => 1 / 6
  | _, _, 0 => 1 / 3
  | _, _, 1 => 1 / 3
  | _, _, 2 => 1 / 3
  | _, _, _ => 0

lemma ex1TransProb_nonneg (xu : DiscreteState 4 × Fin 2) (x' : DiscreteState 4) :
    0 ≤ ex1TransProb xu x' := by
  rcases xu with ⟨⟨x, hx⟩, ⟨u, hu⟩⟩
  rcases x' with ⟨x', hx'⟩
  interval_cases x <;> interval_cases u <;> interval_cases x' <;>
    simp [ex1TransProb]

lemma ex1TransProb_sum (xu : DiscreteState 4 × Fin 2) :
    ∑ x' : DiscreteState 4, ex1TransProb xu x' = 1 := by
  rcases xu with ⟨⟨x, hx⟩, ⟨u, hu⟩⟩
  let e : DiscreteState 4 ≃ Fin 4 :=
    ⟨fun s ↦ s.val, fun i ↦ ⟨i⟩, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e
    (fun s : DiscreteState 4 ↦ ex1TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩) s)
    (fun i : Fin 4 ↦ ex1TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩) ⟨i⟩)
    (fun ⟨_⟩ ↦ rfl)]
  rw [Fin.sum_univ_four]
  interval_cases x <;> interval_cases u <;> simp [ex1TransProb] <;> norm_num

/-- Observation channel probabilities $Q$ for the four-state POMDP example. -/
@[expose]
def ex1ObsProb (ε : ℝ) (x : DiscreteState 4) (y : Fin 2) : ℝ :=
  if x.val.val ≤ 1 then
    if y.val = 0 then 1 - ε else ε
  else
    if y.val = 0 then ε else 1 - ε

lemma ex1ObsProb_nonneg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (x : DiscreteState 4) (y : Fin 2) :
    0 ≤ ex1ObsProb ε x y := by
  dsimp only [ex1ObsProb]
  split_ifs <;> linarith

lemma ex1ObsProb_sum (ε : ℝ) (x : DiscreteState 4) :
    ∑ y : Fin 2, ex1ObsProb ε x y = 1 := by
  rw [Fin.sum_univ_two]
  dsimp only [ex1ObsProb]
  simp only [Fin.val_zero, Fin.val_one]
  split_ifs <;> first | contradiction | ring

/-- 4-state finite POMDP from `Example ex1` (`L1164–1192`), with state space
$\mathbb{X} = \{0, 1, 2, 3\}$, observation space $\mathbb{Y} = \{0, 1\}$, action space
$\mathbb{U} = \{0, 1\}$, transition matrices $\mathcal{T}_0, \mathcal{T}_1$, and observation
matrix $Q$. -/
@[expose]
noncomputable def ex1Pomdp (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    POMDPModel (DiscreteState 4) (Fin 2) (Fin 2) where
  transKernel := finiteStochasticKernel ex1TransProb
  isMarkovKernel_trans :=
    isMarkovKernel_finiteStochasticKernel ex1TransProb_nonneg ex1TransProb_sum
  obsKernel := finiteStochasticKernel (ex1ObsProb ε)
  isMarkovKernel_obs :=
    isMarkovKernel_finiteStochasticKernel (ex1ObsProb_nonneg hε₀ hε₁) (ex1ObsProb_sum ε)
  cost := c
  measurable_cost := fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Definitional unfolding of `ex1Pomdp`. -/
lemma ex1Pomdp_def (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ex1Pomdp c ε hε₀ hε₁ =
      { transKernel := finiteStochasticKernel ex1TransProb
        isMarkovKernel_trans :=
          isMarkovKernel_finiteStochasticKernel ex1TransProb_nonneg ex1TransProb_sum
        obsKernel := finiteStochasticKernel (ex1ObsProb ε)
        isMarkovKernel_obs :=
          isMarkovKernel_finiteStochasticKernel (ex1ObsProb_nonneg hε₀ hε₁) (ex1ObsProb_sum ε)
        cost := c
        measurable_cost := fun _ _ ↦ (Set.toFinite _).measurableSet } := rfl

@[simp]
lemma ex1Pomdp_cost (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (ex1Pomdp c ε hε₀ hε₁).cost = c := rfl

/-- Dobrushin ergodic coefficient of the observation channel in `ex1Pomdp` is
$\delta(Q) = 2\varepsilon$ (`L1194`). -/
theorem dobrushinErgodicCoeff_ex1 (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    dobrushinErgodicCoeff (ex1Pomdp c ε hε₀ hε₁).obsKernel = 2 * ε := by
  have h12ε : 0 ≤ 1 - 2 * ε := by linarith
  have hpos : 0 < 1 - ε - ε := by linarith
  have hneg : ε - (1 - ε) < 0 := by linarith
  have hpair : ∀ x x' : DiscreteState 4,
      tvDist ((ex1Pomdp c ε hε₀ hε₁).obsKernel x) ((ex1Pomdp c ε hε₀ hε₁).obsKernel x') ≤
        2 * (1 - 2 * ε) := by
    intro x x'
    rw [tvDist_eq_sum_fintype, Fin.sum_univ_two]
    change |((finiteStochasticKernel (ex1ObsProb ε)) x).real {0} -
          ((finiteStochasticKernel (ex1ObsProb ε)) x').real {0}| +
        |((finiteStochasticKernel (ex1ObsProb ε)) x).real {1} -
          ((finiteStochasticKernel (ex1ObsProb ε)) x').real {1}| ≤ 2 * (1 - 2 * ε)
    simp only [finiteStochasticKernel_real_singleton (ex1ObsProb_nonneg hε₀ hε₁)]
    dsimp only [ex1ObsProb]
    simp only [Fin.val_zero, Fin.val_one]
    split_ifs <;>
      simp only [sub_self, abs_zero, add_zero, abs_of_pos hpos, abs_of_neg hneg] <;>
      linarith
  have hle : ProbabilityTheory.dobrushinCoeff (ex1Pomdp c ε hε₀ hε₁).obsKernel ≤ 1 - 2 * ε :=
    (ProbabilityTheory.dobrushinCoeff_le_iff h12ε).mpr hpair
  have hge : 1 - 2 * ε ≤ ProbabilityTheory.dobrushinCoeff (ex1Pomdp c ε hε₀ hε₁).obsKernel := by
    have h02 := ProbabilityTheory.tvDist_le_two_mul_dobrushinCoeff
      (ex1Pomdp c ε hε₀ hε₁).obsKernel ⟨0⟩ ⟨2⟩
    rw [tvDist_eq_sum_fintype, Fin.sum_univ_two] at h02
    change |((finiteStochasticKernel (ex1ObsProb ε)) ⟨0⟩).real {0} -
          ((finiteStochasticKernel (ex1ObsProb ε)) ⟨2⟩).real {0}| +
        |((finiteStochasticKernel (ex1ObsProb ε)) ⟨0⟩).real {1} -
          ((finiteStochasticKernel (ex1ObsProb ε)) ⟨2⟩).real {1}| ≤ _ at h02
    simp only [finiteStochasticKernel_real_singleton (ex1ObsProb_nonneg hε₀ hε₁)] at h02
    dsimp only [ex1ObsProb] at h02
    simp only [Fin.val_zero, Fin.val_one] at h02
    norm_num at h02
    simp only [abs_of_pos hpos, abs_of_neg hneg] at h02
    linarith
  have hcoeff : ProbabilityTheory.dobrushinCoeff (ex1Pomdp c ε hε₀ hε₁).obsKernel = 1 - 2 * ε :=
    le_antisymm hle hge
  rw [dobrushinErgodicCoeff_def, hcoeff]
  ring

/-- Verification of `MainAssumption` for `ex1Pomdp` with $\alpha = 1$, $K_1 = C$, and
$\|c\|_\infty = C$ (`L1194–1196`). -/
@[expose]
noncomputable def mainAssumption_ex1 (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {C : ℝ} (hc : ∀ x u, 0 ≤ c x u ∧ c x u ≤ C) :
    MainAssumption (ex1Pomdp c ε hε₀ hε₁) where
  alpha := 1
  trans_tv_lipschitz := by
    intro x x' u
    by_cases hxx' : x = x'
    · subst hxx'
      simp
    · rw [DiscreteState.dist_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxx'),
        NNReal.coe_one, mul_one, tvDist_eq_sum_fintype]
      rcases x with ⟨x, hx⟩
      rcases x' with ⟨x', hx'⟩
      rcases u with ⟨u, hu⟩
      let e : DiscreteState 4 ≃ Fin 4 :=
        ⟨fun s ↦ s.val, fun i ↦ ⟨i⟩, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv e
        (fun s : DiscreteState 4 ↦
          |(actionKernel (ex1Pomdp c ε hε₀ hε₁) ⟨u, hu⟩ ⟨⟨x, hx⟩⟩).real {s} -
            (actionKernel (ex1Pomdp c ε hε₀ hε₁) ⟨u, hu⟩ ⟨⟨x', hx'⟩⟩).real {s}|)
        (fun i : Fin 4 ↦
          |(actionKernel (ex1Pomdp c ε hε₀ hε₁) ⟨u, hu⟩ ⟨⟨x, hx⟩⟩).real {⟨i⟩} -
            (actionKernel (ex1Pomdp c ε hε₀ hε₁) ⟨u, hu⟩ ⟨⟨x', hx'⟩⟩).real {⟨i⟩}|)
        (fun ⟨_⟩ ↦ rfl)]
      rw [Fin.sum_univ_four]
      simp only [actionKernel_apply]
      change |(finiteStochasticKernel ex1TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩)).real {⟨0⟩} -
            (finiteStochasticKernel ex1TransProb (⟨⟨x', hx'⟩⟩, ⟨u, hu⟩)).real {⟨0⟩}| +
          |(finiteStochasticKernel ex1TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩)).real {⟨1⟩} -
            (finiteStochasticKernel ex1TransProb (⟨⟨x', hx'⟩⟩, ⟨u, hu⟩)).real {⟨1⟩}| +
          |(finiteStochasticKernel ex1TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩)).real {⟨2⟩} -
            (finiteStochasticKernel ex1TransProb (⟨⟨x', hx'⟩⟩, ⟨u, hu⟩)).real {⟨2⟩}| +
          |(finiteStochasticKernel ex1TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩)).real {⟨3⟩} -
            (finiteStochasticKernel ex1TransProb (⟨⟨x', hx'⟩⟩, ⟨u, hu⟩)).real {⟨3⟩}| ≤ 1
      simp only [finiteStochasticKernel_real_singleton ex1TransProb_nonneg]
      interval_cases u <;> interval_cases x <;> interval_cases x' <;>
        simp [ex1TransProb] <;> norm_num
  costLip := ⟨C, (hc ⟨0⟩ 0).1.trans (hc ⟨0⟩ 0).2⟩
  cost_lipschitz := by
    intro x x' u
    by_cases hxx' : x = x'
    · subst hxx'
      simp
    · rw [DiscreteState.dist_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hxx'),
        mul_one, ex1Pomdp_cost]
      change |c x u - c x' u| ≤ C
      rw [abs_le]
      exact ⟨by linarith [(hc x u).1, (hc x' u).2], by linarith [(hc x u).2, (hc x' u).1]⟩
  costBound := C
  costBound_nonneg := (hc ⟨0⟩ 0).1.trans (hc ⟨0⟩ 0).2
  cost_bounded := fun x u ↦ by
    rw [ex1Pomdp_cost, abs_of_nonneg (hc x u).1]
    exact (hc x u).2

@[simp]
lemma mainAssumption_ex1_alpha (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {C : ℝ} (hc : ∀ x u, 0 ≤ c x u ∧ c x u ≤ C) :
    (mainAssumption_ex1 c ε hε₀ hε₁ hc).alpha = 1 := rfl

@[simp]
lemma mainAssumption_ex1_costBound (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {C : ℝ} (hc : ∀ x u, 0 ≤ c x u ∧ c x u ≤ C) :
    (mainAssumption_ex1 c ε hε₀ hε₁ hc).costBound = C := rfl

/-- Repaired finite-window policy loss bound for `Example ex1` (`L1198–1202`):
$$E_{z_0^-}^{\gamma}\left[\left|J_\beta(\hat{z}_0, \tilde{\phi}^N) -
J_\beta^*(\hat{z}_0)\right|\right] \le \frac{2 C}{(1 - \beta)^2} (1 - \varepsilon)^N.$$ -/
theorem ex1_policy_loss_bound (c : DiscreteState 4 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {C : ℝ} (hc : ∀ x u, 0 ≤ c x u ∧ c x u ≤ C)
    (z₀ zStar : BeliefSpace (DiscreteState 4)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (N : ℕ) (γ : ∀ k : ℕ, InfoWindow (Fin 2) (Fin 2) k → Fin 2) :
    initWindowExpectation (ex1Pomdp c ε hε₀ hε₁) z₀ γ N (fun I₀ ↦
      |extWindowPolicyValue (ex1Pomdp c ε hε₀ hε₁) zStar β C (z₀, I₀) -
        extOptimalValue (ex1Pomdp c ε hε₀ hε₁) β C (z₀, I₀)|) ≤
      (2 * C / (1 - β) ^ 2) * (1 - ε) ^ N := by
  have h := policy_loss_le_wasserstein_geometric
    (mainAssumption_ex1 c ε hε₀ hε₁ hc) z₀ zStar hβ₀ hβ₁ N γ
  simp only [mainAssumption_ex1_alpha, mainAssumption_ex1_costBound, NNReal.coe_one,
    stateDiam_discreteState 4 (by norm_num), dobrushinErgodicCoeff_ex1] at h
  have hcostLip : ((mainAssumption_ex1 c ε hε₀ hε₁ hc).costLip : ℝ) = C := rfl
  rw [hcostLip] at h
  refine h.trans_eq ?_
  ring

end Example1

/-! ### Example `ContE`: Unit-Interval Truncated Gaussian POMDP (`L1208–1239`) -/

section ExampleContE

/-- Controlled transition kernel on $[0, 1]$ given by the Gaussian measure with mean $x + u$ and
variance $v$ truncated and restricted to $[0, 1]$. -/
@[expose]
noncomputable def contETransKernel (p : ℕ) (v : ℝ≥0) (_hv : 0 < (v : ℝ)) :
    Kernel (Set.Icc (0 : ℝ) 1 × Fin (p + 1)) (Set.Icc (0 : ℝ) 1) where
  toFun xu :=
    (TauCeti.Probability.truncatedNormalMeasure
      ((xu.1 : ℝ) + (xu.2 : ℝ)) v (Set.Icc (0 : ℝ) 1)).comap Subtype.val
  measurable' := by
    let emb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hmean : Measurable fun xu : Set.Icc (0 : ℝ) 1 × Fin (p + 1) ↦
        ((xu.1 : ℝ) + (xu.2 : ℝ), v) :=
      ((measurable_fst.subtype_val).add
        ((measurable_of_countable (fun u : Fin (p + 1) ↦ (u : ℝ))).comp
          measurable_snd)).prodMk measurable_const
    have hbase : Measurable fun xu : Set.Icc (0 : ℝ) 1 × Fin (p + 1) ↦
        TauCeti.Probability.truncatedNormalMeasure
          ((xu.1 : ℝ) + (xu.2 : ℝ)) v (Set.Icc (0 : ℝ) 1) :=
      (TauCeti.Probability.measurable_truncatedNormalMeasure measurableSet_Icc).comp hmean
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hcomap : (fun xu : Set.Icc (0 : ℝ) 1 × Fin (p + 1) ↦
        ((TauCeti.Probability.truncatedNormalMeasure
          ((xu.1 : ℝ) + (xu.2 : ℝ)) v (Set.Icc (0 : ℝ) 1)).comap Subtype.val) s) =
        fun xu ↦ TauCeti.Probability.truncatedNormalMeasure
          ((xu.1 : ℝ) + (xu.2 : ℝ)) v (Set.Icc (0 : ℝ) 1) (Subtype.val '' s) := by
      ext xu
      exact emb.comap_apply _ s
    rw [hcomap]
    exact (Measure.measurable_coe (emb.measurableSet_image.mpr hs)).comp hbase

lemma isMarkovKernel_contETransKernel (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ)) :
    IsMarkovKernel (contETransKernel p v hv) where
  isProbabilityMeasure xu := by
    let m : ℝ := (xu.1 : ℝ) + (xu.2 : ℝ)
    have hprob : IsProbabilityMeasure
        (TauCeti.Probability.truncatedNormalMeasure m v (Set.Icc (0 : ℝ) 1)) :=
      TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt
        (l := 0) (r := 1) (NNReal.coe_ne_zero.mp hv.ne') (EReal.coe_lt_coe_iff.mpr zero_lt_one)
        (fun x hx ↦ Set.Ioo_subset_Icc_self
          ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩)
    refine ⟨?_⟩
    change ((TauCeti.Probability.truncatedNormalMeasure m v (Set.Icc (0 : ℝ) 1)).comap
      Subtype.val) Set.univ = 1
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Set.image_univ, Subtype.range_coe,
      TauCeti.Probability.truncatedNormalMeasure_def,
      ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_self]
    have hne : gaussianReal m v (Set.Icc (0 : ℝ) 1) ≠ 0 :=
      TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_iff.mp hprob
    exact ENNReal.inv_mul_cancel hne (measure_ne_top _ _)

/-- Uncountable-state POMDP from `Example ContE` (`L1208–1219`), with state space
$\mathbb{X} = [0, 1]$, action space $\mathbb{U} = \{0, 1, \dots, p\}$, arbitrary finite
observation space $\mathbb{Y}$, truncated Gaussian transition kernel $\bar{N}(x + u, v)$
supported on $[0, 1]$, and stage cost $c(x, u) = x - u$. -/
@[expose]
noncomputable def contEPomdp {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs] :
    POMDPModel (Set.Icc (0 : ℝ) 1) Y (Fin (p + 1)) where
  transKernel := contETransKernel p v hv
  isMarkovKernel_trans := isMarkovKernel_contETransKernel p v hv
  obsKernel := obs
  isMarkovKernel_obs := inferInstance
  cost x u := (x : ℝ) - (u : ℝ)
  measurable_cost :=
    (measurable_fst.subtype_val).sub
      ((measurable_of_countable (fun u : Fin (p + 1) ↦ (u : ℝ))).comp measurable_snd)

/-- Definitional unfolding of `contEPomdp`. -/
lemma contEPomdp_def {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs] :
    contEPomdp p v hv obs =
      { transKernel := contETransKernel p v hv
        isMarkovKernel_trans := isMarkovKernel_contETransKernel p v hv
        obsKernel := obs
        isMarkovKernel_obs := inferInstance
        cost := fun x u ↦ (x : ℝ) - (u : ℝ)
        measurable_cost :=
          (measurable_fst.subtype_val).sub
            ((measurable_of_countable (fun u : Fin (p + 1) ↦ (u : ℝ))).comp measurable_snd) } :=
  rfl

@[simp]
lemma contEPomdp_obsKernel {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs] :
    (contEPomdp p v hv obs).obsKernel = obs := rfl

@[simp]
lemma contEPomdp_cost {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs]
    (x : Set.Icc (0 : ℝ) 1) (u : Fin (p + 1)) :
    (contEPomdp p v hv obs).cost x u = (x : ℝ) - (u : ℝ) := rfl

/-- Diameter of the unit-interval state space $\mathbb{X} = [0, 1]$ is $D = 1$ (`L1221`). -/
theorem stateDiam_unitIcc : stateDiam (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [stateDiam_def]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  · let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    have hdist : dist x₀ x₁ = 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      norm_num [x₀, x₁]
    calc
      (1 : ℝ) = dist x₀ x₁ := hdist.symm
      _ ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
            Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
              (Set.mem_univ x₀) (Set.mem_univ x₁)

/-- Verification of `MainAssumption` for `contEPomdp` with
$\alpha = \frac{\sqrt{2}}{\sqrt{v}\sqrt{\pi}}$, $K_1 = 1$, and $\|c\|_\infty = \max(1, p)$
(`L1220–1228`). -/
@[expose]
noncomputable def mainAssumption_contE {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs] :
    MainAssumption (contEPomdp p v hv obs) where
  alpha := ⟨Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi), by positivity⟩
  trans_tv_lipschitz := by
    intro x x' u
    have hprob₁ : IsProbabilityMeasure
        (TauCeti.Probability.truncatedNormalMeasure
          ((x : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1)) :=
      TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt
        (l := 0) (r := 1) (NNReal.coe_ne_zero.mp hv.ne') (EReal.coe_lt_coe_iff.mpr zero_lt_one)
        (fun z hz ↦ Set.Ioo_subset_Icc_self
          ⟨EReal.coe_lt_coe_iff.mp hz.1, EReal.coe_lt_coe_iff.mp hz.2⟩)
    have hprob₂ : IsProbabilityMeasure
        (TauCeti.Probability.truncatedNormalMeasure
          ((x' : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1)) :=
      TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt
        (l := 0) (r := 1) (NNReal.coe_ne_zero.mp hv.ne') (EReal.coe_lt_coe_iff.mpr zero_lt_one)
        (fun z hz ↦ Set.Ioo_subset_Icc_self
          ⟨EReal.coe_lt_coe_iff.mp hz.1, EReal.coe_lt_coe_iff.mp hz.2⟩)
    have hcomap :
        tvDist (actionKernel (contEPomdp p v hv obs) u x)
          (actionKernel (contEPomdp p v hv obs) u x') ≤
          tvDist
            (TauCeti.Probability.truncatedNormalMeasure
              ((x : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1))
            (TauCeti.Probability.truncatedNormalMeasure
              ((x' : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1)) :=
      tvDist_comap_subtype_Icc_le
        (TauCeti.Probability.truncatedNormalMeasure ((x : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1))
        (TauCeti.Probability.truncatedNormalMeasure ((x' : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1))
    calc
      tvDist (actionKernel (contEPomdp p v hv obs) u x)
          (actionKernel (contEPomdp p v hv obs) u x')
          ≤ tvDist
              (TauCeti.Probability.truncatedNormalMeasure
                ((x : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1))
              (TauCeti.Probability.truncatedNormalMeasure
                ((x' : ℝ) + (u : ℝ)) v (Set.Icc (0 : ℝ) 1)) := hcomap
      _ ≤ (Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi)) *
            |((x : ℝ) + (u : ℝ)) - ((x' : ℝ) + (u : ℝ))| :=
            ProbabilityTheory.tvDist_truncatedNormalMeasure_unitIcc_le hv _ _
      _ = (Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi)) * dist x x' := by
            rw [Subtype.dist_eq, Real.dist_eq]
            ring_nf
  costLip := 1
  cost_lipschitz := by
    intro x x' u
    simp only [contEPomdp_cost, NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
    ring_nf
    exact le_rfl
  costBound := max 1 (p : ℝ)
  costBound_nonneg := le_max_of_le_left zero_le_one
  cost_bounded := fun x u ↦ by
    have hu_le : (u : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp u.isLt
    rw [contEPomdp_cost, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -(p : ℝ) ≤ (x : ℝ) - (u : ℝ) := by linarith [x.2.1]
      linarith [le_max_right (1 : ℝ) (p : ℝ)]
    · have h2 : (x : ℝ) - (u : ℝ) ≤ 1 := by
        have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u.val
        linarith [x.2.2]
      exact h2.trans (le_max_left (1 : ℝ) (p : ℝ))

@[simp]
lemma mainAssumption_contE_alpha {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs] :
    ((mainAssumption_contE p v hv obs).alpha : ℝ) =
      Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi) := rfl

@[simp]
lemma mainAssumption_contE_costLip {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs] :
    (mainAssumption_contE p v hv obs).costLip = 1 := rfl

@[simp]
lemma mainAssumption_contE_costBound {Y : Type*} [MeasurableSpace Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs] :
    (mainAssumption_contE p v hv obs).costBound = max 1 (p : ℝ) := rfl

/-- Repaired finite-window policy loss bound for `Example ContE` (`L1231–1235`) when $p \ge 1$
(so $\|c\|_\infty = \max(1, p) = p$) for any finite observation channel `obs`:
$$E_{z_0^-}^{\gamma}\left[\left|J_\beta(\hat{z}_0, \tilde{\phi}^N) -
J_\beta^*(\hat{z}_0)\right|\right] \le
\frac{2((1 - \beta) + \alpha \beta p)}{(1 - \beta)^2}
\left(\frac{\alpha (2 - \delta(Q))}{2}\right)^N,$$
where $\alpha = \frac{\sqrt{2}}{\sqrt{v}\sqrt{\pi}}$. -/
theorem contE_policy_loss_bound {Y : Type*} [MeasurableSpace Y] [Fintype Y]
    [MeasurableSingletonClass Y] (p : ℕ) (hp : 1 ≤ p) (v : ℝ≥0) (hv : 0 < (v : ℝ))
    (obs : Kernel (Set.Icc (0 : ℝ) 1) Y) [IsMarkovKernel obs]
    (z₀ zStar : BeliefSpace (Set.Icc (0 : ℝ) 1)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (N : ℕ) (γ : ∀ k : ℕ, InfoWindow Y (Fin (p + 1)) k → Fin (p + 1)) :
    initWindowExpectation (contEPomdp p v hv obs) z₀ γ N (fun I₀ ↦
      |extWindowPolicyValue (contEPomdp p v hv obs) zStar β (p : ℝ) (z₀, I₀) -
        extOptimalValue (contEPomdp p v hv obs) β (p : ℝ) (z₀, I₀)|) ≤
      (2 * ((1 - β) + (Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi)) * β * (p : ℝ)) /
        (1 - β) ^ 2) *
        ((Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi)) *
          (2 - dobrushinErgodicCoeff obs) / 2) ^ N := by
  have hmax : max (1 : ℝ) (p : ℝ) = (p : ℝ) := max_eq_right (Nat.one_le_cast.mpr hp)
  have h := policy_loss_le_wasserstein_geometric
    (mainAssumption_contE p v hv obs) z₀ zStar hβ₀ hβ₁ N γ
  simp only [mainAssumption_contE_alpha, mainAssumption_contE_costLip,
    mainAssumption_contE_costBound, hmax, NNReal.coe_one, stateDiam_unitIcc,
    contEPomdp_obsKernel] at h
  refine h.trans_eq ?_
  ring

/-- Uniform observation channel on `[0, 1]` into a nonempty finite observation space `Y`,
used to verify `MixingKernelAssumption` for `Example ContE` (`L1238–1239`). -/
noncomputable def contEUniformObsKernel {Y : Type*} [MeasurableSpace Y] [Fintype Y] :
    Kernel (Set.Icc (0 : ℝ) 1) Y :=
  Kernel.const (Set.Icc (0 : ℝ) 1)
    (finiteStochasticMeasure (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹))

instance instIsMarkovKernel_contEUniformObsKernel {Y : Type*} [MeasurableSpace Y] [Fintype Y]
    [Nonempty Y] : IsMarkovKernel (contEUniformObsKernel (Y := Y)) := by
  unfold contEUniformObsKernel
  have hprob : IsProbabilityMeasure
      (finiteStochasticMeasure (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹)) :=
    isProbabilityMeasure_finiteStochasticMeasure (fun _ ↦ by positivity) (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  infer_instance

/-- Verification of `MixingKernelAssumption` for `contEPomdp` under `contEUniformObsKernel`
(`L1238–1239`): the truncated Gaussian density on `[0, 1]` is bounded above and below away
from `0`, so `actionKernel` is projective-mixing wrt Lebesgue measure on `[0, 1]`. -/
noncomputable def mixingKernelAssumption_contE_uniform {Y : Type*} [MeasurableSpace Y]
    [Fintype Y] [MeasurableSingletonClass Y] [Nonempty Y]
    (p : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ)) :
    MixingKernelAssumption (contEPomdp p v hv (contEUniformObsKernel (Y := Y))) where
  obsEps := (Fintype.card Y : ℝ)⁻¹
  obsEps_pos := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obsEps_le_one := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  obs_lower := fun _ y ↦ by
    change (Fintype.card Y : ℝ)⁻¹ ≤ (finiteStochasticMeasure
      (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹)).real {y}
    rw [finiteStochasticMeasure_real_singleton (fun _ ↦ by positivity)]
  transMixingEps _ := Real.exp (-((p : ℝ) + 1) ^ 2 / (2 * (v : ℝ)))
  transMixingMeas _ :=
    (volume.restrict (Set.Icc (0 : ℝ) 1)).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)
  trans_mixing u := by
    let emb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    let lam : Measure (Set.Icc (0 : ℝ) 1) :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val
    let e : ℝ := Real.exp (-((p : ℝ) + 1) ^ 2 / (2 * (v : ℝ)))
    have he_pos : 0 < e := Real.exp_pos _
    have he_le : e ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hlam_fin : IsFiniteMeasure lam := by
      refine ⟨?_⟩
      change ((volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val) Set.univ < ⊤
      rw [emb.comap_apply, Set.image_univ, Subtype.range_coe,
        Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have h1 : lam Set.univ = 0 := by simp [h0]
      change ((volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val) Set.univ = 0 at h1
      rw [emb.comap_apply, Set.image_univ, Subtype.range_coe,
        Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one] at h1
      exact one_ne_zero h1
    rw [isProjectiveMixingKernel_iff]
    refine ⟨he_pos, he_le, hlam_fin, hlam_ne, fun x A hA ↦ ?_⟩
    have hv0 : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
    let m : ℝ := (x : ℝ) + (u : ℝ)
    let c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
    have hc_pos : 0 < c := by positivity
    have hgauss_bounds : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        c * e ≤ gaussianPDFReal m v z ∧ gaussianPDFReal m v z ≤ c := fun z hz ↦ by
      rw [gaussianPDFReal_def]
      have hu_le : (u : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp u.isLt
      have hdiff_abs : |z - m| ≤ (p : ℝ) + 1 := by
        rw [abs_le]
        exact ⟨by linarith [hz.1, x.2.2], by linarith [hz.2, x.2.1, Nat.cast_nonneg (α := ℝ) u.val]⟩
      have hsq_le : (z - m) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 := by
        nlinarith [abs_le.mp hdiff_abs]
      have hexp_lo : e ≤ Real.exp (-(z - m) ^ 2 / (2 * (v : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        exact div_le_div_of_nonneg_right (neg_le_neg hsq_le) (by positivity)
      have hexp_hi : Real.exp (-(z - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact ⟨mul_le_mul_of_nonneg_left hexp_lo hc_pos.le,
        (mul_le_mul_of_nonneg_left hexp_hi hc_pos.le).trans_eq (mul_one c)⟩
    have hmass_eq : (gaussianReal m v).real (Set.Icc (0 : ℝ) 1) =
        ∫ z in Set.Icc (0 : ℝ) 1, gaussianPDFReal m v z := by
      rw [Measure.real, gaussianReal_apply_eq_integral m hv0 (Set.Icc 0 1),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
          fun _ _ ↦ gaussianPDFReal_nonneg m v _)]
    have hmass_lo : c * e ≤ (gaussianReal m v).real (Set.Icc (0 : ℝ) 1) := by
      rw [hmass_eq]
      have h1 : ∫ _ in Set.Icc (0 : ℝ) 1, c * e = c * e := by simp
      rw [← h1]
      exact setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_gaussianPDFReal m v).integrableOn measurableSet_Icc
        fun z hz ↦ (hgauss_bounds z hz).1
    have hmass_hi : (gaussianReal m v).real (Set.Icc (0 : ℝ) 1) ≤ c := by
      rw [hmass_eq]
      have h1 : ∫ _ in Set.Icc (0 : ℝ) 1, c = c := by simp
      rw [← h1]
      exact setIntegral_mono_on (integrable_gaussianPDFReal m v).integrableOn
        (integrableOn_const (by simp)) measurableSet_Icc
        fun z hz ↦ (hgauss_bounds z hz).2
    have hmass_pos : 0 < (gaussianReal m v).real (Set.Icc (0 : ℝ) 1) :=
      (mul_pos hc_pos he_pos).trans_le hmass_lo
    have hpdf_bounds : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal e ≤ TauCeti.Probability.truncatedNormalPDF m v (Set.Icc (0 : ℝ) 1) z ∧
          TauCeti.Probability.truncatedNormalPDF m v (Set.Icc (0 : ℝ) 1) z ≤
            ENNReal.ofReal e⁻¹ := fun z hz ↦ by
      rw [TauCeti.Probability.truncatedNormalPDF_eq_ofReal,
        TauCeti.Probability.truncatedNormalPDFReal_of_mem hz]
      refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
      · rw [le_div_iff₀ hmass_pos]
        exact (mul_le_mul_of_nonneg_left hmass_hi he_pos.le).trans
          ((mul_comm e c).le.trans (hgauss_bounds z hz).1)
      · rw [div_le_iff₀ hmass_pos]
        calc
          gaussianPDFReal m v z ≤ c := (hgauss_bounds z hz).2
          _ = e⁻¹ * (c * e) := by field_simp [he_pos.ne']
          _ ≤ e⁻¹ * (gaussianReal m v).real (Set.Icc (0 : ℝ) 1) :=
              mul_le_mul_of_nonneg_left hmass_lo (inv_nonneg.mpr he_pos.le)
    let S : Set ℝ := Subtype.val '' A
    have hS_meas : MeasurableSet S := emb.measurableSet_image.mpr hA
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦ by
      rcases hz with ⟨z', _, rfl⟩
      exact z'.2
    have hker : actionKernel (contEPomdp p v hv (contEUniformObsKernel (Y := Y))) u x A =
        ∫⁻ z in S, TauCeti.Probability.truncatedNormalPDF m v (Set.Icc (0 : ℝ) 1) z := by
      rw [actionKernel_apply]
      change ((TauCeti.Probability.truncatedNormalMeasure m v (Set.Icc (0 : ℝ) 1)).comap
        Subtype.val) A = _
      rw [emb.comap_apply, TauCeti.Probability.truncatedNormalMeasure_eq_withDensity m hv0
        measurableSet_Icc, withDensity_apply _ hS_meas]
    have hlamS : lam A = volume S := by
      change ((volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val) A = volume S
      rw [emb.comap_apply, Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub]
    rw [hker, hlamS]
    refine ⟨?_, ?_⟩
    · calc
        ENNReal.ofReal e * volume S
            = ∫⁻ _ in S, ENNReal.ofReal e := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in S, TauCeti.Probability.truncatedNormalPDF m v (Set.Icc (0 : ℝ) 1) z :=
            setLIntegral_mono' hS_meas fun z hz ↦ (hpdf_bounds z (hS_sub hz)).1
    · calc
        ∫⁻ z in S, TauCeti.Probability.truncatedNormalPDF m v (Set.Icc (0 : ℝ) 1) z
            ≤ ∫⁻ _ in S, ENNReal.ofReal e⁻¹ :=
            setLIntegral_mono' hS_meas fun z hz ↦ (hpdf_bounds z (hS_sub hz)).2
        _ = ENNReal.ofReal e⁻¹ * volume S := by rw [setLIntegral_const]

end ExampleContE

/-! ### Example `ex3`: 3-State Projective Mixing POMDP (`L1244–1275`) -/

section Example3

/-- Controlled state transition probabilities $\mathcal{T}_0, \mathcal{T}_1$ for the
three-state POMDP example. -/
@[expose]
noncomputable def ex3TransProb (xu : DiscreteState 3 × Fin 2) (x' : DiscreteState 3) : ℝ :=
  match xu.2.val, xu.1.val.val, x'.val.val with
  | 0, 0, 0 => 1 / 2
  | 0, 0, 1 => 1 / 3
  | 0, 0, _ => 1 / 6
  | 0, 1, 0 => 1 / 3
  | 0, 1, 1 => 1 / 2
  | 0, 1, _ => 1 / 6
  | 0, _, 0 => 1 / 2
  | 0, _, 1 => 1 / 6
  | 0, _, _ => 1 / 3
  | _, 0, 0 => 1 / 3
  | _, 0, 1 => 1 / 2
  | _, 0, _ => 1 / 6
  | _, 1, 0 => 1 / 6
  | _, 1, 1 => 1 / 3
  | _, 1, _ => 1 / 2
  | _, _, 0 => 2 / 3
  | _, _, 1 => 1 / 6
  | _, _, _ => 1 / 6

lemma ex3TransProb_nonneg (xu : DiscreteState 3 × Fin 2) (x' : DiscreteState 3) :
    0 ≤ ex3TransProb xu x' := by
  rcases xu with ⟨⟨x, hx⟩, ⟨u, hu⟩⟩
  rcases x' with ⟨x', hx'⟩
  interval_cases x <;> interval_cases u <;> interval_cases x' <;>
    simp [ex3TransProb]
  norm_num

lemma ex3TransProb_sum (xu : DiscreteState 3 × Fin 2) :
    ∑ x' : DiscreteState 3, ex3TransProb xu x' = 1 := by
  rcases xu with ⟨⟨x, hx⟩, ⟨u, hu⟩⟩
  let e : DiscreteState 3 ≃ Fin 3 :=
    ⟨fun s ↦ s.val, fun i ↦ ⟨i⟩, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e
    (fun s : DiscreteState 3 ↦ ex3TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩) s)
    (fun i : Fin 3 ↦ ex3TransProb (⟨⟨x, hx⟩⟩, ⟨u, hu⟩) ⟨i⟩)
    (fun ⟨_⟩ ↦ rfl)]
  rw [Fin.sum_univ_three]
  interval_cases x <;> interval_cases u <;> simp [ex3TransProb] <;> norm_num

/-- Observation channel probabilities $Q$ for the three-state POMDP example. -/
@[expose]
def ex3ObsProb (ε : ℝ) (x : DiscreteState 3) (y : Fin 2) : ℝ :=
  if x.val.val ≤ 1 then
    if y.val = 0 then 1 - ε else ε
  else
    if y.val = 0 then ε else 1 - ε

lemma ex3ObsProb_nonneg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (x : DiscreteState 3) (y : Fin 2) :
    0 ≤ ex3ObsProb ε x y := by
  dsimp only [ex3ObsProb]
  split_ifs <;> linarith

lemma ex3ObsProb_sum (ε : ℝ) (x : DiscreteState 3) :
    ∑ y : Fin 2, ex3ObsProb ε x y = 1 := by
  rw [Fin.sum_univ_two]
  dsimp only [ex3ObsProb]
  simp only [Fin.val_zero, Fin.val_one]
  split_ifs <;> first | contradiction | ring

/-- 3-state finite POMDP from `Example ex3` (`L1244–1268`), with state space
$\mathbb{X} = \{0, 1, 2\}$, observation space $\mathbb{Y} = \{0, 1\}$, action space
$\mathbb{U} = \{0, 1\}$, transition matrices $\mathcal{T}_0, \mathcal{T}_1$, and observation
matrix $Q$. -/
@[expose]
noncomputable def ex3Pomdp (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    POMDPModel (DiscreteState 3) (Fin 2) (Fin 2) where
  transKernel := finiteStochasticKernel ex3TransProb
  isMarkovKernel_trans :=
    isMarkovKernel_finiteStochasticKernel ex3TransProb_nonneg ex3TransProb_sum
  obsKernel := finiteStochasticKernel (ex3ObsProb ε)
  isMarkovKernel_obs :=
    isMarkovKernel_finiteStochasticKernel (ex3ObsProb_nonneg hε₀ hε₁) (ex3ObsProb_sum ε)
  cost := c
  measurable_cost := fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Definitional unfolding of `ex3Pomdp`. -/
lemma ex3Pomdp_def (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ex3Pomdp c ε hε₀ hε₁ =
      { transKernel := finiteStochasticKernel ex3TransProb
        isMarkovKernel_trans :=
          isMarkovKernel_finiteStochasticKernel ex3TransProb_nonneg ex3TransProb_sum
        obsKernel := finiteStochasticKernel (ex3ObsProb ε)
        isMarkovKernel_obs :=
          isMarkovKernel_finiteStochasticKernel (ex3ObsProb_nonneg hε₀ hε₁) (ex3ObsProb_sum ε)
        cost := c
        measurable_cost := fun _ _ ↦ (Set.toFinite _).measurableSet } := rfl

@[simp]
lemma ex3Pomdp_cost (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (ex3Pomdp c ε hε₀ hε₁).cost = c := rfl

private lemma isProjectiveMixingKernel_of_fintype_bounds {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (K : Kernel α α) [IsMarkovKernel K] (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : α → ℝ) (hw_pos : ∀ y, 0 < w y)
    (h_lo : ∀ x y, ε * w y ≤ (K x).real {y})
    (h_hi : ∀ x y, (K x).real {y} ≤ ε⁻¹ * w y) :
    IsProjectiveMixingKernel K ε (finiteStochasticMeasure w) := by
  classical
  have := Fintype.ofFinite α
  let lam : Measure α := finiteStochasticMeasure w
  have hlam_fin : IsFiniteMeasure lam := by
    refine ⟨?_⟩
    rw [show lam = finiteStochasticMeasure w from rfl, finiteStochasticMeasure,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hlam_ne : lam ≠ 0 := by
    obtain ⟨y₀⟩ := ‹Nonempty α›
    intro hzero
    have hy₀ : lam {y₀} = 0 := by simp [hzero]
    rw [show lam = finiteStochasticMeasure w from rfl,
      finiteStochasticMeasure_apply_singleton, ENNReal.ofReal_eq_zero] at hy₀
    linarith [hw_pos y₀]
  rw [isProjectiveMixingKernel_iff]
  refine ⟨hε0, hε1, hlam_fin, hlam_ne, fun x A _ ↦ ?_⟩
  have hK_eq : K x A = ∑ y ∈ Finset.univ.filter (fun y ↦ y ∈ A), K x {y} := by
    have hu : (⋃ y ∈ Finset.univ.filter (fun y ↦ y ∈ A), ({y} : Set α)) = A := by ext y; simp
    conv_lhs => rw [← hu]
    exact measure_biUnion_finset (fun y _ z _ hyz ↦ disjoint_singleton.mpr hyz)
      (fun y _ ↦ measurableSet_singleton y)
  have hlam_eq :
      lam A = ∑ y ∈ Finset.univ.filter (fun y ↦ y ∈ A), ENNReal.ofReal (w y) := by
    have hu : (⋃ y ∈ Finset.univ.filter (fun y ↦ y ∈ A), ({y} : Set α)) = A := by ext y; simp
    conv_lhs => rw [← hu]
    rw [measure_biUnion_finset (fun y _ z _ hyz ↦ disjoint_singleton.mpr hyz)
      (fun y _ ↦ measurableSet_singleton y)]
    exact Finset.sum_congr rfl fun y _ ↦ finiteStochasticMeasure_apply_singleton w y
  rw [hK_eq, hlam_eq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun y _ ↦ ?_, Finset.sum_le_sum fun y _ ↦ ?_⟩
  · have h1 : ENNReal.ofReal (ε * w y) ≤ ENNReal.ofReal ((K x).real {y}) :=
      ENNReal.ofReal_le_ofReal (h_lo x y)
    rwa [ENNReal.ofReal_mul hε0.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (K x) {y})] at h1
  · have h2 : ENNReal.ofReal ((K x).real {y}) ≤ ENNReal.ofReal (ε⁻¹ * w y) :=
      ENNReal.ofReal_le_ofReal (h_hi x y)
    rwa [ENNReal.ofReal_mul (inv_nonneg.mpr hε0.le), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (K x) {y})] at h2

/-- Verification of `MixingKernelAssumption` for `ex3Pomdp` with `obsEps = ε`,
$\varepsilon_0 = \sqrt{1/3}$, and $\varepsilon_1 = 1/2$ (`L1269`). -/
@[expose]
noncomputable def mixingKernelAssumption_ex3 (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    MixingKernelAssumption (ex3Pomdp c ε hε₀ hε₁) where
  obsEps := ε
  obsEps_pos := hε₀
  obsEps_le_one := by linarith
  obs_lower := by
    intro x y
    change ε ≤ (finiteStochasticKernel (ex3ObsProb ε) x).real {y}
    rw [finiteStochasticKernel_real_singleton (ex3ObsProb_nonneg hε₀ hε₁)]
    dsimp only [ex3ObsProb]
    split_ifs <;> linarith
  transMixingEps u := if u = 0 then Real.sqrt (1 / 3) else 1 / 2
  transMixingMeas u :=
    if u = 0 then finiteStochasticMeasure (fun _ : DiscreteState 3 ↦ 1 / (2 * Real.sqrt 3))
    else finiteStochasticMeasure (fun _ : DiscreteState 3 ↦ (1 : ℝ) / 3)
  trans_mixing := by
    intro ⟨u, hu⟩
    interval_cases u
    · have hε0 : 0 < Real.sqrt (1 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      have hε1 : Real.sqrt (1 / 3 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      have hw_pos : 0 < (1 : ℝ) / (2 * Real.sqrt 3) := by positivity
      have hlo_eq : Real.sqrt (1 / 3 : ℝ) * (1 / (2 * Real.sqrt 3)) = 1 / 6 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs3]
        norm_num
      have hhi_eq : (Real.sqrt (1 / 3 : ℝ))⁻¹ * (1 / (2 * Real.sqrt 3)) = 1 / 2 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs3]
      refine isProjectiveMixingKernel_of_fintype_bounds _ _ hε0 hε1 _ (fun _ ↦ hw_pos)
        (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_)
      · rw [hlo_eq, actionKernel_apply]
        change 1 / 6 ≤ (finiteStochasticKernel ex3TransProb (⟨⟨x, hx⟩⟩, 0)).real {⟨y, hy⟩}
        rw [finiteStochasticKernel_real_singleton ex3TransProb_nonneg]
        interval_cases x <;> interval_cases y <;> simp [ex3TransProb] <;> norm_num
      · rw [hhi_eq, actionKernel_apply]
        change (finiteStochasticKernel ex3TransProb (⟨⟨x, hx⟩⟩, 0)).real {⟨y, hy⟩} ≤ 1 / 2
        rw [finiteStochasticKernel_real_singleton ex3TransProb_nonneg]
        interval_cases x <;> interval_cases y <;> simp [ex3TransProb] <;> norm_num
    · have hne : (⟨1, hu⟩ : Fin 2) ≠ 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      simp only [hne, ↓reduceIte]
      refine isProjectiveMixingKernel_of_fintype_bounds _ (1 / 2) (by norm_num) (by norm_num)
        (fun _ : DiscreteState 3 ↦ (1 : ℝ) / 3) (fun _ ↦ by norm_num)
        (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_)
      · rw [actionKernel_apply]
        change (1 / 2 : ℝ) * (1 / 3) ≤
          (finiteStochasticKernel ex3TransProb (⟨⟨x, hx⟩⟩, ⟨1, hu⟩)).real {⟨y, hy⟩}
        rw [finiteStochasticKernel_real_singleton ex3TransProb_nonneg]
        interval_cases x <;> interval_cases y <;> simp [ex3TransProb] <;> norm_num
      · rw [actionKernel_apply]
        change (finiteStochasticKernel ex3TransProb (⟨⟨x, hx⟩⟩, ⟨1, hu⟩)).real {⟨y, hy⟩} ≤
          (1 / 2 : ℝ)⁻¹ * (1 / 3)
        rw [finiteStochasticKernel_real_singleton ex3TransProb_nonneg]
        interval_cases x <;> interval_cases y <;> simp [ex3TransProb] <;> norm_num

@[simp]
lemma mixingKernelAssumption_ex3_obsEps (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps = ε := rfl

@[simp]
lemma mixingKernelAssumption_ex3_transMixingEps_zero (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps 0 = Real.sqrt (1 / 3) := rfl

@[simp]
lemma mixingKernelAssumption_ex3_transMixingEps_one (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps 1 = 1 / 2 := rfl

/-- Evaluation of the supremum Hilbert contraction formula
$\sup_{u \in \{0, 1\}} \frac{1 - \varepsilon_u^2 \varepsilon}{1 + \varepsilon_u^2 \varepsilon} =
\frac{4 - \varepsilon}{4 + \varepsilon}$ in `Example ex3` (`L1273`, repaired). -/
theorem ex3_action_contraction_rate_sup (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun u : Fin 2 ↦
        (1 - ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps u) ^ 2 *
          (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps) /
        (1 + ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps u) ^ 2 *
          (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps)) =
      (4 - ε) / (4 + ε) := by
  have hr0 :
      (1 - ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps 0) ^ 2 *
          (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps) /
        (1 + ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps 0) ^ 2 *
          (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps) =
      (3 - ε) / (3 + ε) := by
    rw [mixingKernelAssumption_ex3_transMixingEps_zero,
      mixingKernelAssumption_ex3_obsEps, Real.sq_sqrt (by norm_num)]
    have hd1 : 1 + (1 / 3 : ℝ) * ε ≠ 0 := by linarith
    have hd2 : 3 + ε ≠ 0 := by linarith
    field_simp [hd1, hd2]
  have hr1 :
      (1 - ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps 1) ^ 2 *
          (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps) /
        (1 + ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps 1) ^ 2 *
          (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps) =
      (4 - ε) / (4 + ε) := by
    rw [mixingKernelAssumption_ex3_transMixingEps_one,
      mixingKernelAssumption_ex3_obsEps]
    have hd1 : 1 + (1 / 2 : ℝ) ^ 2 * ε ≠ 0 := by nlinarith
    have hd2 : 4 + ε ≠ 0 := by linarith
    field_simp [hd1, hd2]
    ring
  have hr0_le_hr1 : (3 - ε) / (3 + ε) ≤ (4 - ε) / (4 + ε) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
    fin_cases u
    · exact hr0.le.trans hr0_le_hr1
    · exact hr1.le
  · exact hr1.symm.le.trans
      (Finset.le_sup'
        (fun u : Fin 2 ↦
          (1 - ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps u) ^ 2 *
            (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps) /
          (1 + ((mixingKernelAssumption_ex3 c ε hε₀ hε₁).transMixingEps u) ^ 2 *
            (mixingKernelAssumption_ex3 c ε hε₀ hε₁).obsEps))
        (Finset.mem_univ (1 : Fin 2)))

/-- Uniform sample-path total variation stability bound for `Example ex3` (`L1270–1273`):
$$\bar{L}_{TV}^{N+1} \le \frac{2}{\log 3} H_0 \, r^N.$$ -/
theorem ex3_uniform_tv_bound (c : DiscreteState 3 → Fin 2 → ℝ) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (zStar : BeliefSpace (DiscreteState 3)) (N : ℕ) :
    uniformTvStability (ex3Pomdp c ε hε₀ hε₁) zStar (N + 1) ≤
      (2 / Real.log 3) * hilbertInitDiameter (mixingKernelAssumption_ex3 c ε hε₀ hε₁) *
        (supHilbertContractionRate (mixingKernelAssumption_ex3 c ε hε₀ hε₁)) ^ N := by
  have h := uniformTvStability_succ_le
    (ex3Pomdp c ε hε₀ hε₁) (mixingKernelAssumption_ex3 c ε hε₀ hε₁) zStar N
  refine h.trans_eq ?_
  ring

end Example3

end Papers.arxiv_2409_04351
