module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Bell, Avinash Mudireddy, Ivan
   Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, "Slaves to the Law of Large Numbers: An
   Asymptotic Equipartition Property for Perplexity in Generative Language Models",
   arXiv:2405.13798 (v1), https://arxiv.org/abs/2405.13798. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.CondVar
public import Papers.arxiv_2405_13798.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Generalized Weak Law of Large Numbers for Arbitrarily Dependent Sequences (`arXiv:2405.13798v1`)

Complete formalization of Appendix A (*A Generalized Law of Large Numbers for Random Variables
with Arbitrary Dependence*, `gen_wlln.tex`) for
*Slaves to the Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in
Generative Language Models* (`arXiv:2405.13798v1`), verified under standard Lean axioms.

## Main declarations

- `tokenFiltration`, `seqProcess`, `partialSum`: canonical prefix $\sigma$-algebra filtration
  $\mathcal{F}_n = \sigma(Y_1, \dots, Y_n)$ on `ℕ → 𝒴`, adapted prefix processes
  $Z_{n+1} = g_n(\mathbf{Y}_{n+1})$, and partial sums $S_N$.
- `condMean`, `condVarSeq`, `condMeanSum`, `condVarSeq_eq_sub_sq`: conditional mean
  $\mu_{n+1}^{(\mathbf{Y})}$, conditional variance $V_{n+1}^{(\mathbf{Y})}$, cumulative
  conditional mean $\mu_{S_N}^{(\mathbf{Y})}$, and conditional second-moment identity.
- `condExp_seqProcess_ae_eq`, `condVar_seqProcess_ae_eq`: canonical bridges identifying
  `condMean` and `condVarSeq` with `MeasureTheory.condExp` and `ProbabilityTheory.condVar`.
- `isMartingaleDifference_seqProcess_sub_condMean`, `martingale_partialSum_sub_condMeanSum`,
  `integral_partialSum_sub_mul_seqProcess_sub_eq_zero`, `variance_partialSum_sub_condMeanSum`:
  martingale-difference structure, iterated-expectation orthogonality, and exact variance sum.
- `meas_gt_partialSum_sub_condMeanSum_le`, `tendsto_prob_partialSum_sub_condMeanSum_of_bdd`,
  `tendsto_prob_partialSum_sub_condMeanSum_of_condVar_bdd`: Chebyshev bound and convergence in
  probability of $\frac{1}{N}(S_N - \mu_{S_N}^{(\mathbf{Y})})$ to $0$.
- `tendstoInMeasure_partialSum_of_bdd`, `tendsto_prob_partialSum_of_bdd`,
  `tendstoInMeasure_partialSum_of_condVar_bdd`, `tendsto_prob_partialSum_of_condVar_bdd`:
  generalized weak law of large numbers under convergence in measure or almost everywhere of
  $\frac{1}{N}\mu_{S_N}^{(\mathbf{Y})}$.

## Source correspondence

- `gen_wlln.tex`:
  - Prefix $\sigma$-algebras and sequence variables (`gen_wlln.tex:9,41`): `tokenFiltration`,
    `seqProcess`, `stronglyMeasurable_seqProcess`.
  - Conditional mean, conditional variance, and bounds: `condMean`, `condVarSeq`,
    `condVarSeq_eq_sub_sq`,
    `condExp_seqProcess_ae_eq`, `condVar_seqProcess_ae_eq`, `abs_condMean_le_of_bdd`,
    `condVarSeq_le_sq_of_bdd`.
  - Partial sums and martingale structure (`\label{eq:meansum}`, `gen_wlln.tex:47`):
    `partialSum`, `condMeanSum`, `integral_seqProcess_eq_integral_condMean`,
    `integral_partialSum_eq_integral_condMeanSum`,
    `isMartingaleDifference_seqProcess_sub_condMean`, `martingale_partialSum_sub_condMeanSum`.
  - Lemma A.1:
    `condExp_partialSum_mul_seqProcess_sub_ae_eq_zero`,
    `integral_partialSum_sub_mul_seqProcess_sub_eq_zero`,
    `variance_partialSum_sub_condMeanSum`, `probVariance_partialSum_sub_condMeanSum`.
  - Lemma A.2:
    `meas_ge_partialSum_sub_condMeanSum_le`, `meas_gt_partialSum_sub_condMeanSum_le`,
    `tendsto_prob_partialSum_sub_condMeanSum_of_bdd`,
    `tendstoInMeasure_partialSum_sub_condMeanSum_of_bdd`,
    `tendsto_prob_partialSum_sub_condMeanSum_of_condVar_bdd`,
    `tendstoInMeasure_partialSum_sub_condMeanSum_of_condVar_bdd`.
  - Proposition A.3:
    `tendstoInMeasure_partialSum_of_bdd`, `tendsto_prob_partialSum_of_bdd`,
    `tendstoInMeasure_partialSum_of_ae_bdd`, `tendsto_prob_partialSum_of_ae_bdd`,
    `tendstoInMeasure_partialSum_of_condVar_bdd`, `tendsto_prob_partialSum_of_condVar_bdd`,
    `tendstoInMeasure_partialSum_of_ae_condVar_bdd`, `tendsto_prob_partialSum_of_ae_condVar_bdd`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_13798

/-! ### 1. Prefix Filtration and Adapted Sequence Processes -/

section FiltrationAndProcess

/-- Natural prefix filtration $\mathcal{F}_n = \sigma(Y_1, \dots, Y_n)$ on infinite token
trajectories `ℕ → 𝒴`, generated at level `n` by `takePrefix n : (ℕ → 𝒴) → (Fin n → 𝒴)`. -/
def tokenFiltration (𝒴 : Type*) [MeasurableSpace 𝒴] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒴)) where
  seq n := MeasurableSpace.comap (takePrefix n) inferInstance
  mono' m n hmn := by
    have hcomp : (takePrefix m : (ℕ → 𝒴) → Fin m → 𝒴) = Fin.take m hmn ∘ takePrefix n := by
      ext ω k; simp [Fin.take_apply]
    have hmeas : Measurable (Fin.take m hmn : (Fin n → 𝒴) → Fin m → 𝒴) :=
      measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
    dsimp
    rw [hcomp]
    exact (hmeas.comp (comap_measurable (takePrefix n))).comap_le
  le' n := (measurable_takePrefix n).comap_le

lemma tokenFiltration_def (𝒴 : Type*) [MeasurableSpace 𝒴] :
    (tokenFiltration 𝒴 : ℕ → MeasurableSpace (ℕ → 𝒴)) =
      fun n ↦ MeasurableSpace.comap (takePrefix n) inferInstance := by rfl

lemma tokenFiltration_apply (𝒴 : Type*) [MeasurableSpace 𝒴] (n : ℕ) :
    tokenFiltration 𝒴 n = MeasurableSpace.comap (takePrefix n) inferInstance := by rfl

/-- At step `0`, `tokenFiltration 𝒴 0` is the trivial $\sigma$-algebra `⊥`. -/
@[simp] lemma tokenFiltration_zero (𝒴 : Type*) [MeasurableSpace 𝒴] :
    tokenFiltration 𝒴 0 = ⊥ := by
  rw [tokenFiltration_apply, eq_bot_iff]
  rintro _ ⟨s, _, rfl⟩
  have hconst : ∀ ω : ℕ → 𝒴, takePrefix 0 ω = Fin.elim0 := fun _ ↦ Subsingleton.elim _ _
  by_cases hmem : (Fin.elim0 : Fin 0 → 𝒴) ∈ s
  · have huniv : (takePrefix 0 : (ℕ → 𝒴) → Fin 0 → 𝒴) ⁻¹' s = Set.univ :=
      Set.eq_univ_iff_forall.2 fun ω ↦ by rw [Set.mem_preimage, hconst ω]; exact hmem
    rw [huniv]; exact @MeasurableSet.univ _ ⊥
  · have hempty : (takePrefix 0 : (ℕ → 𝒴) → Fin 0 → 𝒴) ⁻¹' s = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ hmem (by rwa [Set.mem_preimage, hconst ω] at hω)
    rw [hempty]; exact @MeasurableSet.empty _ ⊥

@[simp] lemma tokenFiltration_succ (𝒴 : Type*) [MeasurableSpace 𝒴] (n : ℕ) :
    tokenFiltration 𝒴 (n + 1) = MeasurableSpace.comap (takePrefix (n + 1)) inferInstance := by rfl

/-- Because `M.seqMeasure` is a probability measure, `tokenFiltration 𝒴` is $\sigma$-finite with
respect to `M.seqMeasure`. -/
theorem sigmaFiniteFiltration_tokenFiltration {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) :
    SigmaFiniteFiltration M.seqMeasure (tokenFiltration 𝒴) :=
  inferInstance

/-- Sequence of random variables $Z_{n+1}(\omega) = g_n(Y_1(\omega), \dots, Y_{n+1}(\omega))$
determined at index `n` by the length-`(n + 1)` prefix of `ω`. -/
def seqProcess {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) (ω : ℕ → 𝒴) : ℝ :=
  g n (takePrefix (n + 1) ω)

lemma seqProcess_def {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    seqProcess g = fun n ω ↦ g n (takePrefix (n + 1) ω) := by rfl

@[simp] lemma seqProcess_apply {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ)
    (ω : ℕ → 𝒴) :
    seqProcess g n ω = g n (takePrefix (n + 1) ω) := by rfl

/-- Partial sum $S_N(\omega) = \sum_{m=0}^{N-1} Z_{m+1}(\omega)$ of the first `N` sequence
variables. -/
def partialSum {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) (ω : ℕ → 𝒴) : ℝ :=
  ∑ m ∈ Finset.range N, seqProcess g m ω

lemma partialSum_def {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    partialSum g = fun N ω ↦ ∑ m ∈ Finset.range N, seqProcess g m ω := by rfl

@[simp] lemma partialSum_apply {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ)
    (ω : ℕ → 𝒴) :
    partialSum g N ω = ∑ m ∈ Finset.range N, seqProcess g m ω := by rfl

lemma partialSum_zero {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (ω : ℕ → 𝒴) :
    partialSum g 0 ω = 0 := by simp

lemma partialSum_succ {𝒴 : Type*} (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) (ω : ℕ → 𝒴) :
    partialSum g (N + 1) ω = partialSum g N ω + seqProcess g N ω := by
  simp [Finset.sum_range_succ]

private lemma stronglyMeasurable_comp_takePrefix {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (m : ℕ) (h : (Fin m → 𝒴) → ℝ) :
    StronglyMeasurable[tokenFiltration 𝒴 m] (fun ω : ℕ → 𝒴 ↦ h (takePrefix m ω)) := by
  rw [tokenFiltration_apply]
  exact Measurable.of_discrete.stronglyMeasurable.comp_measurable (comap_measurable (takePrefix m))

/-- `seqProcess g n` is $\mathcal{F}_{n+1}$-strongly measurable. -/
theorem stronglyMeasurable_seqProcess {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    StronglyMeasurable[tokenFiltration 𝒴 (n + 1)] (seqProcess g n) :=
  stronglyMeasurable_comp_takePrefix (n + 1) (g n)

private lemma memLp_comp_takePrefix {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) (m : ℕ) (h : (Fin m → 𝒴) → ℝ)
    (p : ℝ≥0∞) :
    MemLp (fun ω : ℕ → 𝒴 ↦ h (takePrefix m ω)) p M.seqMeasure := by
  cases nonempty_fintype 𝒴
  have hmeas : StronglyMeasurable (fun ω : ℕ → 𝒴 ↦ h (takePrefix m ω)) :=
    (stronglyMeasurable_comp_takePrefix m h).mono ((tokenFiltration 𝒴).le m)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (∑ pref : Fin m → 𝒴, ‖h pref‖) ?_
  exact Filter.Eventually.of_forall fun ω ↦
    Finset.single_le_sum (fun pref _ ↦ norm_nonneg (h pref)) (Finset.mem_univ (takePrefix m ω))

/-- Over a finite alphabet `𝒴`, `seqProcess g n` belongs to $L^p(M.\mathrm{seqMeasure})$ for
every $p \in [0, \infty]$. -/
theorem memLp_seqProcess {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (seqProcess g n) p M.seqMeasure :=
  memLp_comp_takePrefix M (n + 1) (g n) p

/-- Over a finite alphabet `𝒴`, `seqProcess g n` is integrable under `M.seqMeasure`. -/
theorem integrable_seqProcess {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    Integrable (seqProcess g n) M.seqMeasure :=
  memLp_one_iff_integrable.1 (memLp_seqProcess M g n 1)

private lemma integrable_partialSum {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) :
    Integrable (partialSum g N) M.seqMeasure := by
  induction N with
  | zero =>
    have h0 : partialSum g 0 = 0 := by ext ω; simp
    rw [h0]; exact integrable_zero _ _ _
  | succ l ih =>
    have hs : partialSum g (l + 1) = partialSum g l + seqProcess g l := by
      ext ω; exact partialSum_succ g l ω
    rw [hs]; exact ih.add (integrable_seqProcess M g l)

end FiltrationAndProcess

/-! ### 2. Conditional Mean, Conditional Variance, and Moment Bounds -/

section AlgebraicConditionalMoments

variable {𝒴 : Type*} [Fintype 𝒴]

/-- Conditional mean $\mu_{n+1}^{(\mathbf{Y})}(\omega) = \sum_{y \in \mathcal{Y}} p_{n+1}(y \mid
\mathbf{Y}_n(\omega))\, g_n([\mathbf{Y}_n(\omega), y])$ of `seqProcess g n` given the first `n`
tokens under sequential model `M`. -/
def condMean (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ)
    (ω : ℕ → 𝒴) : ℝ :=
  ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal * g n (Fin.snoc (takePrefix n ω) y)

lemma condMean_def (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    condMean M g = fun n ω ↦
      ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal * g n (Fin.snoc (takePrefix n ω) y) := by
  rfl

@[simp] lemma condMean_apply (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (n : ℕ) (ω : ℕ → 𝒴) :
    condMean M g n ω =
      ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal * g n (Fin.snoc (takePrefix n ω) y) := by
  rfl

/-- Conditional variance $V_{n+1}^{(\mathbf{Y})}(\omega) = \sum_{y \in \mathcal{Y}} p_{n+1}(y \mid
\mathbf{Y}_n(\omega))\, \bigl(g_n([\mathbf{Y}_n(\omega), y]) - \mu_{n+1}^{(\mathbf{Y})}(\omega)
\bigr)^2$ of `seqProcess g n` given the first `n` tokens under sequential model `M`. -/
def condVarSeq (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ)
    (ω : ℕ → 𝒴) : ℝ :=
  ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal *
    (g n (Fin.snoc (takePrefix n ω) y) - condMean M g n ω) ^ 2

lemma condVarSeq_def (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    condVarSeq M g = fun n ω ↦
      ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal *
        (g n (Fin.snoc (takePrefix n ω) y) - condMean M g n ω) ^ 2 := by rfl

@[simp] lemma condVarSeq_apply (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (n : ℕ) (ω : ℕ → 𝒴) :
    condVarSeq M g n ω =
      ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal *
        (g n (Fin.snoc (takePrefix n ω) y) - condMean M g n ω) ^ 2 := by rfl

/-- Cumulative conditional mean $\mu_{S_N}^{(\mathbf{Y})}(\omega) = \sum_{m=0}^{N-1}
\mu_{m+1}^{(\mathbf{Y})}(\omega)$. -/
def condMeanSum (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ)
    (ω : ℕ → 𝒴) : ℝ :=
  ∑ m ∈ Finset.range N, condMean M g m ω

lemma condMeanSum_def (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    condMeanSum M g = fun N ω ↦ ∑ m ∈ Finset.range N, condMean M g m ω := by rfl

@[simp] lemma condMeanSum_apply (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (N : ℕ) (ω : ℕ → 𝒴) :
    condMeanSum M g N ω = ∑ m ∈ Finset.range N, condMean M g m ω := by rfl

lemma condMeanSum_zero (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (ω : ℕ → 𝒴) : condMeanSum M g 0 ω = 0 := by simp

lemma condMeanSum_succ (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (N : ℕ) (ω : ℕ → 𝒴) :
    condMeanSum M g (N + 1) ω = condMeanSum M g N ω + condMean M g N ω := by
  simp [Finset.sum_range_succ]

/-- Conditional second-moment decomposition expressing $V_{n+1}^{(\mathbf{Y})}$ as conditional
second moment minus squared conditional mean. -/
theorem condVarSeq_eq_sub_sq (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (n : ℕ) (ω : ℕ → 𝒴) :
    condVarSeq M g n ω =
      (∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal *
        (g n (Fin.snoc (takePrefix n ω) y)) ^ 2) - (condMean M g n ω) ^ 2 := by
  set p := M.nextDist n (takePrefix n ω)
  set μ := condMean M g n ω
  calc
    condVarSeq M g n ω
        = ∑ y : 𝒴, ((p y).toReal * (g n (Fin.snoc (takePrefix n ω) y)) ^ 2 -
            2 * μ * ((p y).toReal * g n (Fin.snoc (takePrefix n ω) y)) +
            μ ^ 2 * (p y).toReal) := by
          rw [condVarSeq_apply]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (∑ y : 𝒴, (p y).toReal * (g n (Fin.snoc (takePrefix n ω) y)) ^ 2) -
          2 * μ * (∑ y : 𝒴, (p y).toReal * g n (Fin.snoc (takePrefix n ω) y)) +
          μ ^ 2 * (∑ y : 𝒴, (p y).toReal) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ y : 𝒴, (p y).toReal * (g n (Fin.snoc (takePrefix n ω) y)) ^ 2) - μ ^ 2 := by
          have hμ : ∑ y : 𝒴, (p y).toReal * g n (Fin.snoc (takePrefix n ω) y) = μ := rfl
          rw [hμ, PMF.sum_toReal_eq_one p]; ring

/-- `condVarSeq M g n ω` is nonnegative everywhere. -/
theorem condVarSeq_nonneg (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (n : ℕ) (ω : ℕ → 𝒴) : 0 ≤ condVarSeq M g n ω :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Uniform bound on `|condMean M g n ω|` when `|g n y| ≤ G` for all `y`. -/
theorem abs_condMean_le_of_bdd (M : SequentialModel 𝒴) {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ}
    {n : ℕ} {G : ℝ} (hG : ∀ y : Fin (n + 1) → 𝒴, |g n y| ≤ G) (ω : ℕ → 𝒴) :
    |condMean M g n ω| ≤ G := by
  rw [condMean_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ y : 𝒴, |(M.nextDist n (takePrefix n ω) y).toReal * g n (Fin.snoc (takePrefix n ω) y)|
        ≤ ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal * G := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hG _) ENNReal.toReal_nonneg
    _ = G := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (M.nextDist n (takePrefix n ω)), one_mul]

/-- Uniform bound on `condVarSeq M g n ω` when `|g n y| ≤ G` for all `y`. -/
theorem condVarSeq_le_sq_of_bdd (M : SequentialModel 𝒴) {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ}
    {n : ℕ} {G : ℝ} (hG : ∀ y : Fin (n + 1) → 𝒴, |g n y| ≤ G) (ω : ℕ → 𝒴) :
    condVarSeq M g n ω ≤ G ^ 2 := by
  rw [condVarSeq_eq_sub_sq]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  calc
    ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal * (g n (Fin.snoc (takePrefix n ω) y)) ^ 2
        ≤ ∑ y : 𝒴, (M.nextDist n (takePrefix n ω) y).toReal * G ^ 2 := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG _) 2
    _ = G ^ 2 := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (M.nextDist n (takePrefix n ω)), one_mul]

end AlgebraicConditionalMoments

/-! ### 3. Measure-Theoretic Bridges, Martingale Structure, and Variance Sum -/

section MartingaleAndVariance

variable {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- `condMean M g n` is $\mathcal{F}_n$-strongly measurable. -/
theorem stronglyMeasurable_condMean (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    StronglyMeasurable[tokenFiltration 𝒴 n] (condMean M g n) :=
  stronglyMeasurable_comp_takePrefix n
    (fun pref ↦ ∑ y : 𝒴, (M.nextDist n pref y).toReal * g n (Fin.snoc pref y))

/-- `condMean M g` is strongly adapted to `tokenFiltration 𝒴`. -/
theorem stronglyAdapted_condMean (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    StronglyAdapted (tokenFiltration 𝒴) (condMean M g) :=
  stronglyMeasurable_condMean M g

/-- `condMean M g n` belongs to $L^p(M.\mathrm{seqMeasure})$ for every $p \in [0, \infty]$. -/
theorem memLp_condMean (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (n : ℕ) (p : ℝ≥0∞) : MemLp (condMean M g n) p M.seqMeasure :=
  memLp_comp_takePrefix M n
    (fun pref ↦ ∑ y : 𝒴, (M.nextDist n pref y).toReal * g n (Fin.snoc pref y)) p

/-- `condMean M g n` is integrable under `M.seqMeasure`. -/
theorem integrable_condMean (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (n : ℕ) : Integrable (condMean M g n) M.seqMeasure :=
  memLp_one_iff_integrable.1 (memLp_condMean M g n 1)

/-- `condVarSeq M g n` is $\mathcal{F}_n$-strongly measurable. -/
theorem stronglyMeasurable_condVarSeq (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    StronglyMeasurable[tokenFiltration 𝒴 n] (condVarSeq M g n) :=
  stronglyMeasurable_comp_takePrefix n (fun pref ↦
    ∑ y : 𝒴, (M.nextDist n pref y).toReal *
      (g n (Fin.snoc pref y) -
        ∑ z : 𝒴, (M.nextDist n pref z).toReal * g n (Fin.snoc pref z)) ^ 2)

/-- `condVarSeq M g n` is integrable under `M.seqMeasure`. -/
theorem integrable_condVarSeq (M : SequentialModel 𝒴) (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ)
    (n : ℕ) : Integrable (condVarSeq M g n) M.seqMeasure :=
  memLp_one_iff_integrable.1 <| memLp_comp_takePrefix M n (fun pref ↦
    ∑ y : 𝒴, (M.nextDist n pref y).toReal *
      (g n (Fin.snoc pref y) -
        ∑ z : 𝒴, (M.nextDist n pref z).toReal * g n (Fin.snoc pref z)) ^ 2) 1

private lemma integral_comp_takePrefix_eq_sum (M : SequentialModel 𝒴) (m : ℕ)
    (h : (Fin m → 𝒴) → ℝ) :
    ∫ ω, h (takePrefix m ω) ∂M.seqMeasure =
      ∑ y : Fin m → 𝒴, (M.prefixPMF m y).toReal * h y := by
  have hmeas : Measurable h := Measurable.of_discrete
  rw [← integral_map (measurable_takePrefix m).aemeasurable hmeas.aestronglyMeasurable,
    M.seqMeasure_map_takePrefix m, PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _

private def snocEquiv (n : ℕ) : ((Fin n → 𝒴) × 𝒴) ≃ (Fin (n + 1) → 𝒴) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last n))
  left_inv p := by ext <;> simp [Fin.init, Fin.snoc_castSucc]
  right_inv z := Fin.snoc_init_self z

/-- Canonical conditional-expectation bridge: the measure-theoretic conditional expectation
`(M.seqMeasure)[seqProcess g n | tokenFiltration 𝒴 n]` agrees almost everywhere with
`condMean M g n`. -/
theorem condExp_seqProcess_ae_eq (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    (M.seqMeasure)[seqProcess g n | tokenFiltration 𝒴 n] =ᵐ[M.seqMeasure] condMean M g n := by
  classical
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((tokenFiltration 𝒴).le n)
    (integrable_seqProcess M g n) (fun _ _ _ ↦ (integrable_condMean M g n).integrableOn)
    (fun s hs _ ↦ ?_) (stronglyMeasurable_condMean M g n).aestronglyMeasurable
  rw [tokenFiltration_apply] at hs
  rcases hs with ⟨A, hA, rfl⟩
  have hpre_meas : MeasurableSet ((takePrefix n : (ℕ → 𝒴) → Fin n → 𝒴) ⁻¹' A) :=
    measurable_takePrefix n hA
  rw [← integral_indicator hpre_meas, ← integral_indicator hpre_meas]
  let F : (Fin n → 𝒴) → ℝ := A.indicator fun pref ↦
    ∑ y : 𝒴, (M.nextDist n pref y).toReal * g n (Fin.snoc pref y)
  let G : (Fin (n + 1) → 𝒴) → ℝ := (Fin.init ⁻¹' A).indicator (g n)
  have hinit_take : ∀ ω : ℕ → 𝒴, Fin.init (takePrefix (n + 1) ω) = takePrefix n ω := fun ω ↦ by
    ext k; simp [Fin.init]
  have hlhs : (((takePrefix n : (ℕ → 𝒴) → Fin n → 𝒴) ⁻¹' A).indicator (condMean M g n)) =
      fun ω ↦ F (takePrefix n ω) := by
    ext ω; by_cases hω : takePrefix n ω ∈ A <;> simp [F, hω]
  have hrhs : (((takePrefix n : (ℕ → 𝒴) → Fin n → 𝒴) ⁻¹' A).indicator (seqProcess g n)) =
      fun ω ↦ G (takePrefix (n + 1) ω) := by
    ext ω
    by_cases hω : takePrefix n ω ∈ A
    · have hω' : Fin.init (takePrefix (n + 1) ω) ∈ A := by rwa [hinit_take]
      simp [G, hω, hω']
    · have hω' : Fin.init (takePrefix (n + 1) ω) ∉ A := by rwa [hinit_take]
      simp [G, hω, hω']
  rw [hlhs, hrhs, integral_comp_takePrefix_eq_sum M n F,
    integral_comp_takePrefix_eq_sum M (n + 1) G, ← Equiv.sum_comp (snocEquiv (𝒴 := 𝒴) n),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pref _ ↦ ?_
  have hsnoc_init : ∀ y : 𝒴, Fin.init (Fin.snoc pref y : Fin (n + 1) → 𝒴) = pref := fun y ↦ by
    ext k; simp [Fin.init, Fin.snoc_castSucc]
  by_cases hpref : pref ∈ A
  · simp only [F, G, snocEquiv, Equiv.coe_fn_mk, Set.indicator_of_mem hpref, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmem' : (Fin.snoc pref y : Fin (n + 1) → 𝒴) ∈ Fin.init ⁻¹' A := by
      simp [hsnoc_init y, hpref]
    rw [Set.indicator_of_mem hmem', M.prefixPMF_succ_apply, hsnoc_init y, Fin.snoc_last,
      ENNReal.toReal_mul, mul_assoc]
  · simp only [F, G, snocEquiv, Equiv.coe_fn_mk, Set.indicator_of_notMem hpref, mul_zero]
    symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hmem' : (Fin.snoc pref y : Fin (n + 1) → 𝒴) ∉ Fin.init ⁻¹' A := by
      simp [hsnoc_init y, hpref]
    simp [Set.indicator_of_notMem hmem']

/-- Canonical conditional-variance bridge: `ProbabilityTheory.condVar` of `seqProcess g n` given
`tokenFiltration 𝒴 n` under `M.seqMeasure` agrees almost everywhere with `condVarSeq M g n`. -/
theorem condVar_seqProcess_ae_eq (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    ProbabilityTheory.condVar (tokenFiltration 𝒴 n) (seqProcess g n) M.seqMeasure
      =ᵐ[M.seqMeasure] condVarSeq M g n := by
  let gSq : (m : ℕ) → (Fin (m + 1) → 𝒴) → ℝ := fun m y ↦ (g m y) ^ 2
  have hsq_eq : (seqProcess g n) ^ 2 = seqProcess gSq n := by ext ω; simp [gSq]
  have hvar := ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp
    ((tokenFiltration 𝒴).le n) (memLp_seqProcess M g n 2)
  rw [hsq_eq] at hvar
  filter_upwards [hvar, condExp_seqProcess_ae_eq M gSq n, condExp_seqProcess_ae_eq M g n]
    with ω hω hsq hmean
  dsimp at hω
  rw [hω, hsq, hmean, condVarSeq_eq_sub_sq]
  simp [gSq]

/-- Tower-law expectation identity $\mathbb{E}[Z_{n+1}] = \mathbb{E}[\mu_{n+1}^{(\mathbf{Y})}]$. -/
theorem integral_seqProcess_eq_integral_condMean (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    ∫ ω, seqProcess g n ω ∂M.seqMeasure = ∫ ω, condMean M g n ω ∂M.seqMeasure := by
  rw [← integral_condExp ((tokenFiltration 𝒴).le n)]
  exact integral_congr_ae (condExp_seqProcess_ae_eq M g n)

/-- Tower-law second-moment identity
$\mathbb{E}[(Z_{n+1} - \mu_{n+1}^{(\mathbf{Y})})^2] = \mathbb{E}[V_{n+1}^{(\mathbf{Y})}]$. -/
theorem integral_seqProcess_sub_condMean_sq_eq (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (n : ℕ) :
    ∫ ω, (seqProcess g n ω - condMean M g n ω) ^ 2 ∂M.seqMeasure =
      ∫ ω, condVarSeq M g n ω ∂M.seqMeasure := by
  let gDevSq : (m : ℕ) → (Fin (m + 1) → 𝒴) → ℝ := fun m y ↦
    (g m y - ∑ z : 𝒴, (M.nextDist m (Fin.init y) z).toReal * g m (Fin.snoc (Fin.init y) z)) ^ 2
  have hproc : (fun ω ↦ (seqProcess g n ω - condMean M g n ω) ^ 2) = seqProcess gDevSq n := by
    ext ω
    have hinit : Fin.init (takePrefix (n + 1) ω) = takePrefix n ω := by ext k; simp [Fin.init]
    simp [gDevSq, hinit]
  have hmean : condMean M gDevSq n = condVarSeq M g n := by
    ext ω
    simp only [condMean_apply, condVarSeq_apply, gDevSq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinit : Fin.init (Fin.snoc (takePrefix n ω) y : Fin (n + 1) → 𝒴) = takePrefix n ω := by
      ext k; simp [Fin.init, Fin.snoc_castSucc]
    rw [hinit]
  rw [hproc, integral_seqProcess_eq_integral_condMean M gDevSq n, hmean]

private lemma integrable_condMeanSum (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) :
    Integrable (condMeanSum M g N) M.seqMeasure := by
  induction N with
  | zero =>
    have h0 : condMeanSum M g 0 = 0 := by ext ω; simp
    rw [h0]; exact integrable_zero _ _ _
  | succ l ih =>
    have hs : condMeanSum M g (l + 1) = condMeanSum M g l + condMean M g l := by
      ext ω; exact condMeanSum_succ M g l ω
    rw [hs]; exact ih.add (integrable_condMean M g l)

/-- Linearity and tower law for partial sums:
$\mathbb{E}[S_N] = \mathbb{E}[\mu_{S_N}^{(\mathbf{Y})}]$. -/
theorem integral_partialSum_eq_integral_condMeanSum (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) :
    ∫ ω, partialSum g N ω ∂M.seqMeasure = ∫ ω, condMeanSum M g N ω ∂M.seqMeasure := by
  induction N with
  | zero => simp
  | succ l ih =>
    simp_rw [partialSum_succ, condMeanSum_succ]
    rw [integral_add (integrable_partialSum M g l) (integrable_seqProcess M g l),
      integral_add (integrable_condMeanSum M g l) (integrable_condMean M g l), ih,
      integral_seqProcess_eq_integral_condMean]

/-- The centered partial sum $S_N - \mu_{S_N}^{(\mathbf{Y})}$ has mean zero. -/
theorem integral_partialSum_sub_condMeanSum_eq_zero (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) :
    ∫ ω, (partialSum g N ω - condMeanSum M g N ω) ∂M.seqMeasure = 0 := by
  rw [integral_sub (integrable_partialSum M g N) (integrable_condMeanSum M g N),
    integral_partialSum_eq_integral_condMeanSum, sub_self]

/-- The sequence $Z_{n+1} - \mu_{n+1}^{(\mathbf{Y})}$ is a martingale difference sequence with
respect to `tokenFiltration 𝒴` and `M.seqMeasure`. -/
theorem isMartingaleDifference_seqProcess_sub_condMean (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    IsMartingaleDifference (fun n ω ↦ seqProcess g n ω - condMean M g n ω)
      (tokenFiltration 𝒴) M.seqMeasure := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · exact (stronglyMeasurable_seqProcess g n).sub
      ((stronglyMeasurable_condMean M g n).mono ((tokenFiltration 𝒴).mono (Nat.le_succ n)))
  · exact (integrable_seqProcess M g n).sub (integrable_condMean M g n)
  · change (M.seqMeasure)[seqProcess g n - condMean M g n | tokenFiltration 𝒴 n]
      =ᵐ[M.seqMeasure] 0
    have hsub := condExp_sub (m := tokenFiltration 𝒴 n)
      (integrable_seqProcess M g n) (integrable_condMean M g n)
    have hself := condExp_of_stronglyMeasurable ((tokenFiltration 𝒴).le n)
      (stronglyMeasurable_condMean M g n) (integrable_condMean M g n)
    filter_upwards [hsub, condExp_seqProcess_ae_eq M g n] with ω hω1 hω2
    dsimp at hω1 ⊢
    rw [hω1, hω2, hself, sub_self]

/-- The centered partial-sum process $S_N - \mu_{S_N}^{(\mathbf{Y})}$ is a martingale with respect
to `tokenFiltration 𝒴` and `M.seqMeasure`. -/
theorem martingale_partialSum_sub_condMeanSum (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) :
    Martingale (fun N ω ↦ partialSum g N ω - condMeanSum M g N ω)
      (tokenFiltration 𝒴) M.seqMeasure := by
  have hsum : (fun N ω ↦ partialSum g N ω - condMeanSum M g N ω) =
      martingaleSum (fun n ω ↦ seqProcess g n ω - condMean M g n ω) := by
    ext N ω; rw [martingaleSum_def, partialSum_apply, condMeanSum_apply, ← Finset.sum_sub_distrib]
  rw [hsum]
  exact (isMartingaleDifference_seqProcess_sub_condMean M g).martingale_martingaleSum

private lemma stronglyMeasurable_condMeanSum (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) :
    StronglyMeasurable[tokenFiltration 𝒴 N] (condMeanSum M g N) := by
  induction N with
  | zero =>
    have h0 : condMeanSum M g 0 = 0 := by ext ω; simp
    rw [h0]; exact stronglyMeasurable_zero
  | succ l ih =>
    have hs : condMeanSum M g (l + 1) = condMeanSum M g l + condMean M g l := by
      ext ω; exact condMeanSum_succ M g l ω
    rw [hs]
    exact (ih.mono ((tokenFiltration 𝒴).mono (Nat.le_succ l))).add
      ((stronglyMeasurable_condMean M g l).mono ((tokenFiltration 𝒴).mono (Nat.le_succ l)))

private lemma memLp_partialSum_sub_condMeanSum (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ partialSum g N ω - condMeanSum M g N ω) p M.seqMeasure := by
  induction N with
  | zero =>
    have h0 : (fun ω ↦ partialSum g 0 ω - condMeanSum M g 0 ω) = 0 := by ext ω; simp
    rw [h0]; exact MemLp.zero
  | succ l ih =>
    have hs : (fun ω ↦ partialSum g (l + 1) ω - condMeanSum M g (l + 1) ω) =
        (fun ω ↦ partialSum g l ω - condMeanSum M g l ω) +
          (fun ω ↦ seqProcess g l ω - condMean M g l ω) := by
      ext ω; dsimp only [Pi.add_apply]; rw [partialSum_succ, condMeanSum_succ]; ring
    rw [hs]
    exact ih.add ((memLp_seqProcess M g l p).sub (memLp_condMean M g l p))

/-- Conditional orthogonality identity
$\mathbb{E}\bigl[(S_l - \mu_{S_l}^{(\mathbf{Y})})(Z_{l+1} - \mu_{l+1}^{(\mathbf{Y})}) \mid
\mathcal{F}_l\bigr] = 0$ almost everywhere. -/
theorem condExp_partialSum_mul_seqProcess_sub_ae_eq_zero (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (l : ℕ) :
    (M.seqMeasure)[fun ω ↦ (partialSum g l ω - condMeanSum M g l ω) *
      (seqProcess g l ω - condMean M g l ω) | tokenFiltration 𝒴 l] =ᵐ[M.seqMeasure] 0 := by
  let S : (ℕ → 𝒴) → ℝ := fun ω ↦ partialSum g l ω - condMeanSum M g l ω
  let D : (ℕ → 𝒴) → ℝ := fun ω ↦ seqProcess g l ω - condMean M g l ω
  have hS_meas : StronglyMeasurable[tokenFiltration 𝒴 l] S :=
    (martingale_partialSum_sub_condMeanSum M g).stronglyAdapted l
  have hprod : Integrable (S * D) M.seqMeasure :=
    memLp_one_iff_integrable.1 ((memLp_partialSum_sub_condMeanSum M g l 2).mul
      ((memLp_seqProcess M g l 2).sub (memLp_condMean M g l 2)))
  have hD_int : Integrable D M.seqMeasure :=
    (integrable_seqProcess M g l).sub (integrable_condMean M g l)
  change (M.seqMeasure)[S * D | tokenFiltration 𝒴 l] =ᵐ[M.seqMeasure] 0
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := tokenFiltration 𝒴 l)
    hS_meas hprod hD_int
  have hD0 := (isMartingaleDifference_seqProcess_sub_condMean M g).condExp_ae_eq_zero l
  filter_upwards [hpull, hD0] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, Pi.zero_apply, mul_zero]

/-- Iterated-expectation orthogonality identity
$\mathbb{E}\bigl[(S_l - \mu_{S_l}^{(\mathbf{Y})})(Z_{l+1} - \mu_{l+1}^{(\mathbf{Y})})\bigr] = 0$.
-/
theorem integral_partialSum_sub_mul_seqProcess_sub_eq_zero (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (l : ℕ) :
    ∫ ω, (partialSum g l ω - condMeanSum M g l ω) *
      (seqProcess g l ω - condMean M g l ω) ∂M.seqMeasure = 0 := by
  rw [← integral_condExp ((tokenFiltration 𝒴).le l),
    integral_congr_ae (condExp_partialSum_mul_seqProcess_sub_ae_eq_zero M g l)]
  simp

/-- Inductive variance decomposition of the centered partial sum:
$\mathbb{E}\bigl[(S_N - \mu_{S_N}^{(\mathbf{Y})})^2\bigr] = \sum_{m=0}^{N-1}
\mathbb{E}\bigl[V_{m+1}^{(\mathbf{Y})}\bigr]$. -/
theorem variance_partialSum_sub_condMeanSum (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) :
    ∫ ω, (partialSum g N ω - condMeanSum M g N ω) ^ 2 ∂M.seqMeasure =
      ∑ m ∈ Finset.range N, ∫ ω, condVarSeq M g m ω ∂M.seqMeasure := by
  induction N with
  | zero => simp
  | succ l ih =>
    have hS_L2 := memLp_partialSum_sub_condMeanSum M g l 2
    have hd_L2 : MemLp (fun ω ↦ seqProcess g l ω - condMean M g l ω) 2 M.seqMeasure :=
      (memLp_seqProcess M g l 2).sub (memLp_condMean M g l 2)
    have hint_S2 : Integrable (fun ω ↦ (partialSum g l ω - condMeanSum M g l ω) ^ 2)
        M.seqMeasure := hS_L2.integrable_sq
    have hint_d2 : Integrable (fun ω ↦ (seqProcess g l ω - condMean M g l ω) ^ 2)
        M.seqMeasure := hd_L2.integrable_sq
    have hint_sum : Integrable (fun ω ↦ (partialSum g l ω - condMeanSum M g l ω) ^ 2 +
        (seqProcess g l ω - condMean M g l ω) ^ 2) M.seqMeasure := hint_S2.add hint_d2
    have hint_prod : Integrable (fun ω ↦ (partialSum g l ω - condMeanSum M g l ω) *
        (seqProcess g l ω - condMean M g l ω)) M.seqMeasure :=
      memLp_one_iff_integrable.1 (hS_L2.mul hd_L2)
    have hexpand : (fun ω ↦ (partialSum g (l + 1) ω - condMeanSum M g (l + 1) ω) ^ 2) =
        fun ω ↦ ((partialSum g l ω - condMeanSum M g l ω) ^ 2 +
          (seqProcess g l ω - condMean M g l ω) ^ 2) +
          2 * ((partialSum g l ω - condMeanSum M g l ω) *
            (seqProcess g l ω - condMean M g l ω)) := by
      ext ω; rw [partialSum_succ, condMeanSum_succ]; ring
    rw [hexpand, integral_add hint_sum (hint_prod.const_mul 2), integral_add hint_S2 hint_d2,
      integral_const_mul, integral_partialSum_sub_mul_seqProcess_sub_eq_zero, mul_zero, add_zero,
      ih, integral_seqProcess_sub_condMean_sq_eq, Finset.sum_range_succ]

/-- Identification of `ProbabilityTheory.variance` of $S_N - \mu_{S_N}^{(\mathbf{Y})}$ with the
sum of expected conditional variances. -/
theorem probVariance_partialSum_sub_condMeanSum (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) :
    ProbabilityTheory.variance (fun ω ↦ partialSum g N ω - condMeanSum M g N ω) M.seqMeasure =
      ∑ m ∈ Finset.range N, ∫ ω, condVarSeq M g m ω ∂M.seqMeasure := by
  rw [ProbabilityTheory.variance_eq_integral
      (memLp_partialSum_sub_condMeanSum M g N 2).aemeasurable,
    integral_partialSum_sub_condMeanSum_eq_zero]
  simpa using variance_partialSum_sub_condMeanSum M g N

/-! ### 4. Chebyshev Inequality and Generalized Weak Law of Large Numbers -/

/-- Non-asymptotic Chebyshev bound (`≤` tail) for the normalized martingale sum
$\frac{1}{N}|S_N - \mu_{S_N}^{(\mathbf{Y})}|$. -/
theorem meas_ge_partialSum_sub_condMeanSum_le (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    M.seqMeasure {ω | ε ≤ (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|} ≤
      ENNReal.ofReal
        ((∑ m ∈ Finset.range N, ∫ ω, condVarSeq M g m ω ∂M.seqMeasure) /
          ((N : ℝ) ^ 2 * ε ^ 2)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hempty : {ω : ℕ → 𝒴 |
        ε ≤ ((0 : ℕ) : ℝ)⁻¹ * |partialSum g 0 ω - condMeanSum M g 0 ω|} = ∅ := by
      ext ω; simp [not_le.2 hε]
    rw [hempty, measure_empty]
    exact zero_le
  · let Y : (ℕ → 𝒴) → ℝ := fun ω ↦ (N : ℝ)⁻¹ * (partialSum g N ω - condMeanSum M g N ω)
    have hY_L2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) M.seqMeasure := by
      have hY_mem : MemLp Y 2 M.seqMeasure :=
        (memLp_partialSum_sub_condMeanSum M g N 2).const_mul (N : ℝ)⁻¹
      exact (hY_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (Filter.Eventually.of_forall fun ω ↦ by simp)
    have hset : {ω | ε ≤ (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|} =
        {ω | ε ≤ ‖Y ω‖} := by
      ext ω; simp [Y, Real.norm_eq_abs]
    have hint_eq : ∫ ω, ‖Y ω‖ ^ 2 ∂M.seqMeasure =
        (∑ m ∈ Finset.range N, ∫ ω, condVarSeq M g m ω ∂M.seqMeasure) / (N : ℝ) ^ 2 := by
      have hsq : (fun ω ↦ ‖Y ω‖ ^ 2) =
          fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * (partialSum g N ω - condMeanSum M g N ω) ^ 2 := by
        ext ω; simp only [Y, Real.norm_eq_abs, sq_abs]; ring
      rw [hsq, integral_const_mul, variance_partialSum_sub_condMeanSum, div_eq_inv_mul]
    rw [hset, ← div_div, ← hint_eq]
    exact TauCeti.meas_ge_le_integral_norm_sq_div_sq hY_L2 hε

/-- Non-asymptotic Chebyshev bound (`<` tail) for the normalized martingale sum
$\frac{1}{N}|S_N - \mu_{S_N}^{(\mathbf{Y})}|$. -/
theorem meas_gt_partialSum_sub_condMeanSum_le (M : SequentialModel 𝒴)
    (g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    M.seqMeasure {ω | ε < (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|} ≤
      ENNReal.ofReal
        ((∑ m ∈ Finset.range N, ∫ ω, condVarSeq M g m ω ∂M.seqMeasure) /
          ((N : ℝ) ^ 2 * ε ^ 2)) := by
  have hsub : {ω | ε < (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|} ⊆
      {ω | ε ≤ (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|} := fun _ h ↦
    Set.mem_ofPred.2 (le_of_lt (Set.mem_ofPred.1 h))
  exact (measure_mono hsub).trans (meas_ge_partialSum_sub_condMeanSum_le M g N hε)

/-- Convergence in measure of $\frac{1}{N}(S_N - \mu_{S_N}^{(\mathbf{Y})})$ to $0$ under a uniform
upper bound `condVarSeq M g n ω ≤ V` on conditional variances. -/
theorem tendstoInMeasure_partialSum_sub_condMeanSum_of_condVar_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {V : ℝ} (hV : ∀ n ω, condVarSeq M g n ω ≤ V) :
    TendstoInMeasure M.seqMeasure
      (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * (partialSum g N ω - condMeanSum M g N ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((V / ε ^ 2) * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun N : ℕ ↦ (V / ε ^ 2) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      rw [← mul_zero (V / ε ^ 2)]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hset : {ω : ℕ → 𝒴 |
      ε ≤ ‖(N : ℝ)⁻¹ * (partialSum g N ω - condMeanSum M g N ω) - (0 : (ℕ → 𝒴) → ℝ) ω‖} =
      {ω | ε ≤ (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|} := by
    ext ω; simp [Real.norm_eq_abs]
  rw [hset]
  refine (meas_ge_partialSum_sub_condMeanSum_le M g N hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum_le : (∑ m ∈ Finset.range N, ∫ ω, condVarSeq M g m ω ∂M.seqMeasure) ≤ (N : ℝ) * V := by
    calc
      (∑ m ∈ Finset.range N, ∫ ω, condVarSeq M g m ω ∂M.seqMeasure)
          ≤ ∑ _m ∈ Finset.range N, V := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hint := integral_mono (integrable_condVarSeq M g m) (integrable_const V) (hV m)
            simpa using hint
      _ = (N : ℝ) * V := by simp
  refine (div_le_div_of_nonneg_right hsum_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
  field_simp [hN_pos.ne', hε.ne']

/-- Tail-probability convergence $\Pr(\frac{1}{N}|S_N - \mu_{S_N}^{(\mathbf{Y})}| > \varepsilon)
\to 0$ under a uniform upper bound on conditional variances. -/
theorem tendsto_prob_partialSum_sub_condMeanSum_of_condVar_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {V : ℝ}
    (hV : ∀ n ω, condVarSeq M g n ω ≤ V) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ ↦ M.seqMeasure {ω | ε < (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|})
      atTop (𝓝 0) := by
  have hconv := (tendstoInMeasure_iff_norm.1
    (tendstoInMeasure_partialSum_sub_condMeanSum_of_condVar_bdd M hV)) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    (Filter.Eventually.of_forall fun _ ↦ zero_le)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  have hsub : {ω | ε < (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|} ⊆
      {ω | ε ≤ ‖(N : ℝ)⁻¹ * (partialSum g N ω - condMeanSum M g N ω) -
        (0 : (ℕ → 𝒴) → ℝ) ω‖} := by
    intro ω hω
    simpa [Real.norm_eq_abs] using le_of_lt hω
  exact measure_mono hsub

/-- Tail-probability convergence $\Pr(\frac{1}{N}|S_N - \mu_{S_N}^{(\mathbf{Y})}| > \varepsilon)
\to 0$ under a uniform process bound `|g n y| ≤ G`. -/
theorem tendsto_prob_partialSum_sub_condMeanSum_of_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {G : ℝ}
    (hG : ∀ n (y : Fin (n + 1) → 𝒴), |g n y| ≤ G) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ ↦ M.seqMeasure {ω | ε < (N : ℝ)⁻¹ * |partialSum g N ω - condMeanSum M g N ω|})
      atTop (𝓝 0) :=
  tendsto_prob_partialSum_sub_condMeanSum_of_condVar_bdd M
    (fun n ω ↦ condVarSeq_le_sq_of_bdd M (hG n) ω) hε

/-- Convergence in measure of $\frac{1}{N}(S_N - \mu_{S_N}^{(\mathbf{Y})})$ to $0$ under a uniform
process bound `|g n y| ≤ G`. -/
theorem tendstoInMeasure_partialSum_sub_condMeanSum_of_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {G : ℝ}
    (hG : ∀ n (y : Fin (n + 1) → 𝒴), |g n y| ≤ G) :
    TendstoInMeasure M.seqMeasure
      (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * (partialSum g N ω - condMeanSum M g N ω)) atTop 0 :=
  tendstoInMeasure_partialSum_sub_condMeanSum_of_condVar_bdd M
    (fun n ω ↦ condVarSeq_le_sq_of_bdd M (hG n) ω)

private lemma tendstoInMeasure_add_aux {α E : Type*} {_ : MeasurableSpace α}
    [SeminormedAddCommGroup E] {μ : Measure α} {f₁ f₂ : ℕ → α → E} {g₁ g₂ : α → E}
    (h₁ : TendstoInMeasure μ f₁ atTop g₁) (h₂ : TendstoInMeasure μ f₂ atTop g₂) :
    TendstoInMeasure μ (fun N ω ↦ f₁ N ω + f₂ N ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto
      (fun N ↦ μ {ω | ε / 2 ≤ ‖f₁ N ω - g₁ ω‖} + μ {ω | ε / 2 ≤ ‖f₂ N ω - g₂ ω‖})
      atTop (𝓝 0) := by
    rw [← zero_add (0 : ℝ≥0∞)]
    exact (h₁ (ε / 2) hε2).add (h₂ (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ zero_le)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  have hsub : {ω | ε ≤ ‖(f₁ N ω + f₂ N ω) - (g₁ ω + g₂ ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f₁ N ω - g₁ ω‖} ∪ {ω | ε / 2 ≤ ‖f₂ N ω - g₂ ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have htri : ‖(f₁ N ω + f₂ N ω) - (g₁ ω + g₂ ω)‖ ≤
        ‖f₁ N ω - g₁ ω‖ + ‖f₂ N ω - g₂ ω‖ := by
      rw [add_sub_add_comm]; exact norm_add_le _ _
    linarith [hlt.1, hlt.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendsto_prob_gt_of_tendstoInMeasure {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : TendstoInMeasure μ f atTop g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ μ {ω | ε < |f N ω - g ω|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendstoInMeasure_iff_norm.1 hf) ε hε) (Filter.Eventually.of_forall fun _ ↦ zero_le)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  have hsub : {ω | ε < |f N ω - g ω|} ⊆ {ω | ε ≤ ‖f N ω - g ω‖} := fun _ hω ↦ by
    simpa [Real.norm_eq_abs] using le_of_lt hω
  exact measure_mono hsub

/-- Generalized Weak Law of Large Numbers (convergence-in-measure form, under bounded conditional
variances): if $\frac{1}{N}\mu_{S_N}^{(\mathbf{Y})}$ converges in measure to `μLim`, then so does
the sample mean $\frac{1}{N}S_N$. -/
theorem tendstoInMeasure_partialSum_of_condVar_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {V : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hV : ∀ n ω, condVarSeq M g n ω ≤ V)
    (hμ : TendstoInMeasure M.seqMeasure
      (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop μLim) :
    TendstoInMeasure M.seqMeasure (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * partialSum g N ω) atTop μLim := by
  have hcomb := tendstoInMeasure_add_aux
    (tendstoInMeasure_partialSum_sub_condMeanSum_of_condVar_bdd M hV) hμ
  have hfun : (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * (partialSum g N ω - condMeanSum M g N ω) +
      (N : ℝ)⁻¹ * condMeanSum M g N ω) =
      fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * partialSum g N ω := by ext N ω; ring
  have hlim : (fun ω ↦ (0 : (ℕ → 𝒴) → ℝ) ω + μLim ω) = μLim := by ext ω; simp
  rwa [hfun, hlim] at hcomb

/-- Generalized Weak Law of Large Numbers (tail-probability form, under bounded conditional
variances): if $\frac{1}{N}\mu_{S_N}^{(\mathbf{Y})}$ converges in measure to `μLim`, then
$\Pr\bigl(|\frac{1}{N}S_N - \mu^{(\mathbf{Y})}| > \varepsilon\bigr) \to 0$ for all
$\varepsilon > 0$. -/
theorem tendsto_prob_partialSum_of_condVar_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {V : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hV : ∀ n ω, condVarSeq M g n ω ≤ V)
    (hμ : TendstoInMeasure M.seqMeasure
      (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop μLim)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure {ω | ε < |(N : ℝ)⁻¹ * partialSum g N ω - μLim ω|})
      atTop (𝓝 0) :=
  tendsto_prob_gt_of_tendstoInMeasure (tendstoInMeasure_partialSum_of_condVar_bdd M hV hμ) hε

/-- Generalized Weak Law of Large Numbers under almost-everywhere convergence of
$\frac{1}{N}\mu_{S_N}^{(\mathbf{Y})}$ and bounded conditional variances. -/
theorem tendstoInMeasure_partialSum_of_ae_condVar_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {V : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hV : ∀ n ω, condVarSeq M g n ω ≤ V)
    (hμ : ∀ᵐ ω ∂M.seqMeasure,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop (𝓝 (μLim ω))) :
    TendstoInMeasure M.seqMeasure (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * partialSum g N ω) atTop μLim :=
  tendstoInMeasure_partialSum_of_condVar_bdd M hV <|
    tendstoInMeasure_of_tendsto_ae
      (fun N ↦ (((stronglyMeasurable_condMeanSum M g N).mono
        ((tokenFiltration 𝒴).le N)).const_mul _).aestronglyMeasurable) hμ

/-- Tail-probability Generalized Weak Law of Large Numbers under almost-everywhere convergence of
$\frac{1}{N}\mu_{S_N}^{(\mathbf{Y})}$ and bounded conditional variances. -/
theorem tendsto_prob_partialSum_of_ae_condVar_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {V : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hV : ∀ n ω, condVarSeq M g n ω ≤ V)
    (hμ : ∀ᵐ ω ∂M.seqMeasure,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop (𝓝 (μLim ω)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure {ω | ε < |(N : ℝ)⁻¹ * partialSum g N ω - μLim ω|})
      atTop (𝓝 0) :=
  tendsto_prob_gt_of_tendstoInMeasure
    (tendstoInMeasure_partialSum_of_ae_condVar_bdd M hV hμ) hε

/-- Generalized Weak Law of Large Numbers (convergence-in-measure form) for uniformly bounded
prefix processes `|g n y| ≤ G`. -/
theorem tendstoInMeasure_partialSum_of_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {G : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hG : ∀ n (y : Fin (n + 1) → 𝒴), |g n y| ≤ G)
    (hμ : TendstoInMeasure M.seqMeasure
      (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop μLim) :
    TendstoInMeasure M.seqMeasure (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * partialSum g N ω) atTop μLim :=
  tendstoInMeasure_partialSum_of_condVar_bdd M
    (fun n ω ↦ condVarSeq_le_sq_of_bdd M (hG n) ω) hμ

/-- Generalized Weak Law of Large Numbers (tail-probability form) for uniformly bounded prefix
processes `|g n y| ≤ G`. -/
theorem tendsto_prob_partialSum_of_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {G : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hG : ∀ n (y : Fin (n + 1) → 𝒴), |g n y| ≤ G)
    (hμ : TendstoInMeasure M.seqMeasure
      (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop μLim)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure {ω | ε < |(N : ℝ)⁻¹ * partialSum g N ω - μLim ω|})
      atTop (𝓝 0) :=
  tendsto_prob_partialSum_of_condVar_bdd M
    (fun n ω ↦ condVarSeq_le_sq_of_bdd M (hG n) ω) hμ hε

/-- Generalized Weak Law of Large Numbers under almost-everywhere convergence of
$\frac{1}{N}\mu_{S_N}^{(\mathbf{Y})}$ for uniformly bounded prefix processes `|g n y| ≤ G`. -/
theorem tendstoInMeasure_partialSum_of_ae_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {G : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hG : ∀ n (y : Fin (n + 1) → 𝒴), |g n y| ≤ G)
    (hμ : ∀ᵐ ω ∂M.seqMeasure,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop (𝓝 (μLim ω))) :
    TendstoInMeasure M.seqMeasure (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * partialSum g N ω) atTop μLim :=
  tendstoInMeasure_partialSum_of_ae_condVar_bdd M
    (fun n ω ↦ condVarSeq_le_sq_of_bdd M (hG n) ω) hμ

/-- Tail-probability Generalized Weak Law of Large Numbers under almost-everywhere convergence of
$\frac{1}{N}\mu_{S_N}^{(\mathbf{Y})}$ for uniformly bounded prefix processes `|g n y| ≤ G`. -/
theorem tendsto_prob_partialSum_of_ae_bdd (M : SequentialModel 𝒴)
    {g : (n : ℕ) → (Fin (n + 1) → 𝒴) → ℝ} {G : ℝ} {μLim : (ℕ → 𝒴) → ℝ}
    (hG : ∀ n (y : Fin (n + 1) → 𝒴), |g n y| ≤ G)
    (hμ : ∀ᵐ ω ∂M.seqMeasure,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * condMeanSum M g N ω) atTop (𝓝 (μLim ω)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ M.seqMeasure {ω | ε < |(N : ℝ)⁻¹ * partialSum g N ω - μLim ω|})
      atTop (𝓝 0) :=
  tendsto_prob_partialSum_of_ae_condVar_bdd M
    (fun n ω ↦ condVarSeq_le_sq_of_bdd M (hG n) ω) hμ hε

end MartingaleAndVariance

end Papers.arxiv_2405_13798

end
