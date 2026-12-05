module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Bayes' capacity
   as a measure for reconstruction attacks in federated learning", arXiv:2406.13569 (v1),
   https://arxiv.org/abs/2406.13569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Renyi.MutualInformation
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Discrete Quantitative Information Flow and Bayes' Capacity

This module formalizes the discrete quantitative information flow (QIF) model for reconstruction
attacks and Bayes' capacity from Biswas et al. (`arXiv:2406.13569v1`), building on
`InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.compKernel`, and
`InformationTheory.sibsonMutualInfo`.

## Main declarations

- `Papers.arxiv_2406_13569.NoZeroCols`,
  `Papers.arxiv_2406_13569.IsDeterministicChannel`,
  `Papers.arxiv_2406_13569.isDeterministicChannel_iff_exists_fun`,
  `Papers.arxiv_2406_13569.surjective_of_eq_ite_of_noZeroCols`,
  `Papers.arxiv_2406_13569.isDeterministicChannel_and_noZeroCols_iff_exists_surjective`,
  `Papers.arxiv_2406_13569.exists_surjective_fun_of_isDeterministicChannel`,
  `Papers.arxiv_2406_13569.isDiscreteMarkovKernel_compKernel`,
  `Papers.arxiv_2406_13569.noZeroCols_compKernel_of_nonneg`,
  `Papers.arxiv_2406_13569.noZeroCols_compKernel`: channel column-nondegeneracy, deterministic
  channel functional characterization, surjectivity under column nondegeneracy, and closure
  under sequential kernel composition.
- `Papers.arxiv_2406_13569.priorVulnerability`,
  `Papers.arxiv_2406_13569.posteriorVulnerability`,
  `Papers.arxiv_2406_13569.multLeakage`,
  `Papers.arxiv_2406_13569.priorVulnerability_nonneg`,
  `Papers.arxiv_2406_13569.posteriorVulnerability_nonneg`,
  `Papers.arxiv_2406_13569.priorVulnerability_le_posteriorVulnerability`: Bayesian attacker prior
  vulnerability, posterior vulnerability, and multiplicative QIF leakage.
- `Papers.arxiv_2406_13569.reconstructionGain`,
  `Papers.arxiv_2406_13569.uniformPrior`,
  `Papers.arxiv_2406_13569.isProbDist_uniformPrior`,
  `Papers.arxiv_2406_13569.discreteBayesCapacity`,
  `Papers.arxiv_2406_13569.one_le_discreteBayesCapacity`,
  `Papers.arxiv_2406_13569.discreteBayesCapacity_le_card_domain`,
  `Papers.arxiv_2406_13569.discreteBayesCapacity_le_card_codomain`,
  `Papers.arxiv_2406_13569.priorVulnerability_uniformPrior_reconstructionGain`,
  `Papers.arxiv_2406_13569.posteriorVulnerability_uniformPrior_reconstructionGain`,
  `Papers.arxiv_2406_13569.multLeakage_uniformPrior_reconstructionGain`: exact reconstruction
  gain, uniform prior, discrete Bayes' capacity, and exact leakage evaluation.
- `Papers.arxiv_2406_13569.discreteBayesCapacity_compKernel_le`,
  `Papers.arxiv_2406_13569.discreteBayesCapacity_compKernel_of_deterministic`,
  `Papers.arxiv_2406_13569.exists_deterministic_zeroCol_compKernel_capacity_lt`,
  `Papers.arxiv_2406_13569.discreteBayesCapacity_compKernel_lt_iff`: data-processing inequality
  for Bayes' capacity, deterministic preprocessing invariance, all-zero column counterexample,
  and mechanism comparison equivalence.
- `Papers.arxiv_2406_13569.posteriorVulnerability_le_discreteBayesCapacity_mul_of_nonneg`,
  `Papers.arxiv_2406_13569.posteriorVulnerability_le_discreteBayesCapacity_mul`,
  `Papers.arxiv_2406_13569.multLeakage_le_discreteBayesCapacity`,
  `Papers.arxiv_2406_13569.discreteBayesCapacity_tightness`: universal upper bound on
  multiplicative QIF leakage over all priors and nonnegative gain functions, with tightness
  witnessed by `(uniformPrior X, reconstructionGain)`.
- `Papers.arxiv_2406_13569.sibsonMutualInfo_top_eq_log_discreteBayesCapacity`: exact bridge
  between Sibson mutual information of order $\infty$ and $\log \mathcal{C}_{\mathrm{Bayes}}(M)$.
- `Papers.arxiv_2406_13569.posteriorMSE`, `Papers.arxiv_2406_13569.mseError`,
  `Papers.arxiv_2406_13569.mseGain`, `Papers.arxiv_2406_13569.boolRandomizedResponse`,
  `Papers.arxiv_2406_13569.isDiscreteMarkovKernel_boolRandomizedResponse`,
  `Papers.arxiv_2406_13569.noZeroCols_boolRandomizedResponse`,
  `Papers.arxiv_2406_13569.discreteBayesCapacity_boolRandomizedResponse`,
  `Papers.arxiv_2406_13569.exists_bool_and_fin3_channel_witnesses`,
  `Papers.arxiv_2406_13569.exists_bool_sibsonMutualInfo_top_witness`,
  `Papers.arxiv_2406_13569.exists_bayesCapacity_lt_and_mseError_lt`,
  `Papers.arxiv_2406_13569.exists_bayesCapacity_lt_and_mseLeakage_gt`: non-vacuity witnesses on
  `Bool` and `Fin 3`, Sibson order-$\infty$ witness, and counterexamples showing that smaller
  Bayes' capacity does not force larger expected reconstruction MSE or smaller MSE-gain leakage.

## Source correspondence

Corresponds to `protectit.tex` (`arXiv:2406.13569v1`):

- Section `\ref{sec:model}` and Appendix `\ref{app:proofs}`: `NoZeroCols`,
  `IsDeterministicChannel`, `isDeterministicChannel_iff_exists_fun`,
  `surjective_of_eq_ite_of_noZeroCols`, `isDiscreteMarkovKernel_compKernel`,
  `noZeroCols_compKernel`.
- Section `\ref{sec:attacker}`: `priorVulnerability`, `posteriorVulnerability`, `multLeakage`.
- Subsection "Model for the reconstruction attack"
  and Lemma `\label{lem:det}`: `reconstructionGain`, `uniformPrior`, `isProbDist_uniformPrior`,
  `discreteBayesCapacity`, `priorVulnerability_uniformPrior_reconstructionGain`,
  `posteriorVulnerability_uniformPrior_reconstructionGain`,
  `multLeakage_uniformPrior_reconstructionGain`, `discreteBayesCapacity_compKernel_le`,
  `discreteBayesCapacity_compKernel_of_deterministic`,
  `exists_deterministic_zeroCol_compKernel_capacity_lt`.
- Section `\ref{sec:bayes}` (`\label{eqn:bayes_capacity}`, mechanism comparison, and universal
  leakage bound): `discreteBayesCapacity_compKernel_lt_iff`,
  `posteriorVulnerability_le_discreteBayesCapacity_mul`, `multLeakage_le_discreteBayesCapacity`,
  `discreteBayesCapacity_tightness`.
- Section `\ref{s1827}` (Sibson mutual information of order $\infty$ bridge):
  `sibsonMutualInfo_top_eq_log_discreteBayesCapacity`.
- Section "Discussion and Conclusion" (Bayes' capacity vs. MSE): `posteriorMSE`, `mseError`,
  `mseGain`, `exists_bayesCapacity_lt_and_mseError_lt`,
  `exists_bayesCapacity_lt_and_mseLeakage_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_13569

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Private lattice and finite-evaluation helpers -/

section PrivateHelpers

private lemma sup'_const_mul {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    s.sup' hs (fun a ↦ c * f a) = c * s.sup' hs f := by
  refine le_antisymm
    (Finset.sup'_le hs _ fun a ha ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f ha) hc) ?_
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hmax]
  exact Finset.le_sup' (fun a ↦ c * f a) ha₀

private lemma sup'_mul_const {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.sup' hs (fun a ↦ f a * c) = s.sup' hs f * c := by
  simp_rw [mul_comm _ c]
  exact sup'_const_mul s hs hc f

private lemma compProd_singleton_eq {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [SFinite μ] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsSFiniteKernel κ] (x : X) (y : Y) :
    (μ ⊗ₘ κ) {(x, y)} = μ {x} * κ x {y} := by
  cases nonempty_fintype X
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [mul_comm]

private lemma measure_le_of_singleton_prod_le {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ν₁ ν₂ : Measure (X × Y)} (h : ∀ x y, ν₁ {(x, y)} ≤ ν₂ {(x, y)}) :
    ν₁ ≤ ν₂ := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  rw [Measure.le_iff]
  intro E _
  have hE : E = ((Finset.univ.filter (· ∈ E) : Finset (X × Y)) : Set (X × Y)) := by
    ext p; simp
  rw [hE, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ h x y

private lemma bool_sup'_eq (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f true) (f false) := by
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty f fun b _ ↦ by
      cases b <;> [exact le_max_right _ _; exact le_max_left _ _])
    (max_le (Finset.le_sup' f (Finset.mem_univ true))
      (Finset.le_sup' f (Finset.mem_univ false)))

private lemma fin3_sup'_eq (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) := by
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0))
      (max_le (Finset.le_sup' f (Finset.mem_univ 1))
        (Finset.le_sup' f (Finset.mem_univ 2))))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

private lemma fin3_inf'_eq (f : Fin 3 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (min (f 1) (f 2)) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0))
      (le_min (Finset.inf'_le f (Finset.mem_univ 1))
        (Finset.inf'_le f (Finset.mem_univ 2))))
    (Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

end PrivateHelpers

/-! ### Channels, column nondegeneracy, determinism, and composition -/

section Channels

/-- A channel matrix $C : X \to Y \to \mathbb{R}$ has no all-zero columns if every column
$y \in Y$ admits at least one input $x \in X$ with $C(x, y) > 0$. -/
def NoZeroCols {X Y : Type*} (C : X → Y → ℝ) : Prop :=
  ∀ y : Y, ∃ x : X, 0 < C x y

/-- Definitional unfolding of `NoZeroCols`. -/
lemma noZeroCols_def {X Y : Type*} (C : X → Y → ℝ) :
    NoZeroCols C = ∀ y : Y, ∃ x : X, 0 < C x y := rfl

/-- Pointwise characterization of `NoZeroCols`. -/
@[simp, grind =]
lemma noZeroCols_iff {X Y : Type*} (C : X → Y → ℝ) :
    NoZeroCols C ↔ ∀ y : Y, ∃ x : X, 0 < C x y := Iff.rfl

/-- A discrete channel $C : X \to Y \to \mathbb{R}$ is deterministic if every input $x \in X$
places probability $1$ on some output $y \in Y$. -/
def IsDeterministicChannel {X Y : Type*} (C : X → Y → ℝ) : Prop :=
  ∀ x : X, ∃ y : Y, C x y = 1

/-- Definitional unfolding of `IsDeterministicChannel`. -/
lemma isDeterministicChannel_def {X Y : Type*} (C : X → Y → ℝ) :
    IsDeterministicChannel C = ∀ x : X, ∃ y : Y, C x y = 1 := rfl

/-- Pointwise characterization of `IsDeterministicChannel`. -/
@[simp, grind =]
lemma isDeterministicChannel_iff {X Y : Type*} (C : X → Y → ℝ) :
    IsDeterministicChannel C ↔ ∀ x : X, ∃ y : Y, C x y = 1 := Iff.rfl

/-- A discrete Markov kernel $C : X \to Y \to \mathbb{R}$ is deterministic if and only if
there exists a function $f : X \to Y$ such that $C(x, y) = \mathbf{1}_{y = f(x)}$ for all
$x \in X$ and $y \in Y$. -/
theorem isDeterministicChannel_iff_exists_fun {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {C : X → Y → ℝ} (hC : IsDiscreteMarkovKernel C) :
    IsDeterministicChannel C ↔ ∃ f : X → Y, ∀ x y, C x y = if y = f x then 1 else 0 := by
  refine ⟨fun hdet ↦ ?_, fun ⟨f, hf⟩ x ↦ ⟨f x, by simp [hf]⟩⟩
  choose f hf using hdet
  refine ⟨f, fun x y ↦ ?_⟩
  by_cases hy : y = f x
  · subst hy; simp [hf x]
  · simp only [hy, ↓reduceIte]
    have hsum_le : C x (f x) + C x y ≤ ∑ z : Y, C x z := by
      have hpair : ∑ z ∈ ({f x, y} : Finset Y), C x z = C x (f x) + C x y :=
        Finset.sum_pair (Ne.symm hy)
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun z _ _ ↦ hC.nonneg x z
    rw [hf x, hC.sum_eq_one x] at hsum_le
    exact le_antisymm (by linarith) (hC.nonneg x y)

/-- If $C(x, y) = \mathbf{1}_{y = f(x)}$ has no all-zero columns, then $f : X \to Y$ is
surjective. -/
theorem surjective_of_eq_ite_of_noZeroCols {X Y : Type*} [DecidableEq Y] {C : X → Y → ℝ}
    (hC_nz : NoZeroCols C) (f : X → Y)
    (hC_eq : ∀ x y, C x y = if y = f x then 1 else 0) :
    Function.Surjective f := by
  intro y
  obtain ⟨x, hx⟩ := hC_nz y
  rw [hC_eq] at hx
  split_ifs at hx with hy
  · exact ⟨x, hy.symm⟩
  · exact absurd hx (lt_irrefl 0)

/-- A discrete Markov kernel $C : X \to Y \to \mathbb{R}$ is deterministic with no all-zero
columns if and only if it is induced by a surjective function $f : X \to Y$. -/
theorem isDeterministicChannel_and_noZeroCols_iff_exists_surjective {X Y : Type*}
    [Fintype Y] [DecidableEq Y] {C : X → Y → ℝ} (hC : IsDiscreteMarkovKernel C) :
    IsDeterministicChannel C ∧ NoZeroCols C ↔
      ∃ f : X → Y, Function.Surjective f ∧ ∀ x y, C x y = if y = f x then 1 else 0 := by
  refine ⟨fun ⟨hdet, hnz⟩ ↦ ?_, fun ⟨f, hsurj, hf⟩ ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := (isDeterministicChannel_iff_exists_fun hC).1 hdet
    exact ⟨f, surjective_of_eq_ite_of_noZeroCols hnz f hf, hf⟩
  · exact (isDeterministicChannel_iff_exists_fun hC).2 ⟨f, hf⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, by simp [hf]⟩

/-- Every deterministic discrete Markov kernel with no all-zero columns is induced by a
surjective function $f : X \to Y$. -/
theorem exists_surjective_fun_of_isDeterministicChannel {X Y : Type*}
    [Fintype Y] [DecidableEq Y] {C : X → Y → ℝ}
    (hC : IsDiscreteMarkovKernel C) (hC_nz : NoZeroCols C)
    (hC_det : IsDeterministicChannel C) :
    ∃ f : X → Y, Function.Surjective f ∧ ∀ x y, C x y = if y = f x then 1 else 0 :=
  (isDeterministicChannel_and_noZeroCols_iff_exists_surjective hC).1 ⟨hC_det, hC_nz⟩

/-- Sequential composition of discrete Markov kernels is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_compKernel {X Y Z : Type*} [Fintype Y] [Fintype Z]
    {C : X → Y → ℝ} {D : Y → Z → ℝ}
    (hC : IsDiscreteMarkovKernel C) (hD : IsDiscreteMarkovKernel D) :
    IsDiscreteMarkovKernel (compKernel C D) :=
  hC.compKernel hD

/-- Sequential composition of entrywise nonnegative kernels with no all-zero columns has no
all-zero columns. -/
theorem noZeroCols_compKernel_of_nonneg {X Y Z : Type*} [Fintype Y]
    {C : X → Y → ℝ} {D : Y → Z → ℝ}
    (hC : ∀ x y, 0 ≤ C x y) (hC_nz : NoZeroCols C)
    (hD : ∀ y z, 0 ≤ D y z) (hD_nz : NoZeroCols D) :
    NoZeroCols (compKernel C D) := by
  intro z
  obtain ⟨y, hy⟩ := hD_nz z
  obtain ⟨x, hx⟩ := hC_nz y
  refine ⟨x, ?_⟩
  rw [compKernel_apply]
  exact (mul_pos hx hy).trans_le
    (Finset.single_le_sum (fun y' _ ↦ mul_nonneg (hC x y') (hD y' z)) (Finset.mem_univ y))

/-- Sequential composition of discrete Markov kernels with no all-zero columns has no all-zero
columns. -/
theorem noZeroCols_compKernel {X Y Z : Type*} [Fintype Y] [Fintype Z]
    {C : X → Y → ℝ} {D : Y → Z → ℝ}
    (hC : IsDiscreteMarkovKernel C) (hC_nz : NoZeroCols C)
    (hD : IsDiscreteMarkovKernel D) (hD_nz : NoZeroCols D) :
    NoZeroCols (compKernel C D) :=
  noZeroCols_compKernel_of_nonneg hC.nonneg hC_nz hD.nonneg hD_nz

end Channels

/-! ### Bayesian attacker, prior/posterior vulnerability, and multiplicative leakage -/

section BayesianAttacker

/-- Prior vulnerability $V_g(\pi) = \max_{w \in W} \sum_{x \in X} \pi(x) g(w, x)$ of a Bayesian
attacker equipped with prior $\pi$ and gain function $g$. -/
def priorVulnerability {X W : Type*} [Fintype X] [Fintype W] [Nonempty W]
    (π : X → ℝ) (g : W → X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ x : X, π x * g w x

/-- Definitional unfolding of `priorVulnerability`. -/
lemma priorVulnerability_def {X W : Type*} [Fintype X] [Fintype W] [Nonempty W]
    (π : X → ℝ) (g : W → X → ℝ) :
    priorVulnerability π g =
      Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ x : X, π x * g w x := rfl

/-- Evaluation formula for `priorVulnerability`. -/
@[grind =]
lemma priorVulnerability_apply {X W : Type*} [Fintype X] [Fintype W] [Nonempty W]
    (π : X → ℝ) (g : W → X → ℝ) :
    priorVulnerability π g =
      Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ x : X, π x * g w x := rfl

/-- Prior vulnerability under the zero prior vanishes. -/
@[simp, grind =]
lemma priorVulnerability_zero_prior {X W : Type*} [Fintype X] [Fintype W] [Nonempty W]
    (g : W → X → ℝ) :
    priorVulnerability (fun _ : X ↦ (0 : ℝ)) g = 0 := by
  simp [priorVulnerability_apply]

/-- Prior vulnerability under the zero gain function vanishes. -/
@[simp, grind =]
lemma priorVulnerability_zero_gain {X W : Type*} [Fintype X] [Fintype W] [Nonempty W]
    (π : X → ℝ) :
    priorVulnerability π (fun (_ : W) (_ : X) ↦ (0 : ℝ)) = 0 := by
  simp [priorVulnerability_apply]

/-- Prior vulnerability is nonnegative whenever $\pi$ and $g$ are pointwise nonnegative. -/
lemma priorVulnerability_nonneg {X W : Type*} [Fintype X] [Fintype W] [Nonempty W]
    {π : X → ℝ} {g : W → X → ℝ} (hπ : ∀ x, 0 ≤ π x) (hg : ∀ w x, 0 ≤ g w x) :
    0 ≤ priorVulnerability π g := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rw [priorVulnerability_apply]
  exact (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (hg w₀ x)).trans
    (Finset.le_sup' (fun w ↦ ∑ x : X, π x * g w x) (Finset.mem_univ w₀))

/-- Posterior vulnerability
$V_g(\pi, M) = \sum_{y \in Y} \max_{w \in W} \sum_{x \in X} \pi(x) M(x, y) g(w, x)$
of a Bayesian attacker observing channel $M$ under prior $\pi$ and gain function $g$. -/
def posteriorVulnerability {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (π : X → ℝ) (M : X → Y → ℝ) (g : W → X → ℝ) : ℝ :=
  ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ x : X, π x * M x y * g w x

/-- Definitional unfolding of `posteriorVulnerability`. -/
lemma posteriorVulnerability_def {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (π : X → ℝ) (M : X → Y → ℝ) (g : W → X → ℝ) :
    posteriorVulnerability π M g =
      ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ x : X, π x * M x y * g w x := rfl

/-- Evaluation formula for `posteriorVulnerability`. -/
@[grind =]
lemma posteriorVulnerability_apply {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (π : X → ℝ) (M : X → Y → ℝ) (g : W → X → ℝ) :
    posteriorVulnerability π M g =
      ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun w ↦ ∑ x : X, π x * M x y * g w x := rfl

/-- Posterior vulnerability under the zero channel vanishes. -/
@[simp, grind =]
lemma posteriorVulnerability_zero_channel {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W] (π : X → ℝ) (g : W → X → ℝ) :
    posteriorVulnerability π (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) g = 0 := by
  simp [posteriorVulnerability_apply]

/-- Posterior vulnerability under the zero gain function vanishes. -/
@[simp, grind =]
lemma posteriorVulnerability_zero_gain {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W] (π : X → ℝ) (M : X → Y → ℝ) :
    posteriorVulnerability π M (fun (_ : W) (_ : X) ↦ (0 : ℝ)) = 0 := by
  simp [posteriorVulnerability_apply]

/-- Posterior vulnerability is nonnegative whenever $\pi$, $M$, and $g$ are pointwise
nonnegative. -/
lemma posteriorVulnerability_nonneg {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    {π : X → ℝ} {M : X → Y → ℝ} {g : W → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hM : ∀ x y, 0 ≤ M x y) (hg : ∀ w x, 0 ≤ g w x) :
    0 ≤ posteriorVulnerability π M g := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rw [posteriorVulnerability_apply]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  exact (Finset.sum_nonneg fun x _ ↦ mul_nonneg (mul_nonneg (hπ x) (hM x y)) (hg w₀ x)).trans
    (Finset.le_sup' (fun w ↦ ∑ x : X, π x * M x y * g w x) (Finset.mem_univ w₀))

/-- Observing a discrete Markov kernel never decreases expected Bayesian vulnerability:
$V_g(\pi) \le V_g(\pi, M)$. -/
theorem priorVulnerability_le_posteriorVulnerability {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (π : X → ℝ) {M : X → Y → ℝ} (g : W → X → ℝ) (hM : IsDiscreteMarkovKernel M) :
    priorVulnerability π g ≤ posteriorVulnerability π M g := by
  rw [priorVulnerability_apply, posteriorVulnerability_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
  have hsum : ∑ x : X, π x * g w x = ∑ y : Y, ∑ x : X, π x * M x y * g w x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul : ∑ y : Y, π x * M x y * g w x = (π x * g w x) * ∑ y : Y, M x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hmul, hM.sum_eq_one x, mul_one]
  rw [hsum]
  exact Finset.sum_le_sum fun y _ ↦
    Finset.le_sup' (fun w' ↦ ∑ x : X, π x * M x y * g w' x) (Finset.mem_univ w)

/-- Multiplicative QIF leakage $\mathcal{L}_g(\pi, M) = V_g(\pi, M) / V_g(\pi)$ of channel $M$
under prior $\pi$ and gain function $g$. -/
noncomputable def multLeakage {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (π : X → ℝ) (M : X → Y → ℝ) (g : W → X → ℝ) : ℝ :=
  posteriorVulnerability π M g / priorVulnerability π g

/-- Definitional unfolding of `multLeakage`. -/
lemma multLeakage_def {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (π : X → ℝ) (M : X → Y → ℝ) (g : W → X → ℝ) :
    multLeakage π M g = posteriorVulnerability π M g / priorVulnerability π g := rfl

/-- Evaluation formula for `multLeakage`. -/
@[grind =]
lemma multLeakage_apply {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (π : X → ℝ) (M : X → Y → ℝ) (g : W → X → ℝ) :
    multLeakage π M g = posteriorVulnerability π M g / priorVulnerability π g := rfl

/-- Multiplicative leakage under the zero channel vanishes. -/
@[simp, grind =]
lemma multLeakage_zero_channel {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W] (π : X → ℝ) (g : W → X → ℝ) :
    multLeakage π (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) g = 0 := by
  simp [multLeakage_apply]

/-- Multiplicative leakage under the zero gain function vanishes. -/
@[simp, grind =]
lemma multLeakage_zero_gain {X Y W : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W] (π : X → ℝ) (M : X → Y → ℝ) :
    multLeakage π M (fun (_ : W) (_ : X) ↦ (0 : ℝ)) = 0 := by
  simp [multLeakage_apply]

end BayesianAttacker

/-! ### Exact reconstruction attack and discrete Bayes' capacity -/

section ExactReconstructionAndBayesCapacity

/-- Exact reconstruction gain function $g(w, x) = \mathbf{1}_{x = w}$ assigning $1$ when the
attacker's guess $w$ equals the secret $x$ and $0$ otherwise. -/
def reconstructionGain {X : Type*} [DecidableEq X] (w x : X) : ℝ :=
  if x = w then 1 else 0

/-- Definitional unfolding of `reconstructionGain`. -/
lemma reconstructionGain_def {X : Type*} [DecidableEq X] :
    reconstructionGain (X := X) = fun w x ↦ if x = w then 1 else 0 := rfl

/-- Pointwise evaluation of `reconstructionGain`. -/
@[simp, grind =]
lemma reconstructionGain_apply {X : Type*} [DecidableEq X] (w x : X) :
    reconstructionGain w x = if x = w then 1 else 0 := rfl

/-- Nonnegativity of `reconstructionGain`. -/
lemma reconstructionGain_nonneg {X : Type*} [DecidableEq X] (w x : X) :
    0 ≤ reconstructionGain w x := by
  rw [reconstructionGain_apply]
  split_ifs <;> norm_num

/-- Uniform prior distribution $\upsilon(x) = |X|^{-1}$ on a finite space $X$. -/
noncomputable def uniformPrior (X : Type*) [Fintype X] (_ : X) : ℝ :=
  (Fintype.card X : ℝ)⁻¹

/-- Definitional unfolding of `uniformPrior`. -/
lemma uniformPrior_def (X : Type*) [Fintype X] :
    uniformPrior X = fun _ : X ↦ (Fintype.card X : ℝ)⁻¹ := rfl

/-- Pointwise evaluation of `uniformPrior`. -/
@[simp, grind =]
lemma uniformPrior_apply (X : Type*) [Fintype X] (x : X) :
    uniformPrior X x = (Fintype.card X : ℝ)⁻¹ := rfl

/-- On any finite nonempty space $X$, `uniformPrior X` is a valid probability distribution. -/
theorem isProbDist_uniformPrior (X : Type*) [Fintype X] [Nonempty X] :
    IsProbDist (uniformPrior X) := by
  rw [isProbDist_iff]
  exact ⟨fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _), by simp⟩

/-- Discrete Bayes' capacity
$\mathcal{C}_{\mathrm{Bayes}}(M) = \sum_{y \in Y} \max_{x \in X} M(x, y)$
of a channel $M : X \to Y \to \mathbb{R}$. -/
def discreteBayesCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (M : X → Y → ℝ) : ℝ :=
  ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x ↦ M x y

/-- Definitional unfolding of `discreteBayesCapacity`. -/
lemma discreteBayesCapacity_def {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (M : X → Y → ℝ) :
    discreteBayesCapacity M =
      ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x ↦ M x y := rfl

/-- Evaluation formula for `discreteBayesCapacity`. -/
@[grind =]
lemma discreteBayesCapacity_apply {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (M : X → Y → ℝ) :
    discreteBayesCapacity M =
      ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty fun x ↦ M x y := rfl

/-- Discrete Bayes' capacity of the zero channel vanishes. -/
@[simp, grind =]
lemma discreteBayesCapacity_zero (X Y : Type*) [Fintype X] [Nonempty X] [Fintype Y] :
    discreteBayesCapacity (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) = 0 := by
  simp [discreteBayesCapacity_apply]

/-- Discrete Bayes' capacity of the identity channel on $X$ equals $|X|$. -/
@[simp, grind =]
lemma discreteBayesCapacity_idKernel (X : Type*) [Fintype X] [Nonempty X] :
    discreteBayesCapacity (idKernel : X → X → ℝ) = Fintype.card X := by
  classical
  rw [discreteBayesCapacity_apply]
  have hcol : ∀ y : X, (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ idKernel x y) = 1 := by
    intro y
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by
        rw [idKernel_eq_ite]; split_ifs <;> norm_num)
      ((idKernel_self y).symm.le.trans (Finset.le_sup' (fun x : X ↦ idKernel x y)
        (Finset.mem_univ y)))
  simp [hcol]

/-- Discrete Bayes' capacity is nonnegative for any entrywise nonnegative kernel. -/
lemma discreteBayesCapacity_nonneg {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {M : X → Y → ℝ} (hM : ∀ x y, 0 ≤ M x y) :
    0 ≤ discreteBayesCapacity M := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [discreteBayesCapacity_apply]
  exact Finset.sum_nonneg fun y _ ↦
    (hM x₀ y).trans (Finset.le_sup' (fun x : X ↦ M x y) (Finset.mem_univ x₀))

/-- Every discrete Markov kernel on a nonempty finite domain has Bayes' capacity at least $1$. -/
theorem one_le_discreteBayesCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M) :
    1 ≤ discreteBayesCapacity M := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [discreteBayesCapacity_apply, ← hM.sum_eq_one x₀]
  exact Finset.sum_le_sum fun y _ ↦
    Finset.le_sup' (fun x : X ↦ M x y) (Finset.mem_univ x₀)

/-- Discrete Bayes' capacity of a discrete Markov kernel $M : X \to Y \to \mathbb{R}$ is at most
the domain cardinality $|X|$. -/
theorem discreteBayesCapacity_le_card_domain {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M) :
    discreteBayesCapacity M ≤ Fintype.card X := by
  rw [discreteBayesCapacity_apply]
  calc
    ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ M x y)
        ≤ ∑ y : Y, ∑ x : X, M x y :=
          Finset.sum_le_sum fun y _ ↦ Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦
            Finset.single_le_sum (fun x' _ ↦ hM.nonneg x' y) (Finset.mem_univ x)
    _ = ∑ x : X, ∑ y : Y, M x y := Finset.sum_comm
    _ = Fintype.card X := by simp [hM.sum_eq_one]

/-- Discrete Bayes' capacity of a discrete Markov kernel $M : X \to Y \to \mathbb{R}$ is at most
the codomain cardinality $|Y|$. -/
theorem discreteBayesCapacity_le_card_codomain {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M) :
    discreteBayesCapacity M ≤ Fintype.card Y := by
  rw [discreteBayesCapacity_apply]
  calc
    ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ M x y)
        ≤ ∑ _ : Y, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ ↦
            Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ hM.le_one x y
    _ = Fintype.card Y := by simp

/-- Prior vulnerability of the uniform prior under exact reconstruction equals $|X|^{-1}$. -/
@[simp, grind =]
theorem priorVulnerability_uniformPrior_reconstructionGain
    (X : Type*) [Fintype X] [Nonempty X] [DecidableEq X] :
    priorVulnerability (uniformPrior X) reconstructionGain = (Fintype.card X : ℝ)⁻¹ := by
  rw [priorVulnerability_apply]
  simp

/-- Posterior vulnerability of the uniform prior under exact reconstruction equals
$|X|^{-1} \mathcal{C}_{\mathrm{Bayes}}(M)$. -/
@[simp, grind =]
theorem posteriorVulnerability_uniformPrior_reconstructionGain
    {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (M : X → Y → ℝ) :
    posteriorVulnerability (uniformPrior X) M reconstructionGain =
      (Fintype.card X : ℝ)⁻¹ * discreteBayesCapacity M := by
  rw [posteriorVulnerability_apply, discreteBayesCapacity_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ w : X,
      (∑ x : X, uniformPrior X x * M x y * reconstructionGain w x) =
        (Fintype.card X : ℝ)⁻¹ * M w y := by
    intro w
    simp [uniformPrior_apply, reconstructionGain_apply]
  simp_rw [hterm]
  exact sup'_const_mul Finset.univ Finset.univ_nonempty
    (inv_nonneg.2 (Nat.cast_nonneg _)) (fun w : X ↦ M w y)

/-- Multiplicative leakage of the uniform prior under exact reconstruction equals discrete
Bayes' capacity: $\mathcal{L}_g(\upsilon, M) = \mathcal{C}_{\mathrm{Bayes}}(M)$. -/
@[simp, grind =]
theorem multLeakage_uniformPrior_reconstructionGain
    {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (M : X → Y → ℝ) :
    multLeakage (uniformPrior X) M reconstructionGain = discreteBayesCapacity M := by
  rw [multLeakage_apply, posteriorVulnerability_uniformPrior_reconstructionGain,
    priorVulnerability_uniformPrior_reconstructionGain]
  have hinv : (Fintype.card X : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact mul_div_cancel_left₀ (discreteBayesCapacity M) hinv

end ExactReconstructionAndBayesCapacity

/-! ### Data-processing inequality and deterministic preprocessing invariance -/

section DataProcessingAndLemma21

/-- **Data-processing inequality for discrete Bayes' capacity**: pre-processing a channel $D$ by
a discrete Markov kernel $C$ satisfies
$\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) \le \mathcal{C}_{\mathrm{Bayes}}(D)$. -/
theorem discreteBayesCapacity_compKernel_le {X Y Z : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {C : X → Y → ℝ} (hC : IsDiscreteMarkovKernel C) (D : Y → Z → ℝ) :
    discreteBayesCapacity (compKernel C D) ≤ discreteBayesCapacity D := by
  rw [discreteBayesCapacity_apply, discreteBayesCapacity_apply]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  rw [compKernel_apply]
  set m : ℝ := Finset.univ.sup' Finset.univ_nonempty fun y : Y ↦ D y z
  calc
    ∑ y : Y, C x y * D y z ≤ ∑ y : Y, C x y * m :=
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y' : Y ↦ D y' z) (Finset.mem_univ y))
          (hC.nonneg x y)
    _ = (∑ y : Y, C x y) * m := (Finset.sum_mul Finset.univ (C x) m).symm
    _ = m := by rw [hC.sum_eq_one x, one_mul]

/-- **Deterministic preprocessing invariance of discrete Bayes' capacity**: if $C$ is a
deterministic channel with no all-zero columns and $D$ is a discrete Markov kernel, then
$\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) = \mathcal{C}_{\mathrm{Bayes}}(D)$. -/
theorem discreteBayesCapacity_compKernel_of_deterministic {X Y Z : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {C : X → Y → ℝ} {D : Y → Z → ℝ}
    (hC : IsDiscreteMarkovKernel C) (hC_nz : NoZeroCols C)
    (hC_det : IsDeterministicChannel C) (hD : IsDiscreteMarkovKernel D) :
    discreteBayesCapacity (compKernel C D) = discreteBayesCapacity D := by
  classical
  refine le_antisymm (discreteBayesCapacity_compKernel_le hC D) ?_
  obtain ⟨f, hsurj, hC_eq⟩ := exists_surjective_fun_of_isDeterministicChannel hC hC_nz hC_det
  rw [discreteBayesCapacity_apply, discreteBayesCapacity_apply]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  have hle : D (f x) z ≤ compKernel C D x z := by
    rw [compKernel_apply]
    have hterm : D (f x) z = C x (f x) * D (f x) z := by simp [hC_eq]
    rw [hterm]
    exact Finset.single_le_sum
      (fun y' _ ↦ mul_nonneg (hC.nonneg x y') (hD.nonneg y' z)) (Finset.mem_univ (f x))
  exact hle.trans (Finset.le_sup' (fun x' : X ↦ compKernel C D x' z) (Finset.mem_univ x))

/-- Sharpness witness for `NoZeroCols`: when $C$ is deterministic on `Bool` but has an
all-zero column, strict inequality
$\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) < \mathcal{C}_{\mathrm{Bayes}}(D)$ can occur. -/
theorem exists_deterministic_zeroCol_compKernel_capacity_lt :
    ∃ (C D : Bool → Bool → ℝ),
      IsDiscreteMarkovKernel C ∧ IsDeterministicChannel C ∧ ¬ NoZeroCols C ∧
        IsDiscreteMarkovKernel D ∧ NoZeroCols D ∧
        discreteBayesCapacity (compKernel C D) < discreteBayesCapacity D := by
  let C : Bool → Bool → ℝ := fun _ y ↦ if y = true then 1 else 0
  let D : Bool → Bool → ℝ := idKernel
  have hC : IsDiscreteMarkovKernel C := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp [C]; split_ifs <;> norm_num
    · simp [C]
  have hC_det : IsDeterministicChannel C := fun _ ↦ ⟨true, by simp [C]⟩
  have hC_nz : ¬ NoZeroCols C := by
    intro hnz
    obtain ⟨x, hx⟩ := hnz false
    simp [C] at hx
  have hD : IsDiscreteMarkovKernel D := isDiscreteMarkovKernel_idKernel
  have hD_nz : NoZeroCols D := fun y ↦ ⟨y, by simp [D]⟩
  have hcap_D : discreteBayesCapacity D = 2 := by
    simp [D]
  have hcap_CD : discreteBayesCapacity (compKernel C D) = 1 := by
    have hcomp : compKernel C D = C := compKernel_idKernel C
    rw [hcomp, discreteBayesCapacity_apply, Fintype.sum_bool, bool_sup'_eq, bool_sup'_eq]
    simp [C]
  refine ⟨C, D, hC, hC_det, hC_nz, hD, hD_nz, ?_⟩
  linarith

/-- **Mechanism comparison equivalence**: when $C$ is a deterministic channel with no all-zero
columns and $D, D'$ are discrete Markov kernels, comparing Bayes' capacities after preprocessing
by $C$ is equivalent to comparing $D$ and $D'$ directly:
$\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) < \mathcal{C}_{\mathrm{Bayes}}(C \cdot D') \iff
\mathcal{C}_{\mathrm{Bayes}}(D) < \mathcal{C}_{\mathrm{Bayes}}(D')$. -/
theorem discreteBayesCapacity_compKernel_lt_iff {X Y Z Z' : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Fintype Z']
    {C : X → Y → ℝ} {D : Y → Z → ℝ} {D' : Y → Z' → ℝ}
    (hC : IsDiscreteMarkovKernel C) (hC_nz : NoZeroCols C) (hC_det : IsDeterministicChannel C)
    (hD : IsDiscreteMarkovKernel D) (hD' : IsDiscreteMarkovKernel D') :
    discreteBayesCapacity (compKernel C D) < discreteBayesCapacity (compKernel C D') ↔
      discreteBayesCapacity D < discreteBayesCapacity D' := by
  rw [discreteBayesCapacity_compKernel_of_deterministic hC hC_nz hC_det hD,
    discreteBayesCapacity_compKernel_of_deterministic hC hC_nz hC_det hD']

end DataProcessingAndLemma21

/-! ### Universal QIF upper bound and tightness -/

section UniversalLeakageBound

/-- Universal posterior vulnerability bound for entrywise nonnegative priors, channels, and
gain functions: $V_g(\pi, M) \le \mathcal{C}_{\mathrm{Bayes}}(M) V_g(\pi)$. -/
theorem posteriorVulnerability_le_discreteBayesCapacity_mul_of_nonneg
    {X Y W : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype W] [Nonempty W]
    {π : X → ℝ} {M : X → Y → ℝ} {g : W → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hM : ∀ x y, 0 ≤ M x y) (hg : ∀ w x, 0 ≤ g w x) :
    posteriorVulnerability π M g ≤ discreteBayesCapacity M * priorVulnerability π g := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [posteriorVulnerability_apply, discreteBayesCapacity_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  set m : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ M x y
  have hm_nn : 0 ≤ m :=
    (hM x₀ y).trans (Finset.le_sup' (fun x : X ↦ M x y) (Finset.mem_univ x₀))
  refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
  calc
    ∑ x : X, π x * M x y * g w x
        = ∑ x : X, (π x * g w x) * M x y :=
          Finset.sum_congr rfl fun x _ ↦ by ring
    _ ≤ ∑ x : X, (π x * g w x) * m :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x' : X ↦ M x' y) (Finset.mem_univ x))
              (mul_nonneg (hπ x) (hg w x))
    _ = (∑ x : X, π x * g w x) * m :=
          (Finset.sum_mul Finset.univ (fun x ↦ π x * g w x) m).symm
    _ ≤ priorVulnerability π g * m :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun w' : W ↦ ∑ x : X, π x * g w' x) (Finset.mem_univ w)) hm_nn
    _ = m * priorVulnerability π g := mul_comm _ _

/-- **Universal QIF posterior vulnerability upper bound**: for any prior distribution $\pi$,
discrete Markov kernel $M$, and nonnegative gain function $g$,
$V_g(\pi, M) \le \mathcal{C}_{\mathrm{Bayes}}(M) V_g(\pi)$. -/
theorem posteriorVulnerability_le_discreteBayesCapacity_mul
    {X Y W : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype W] [Nonempty W]
    {π : X → ℝ} {M : X → Y → ℝ} {g : W → X → ℝ}
    (hπ : IsProbDist π) (hM : IsDiscreteMarkovKernel M) (hg : ∀ w x, 0 ≤ g w x) :
    posteriorVulnerability π M g ≤ discreteBayesCapacity M * priorVulnerability π g :=
  posteriorVulnerability_le_discreteBayesCapacity_mul_of_nonneg hπ.nonneg hM.nonneg hg

/-- **Universal QIF multiplicative leakage upper bound**: for any prior distribution $\pi$,
discrete Markov kernel $M$, and nonnegative gain function $g$ with positive prior vulnerability
$V_g(\pi) > 0$, $\mathcal{L}_g(\pi, M) \le \mathcal{C}_{\mathrm{Bayes}}(M)$. -/
theorem multLeakage_le_discreteBayesCapacity
    {X Y W : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype W] [Nonempty W]
    {π : X → ℝ} {M : X → Y → ℝ} {g : W → X → ℝ}
    (hπ : IsProbDist π) (hM : IsDiscreteMarkovKernel M) (hg : ∀ w x, 0 ≤ g w x)
    (hpos : 0 < priorVulnerability π g) :
    multLeakage π M g ≤ discreteBayesCapacity M := by
  rw [multLeakage_apply, div_le_iff₀ hpos]
  exact posteriorVulnerability_le_discreteBayesCapacity_mul hπ hM hg

/-- **Tightness of the Bayes' capacity leakage bound**: for any finite nonempty secret space $X$,
the uniform prior `uniformPrior X` and exact reconstruction gain `reconstructionGain` achieve
equality $\mathcal{L}_g(\upsilon, M) = \mathcal{C}_{\mathrm{Bayes}}(M)$. -/
theorem discreteBayesCapacity_tightness
    (X : Type*) [Fintype X] [Nonempty X] [DecidableEq X]
    {Y : Type*} [Fintype Y] (M : X → Y → ℝ) :
    IsProbDist (uniformPrior X) ∧
      (∀ w x : X, 0 ≤ reconstructionGain w x) ∧
      0 < priorVulnerability (uniformPrior X) reconstructionGain ∧
      multLeakage (uniformPrior X) M reconstructionGain = discreteBayesCapacity M := by
  refine ⟨isProbDist_uniformPrior X, reconstructionGain_nonneg, ?_,
    multLeakage_uniformPrior_reconstructionGain M⟩
  rw [priorVulnerability_uniformPrior_reconstructionGain]
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

end UniversalLeakageBound

/-! ### Sibson mutual information of order infinity bridge -/

section SibsonBridge

/-- **Sibson mutual information of order $\infty$ equals log Bayes' capacity**: for finite
nonempty measurable singleton spaces $X, Y$, a full-support probability measure $\mu$ on $X$,
a discrete Markov kernel $M : X \to Y \to \mathbb{R}$, and a Markov kernel
$\kappa : \mathrm{Kernel}\,X\,Y$ matching $M$,
$I_\infty(\mu, \kappa) = \log \mathcal{C}_{\mathrm{Bayes}}(M)$. -/
theorem sibsonMutualInfo_top_eq_log_discreteBayesCapacity {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : ∀ x : X, μ {x} ≠ 0)
    (M : X → Y → ℝ) (hM : IsDiscreteMarkovKernel M)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (M x y)) :
    InformationTheory.sibsonMutualInfo ⊤ μ κ =
      ENNReal.ofReal (Real.log (discreteBayesCapacity M)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let colMax : Y → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ M x y
  have hcolMax_nn : ∀ y : Y, 0 ≤ colMax y := fun y ↦
    (hM.nonneg x₀ y).trans (Finset.le_sup' (fun x : X ↦ M x y) (Finset.mem_univ x₀))
  let C : ℝ := discreteBayesCapacity M
  have hC_ge1 : 1 ≤ C := one_le_discreteBayesCapacity hM
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC_ge1
  let qstar : Y → ℝ := fun y ↦ C⁻¹ * colMax y
  have hqstar : IsProbDist qstar := by
    rw [isProbDist_iff]
    refine ⟨fun y ↦ mul_nonneg (inv_nonneg.2 hC_pos.le) (hcolMax_nn y), ?_⟩
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hC_pos.ne'
  let Qstar : Measure Y := hqstar.toPMF.toMeasure
  have hQstar_prob : IsProbabilityMeasure Qstar := inferInstance
  refine le_antisymm ?_ ?_
  · refine (sibsonMutualInfo_le_of_isProbabilityMeasure ⊤ μ κ Qstar).trans ?_
    rw [renyiDiv_top, maxDiv_le_ofReal_iff hlogC_nn, Real.exp_log hC_pos]
    refine measure_le_of_singleton_prod_le fun x y ↦ ?_
    rw [compProd_singleton_eq, hκ x y, _root_.smul_apply, smul_eq_mul,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      hqstar.toMeasure_toPMF_singleton]
    have hrhs : ENNReal.ofReal C * (μ {x} * ENNReal.ofReal (qstar y)) =
        μ {x} * ENNReal.ofReal (colMax y) := by
      dsimp [qstar]
      rw [mul_left_comm, ← ENNReal.ofReal_mul hC_pos.le,
        mul_inv_cancel_left₀ hC_pos.ne']
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun x' : X ↦ M x' y) (Finset.mem_univ x)))
      zero_le
  · rw [sibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ_prob : IsProbabilityMeasure Q := hQ
    dsimp only
    rw [renyiDiv_top]
    by_cases htop : maxDiv (μ ⊗ₘ κ) (μ.prod Q) = ∞
    · rw [htop]; exact le_top
    · set c : ℝ := (maxDiv (μ ⊗ₘ κ) (μ.prod Q)).toReal
      have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
      have hmax_eq : maxDiv (μ ⊗ₘ κ) (μ.prod Q) = ENNReal.ofReal c :=
        (ENNReal.ofReal_toReal htop).symm
      have hdom : μ ⊗ₘ κ ≤ ENNReal.ofReal (Real.exp c) • μ.prod Q :=
        (maxDiv_le_ofReal_iff hc_nn).1 hmax_eq.le
      have hcol_le : ∀ y : Y, colMax y ≤ Real.exp c * Q.real {y} := fun y ↦ by
        refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
        have hsing := hdom {(x, y)}
        rw [compProd_singleton_eq, hκ x y, _root_.smul_apply, smul_eq_mul,
          ← Set.singleton_prod_singleton, Measure.prod_prod,
          show ENNReal.ofReal (Real.exp c) * (μ {x} * Q {y}) =
            μ {x} * (ENNReal.ofReal (Real.exp c) * Q {y}) by ring] at hsing
        have hle_enn : ENNReal.ofReal (M x y) ≤ ENNReal.ofReal (Real.exp c) * Q {y} := by
          have hmul := mul_le_mul_of_nonneg_left hsing (zero_le : (0 : ℝ≥0∞) ≤ (μ {x})⁻¹)
          rwa [← mul_assoc, ENNReal.inv_mul_cancel (hμ x) (measure_ne_top μ {x}), one_mul,
            ← mul_assoc, ENNReal.inv_mul_cancel (hμ x) (measure_ne_top μ {x}), one_mul]
            at hmul
        have hQy_eq : Q {y} = ENNReal.ofReal (Q.real {y}) :=
          (ENNReal.ofReal_toReal (measure_ne_top Q {y})).symm
        rw [hQy_eq, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos c).le measureReal_nonneg)]
          at hle_enn
        exact hle_enn
      have hC_le : C ≤ Real.exp c := by
        calc
          C = ∑ y : Y, colMax y := rfl
          _ ≤ ∑ y : Y, Real.exp c * Q.real {y} := Finset.sum_le_sum fun y _ ↦ hcol_le y
          _ = Real.exp c * ∑ y : Y, Q.real {y} := (Finset.mul_sum Finset.univ _ _).symm
          _ = Real.exp c := by rw [sum_probReal_singleton Q, mul_one]
      have hlog_le : Real.log C ≤ c := by
        simpa [Real.log_exp] using Real.log_le_log hC_pos hC_le
      exact hmax_eq ▸ ENNReal.ofReal_le_ofReal hlog_le

end SibsonBridge

/-! ### Expected MSE, non-vacuity witnesses, and MSE comparison counterexamples -/

section MSEAndWitnesses

/-- Expected posterior mean-squared reconstruction error
$\sum_{y \in Y} \min_{w \in W} \sum_{x \in X} \pi(x) M(x, y) (\phi_W(w) - \phi_X(x))^2$
of channel $M$ under prior $\pi$ and real embeddings $\phi_W, \phi_X$. -/
def posteriorMSE {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (embedW : W → ℝ) (embedX : X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) : ℝ :=
  ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun w ↦
    ∑ x : X, π x * M x y * (embedW w - embedX x) ^ 2

/-- Definitional unfolding of `posteriorMSE`. -/
lemma posteriorMSE_def {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (embedW : W → ℝ) (embedX : X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    posteriorMSE embedW embedX π M =
      ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun w ↦
        ∑ x : X, π x * M x y * (embedW w - embedX x) ^ 2 := rfl

/-- Evaluation formula for `posteriorMSE`. -/
@[grind =]
lemma posteriorMSE_apply {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (embedW : W → ℝ) (embedX : X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    posteriorMSE embedW embedX π M =
      ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun w ↦
        ∑ x : X, π x * M x y * (embedW w - embedX x) ^ 2 := rfl

/-- Posterior MSE under the zero channel vanishes. -/
@[simp, grind =]
lemma posteriorMSE_zero_channel {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [Nonempty W]
    (embedW : W → ℝ) (embedX : X → ℝ) (π : X → ℝ) :
    posteriorMSE embedW embedX π (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) = 0 := by
  simp [posteriorMSE_apply]

/-- Expected mean-squared reconstruction error
$\sum_{y \in Y} \min_{w \in X} \sum_{x \in X} \pi(x) M(x, y) (\phi(w) - \phi(x))^2$
when the adversary selects a Bayes-optimal secret guess $w \in X$ under real coordinate map
$\phi : X \to \mathbb{R}$. -/
def mseError {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (embed : X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) : ℝ :=
  posteriorMSE embed embed π M

/-- Definitional unfolding of `mseError`. -/
lemma mseError_def {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (embed : X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    mseError embed π M = posteriorMSE embed embed π M := rfl

/-- Evaluation formula for `mseError`. -/
@[grind =]
lemma mseError_apply {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (embed : X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    mseError embed π M =
      ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun w ↦
        ∑ x : X, π x * M x y * (embed w - embed x) ^ 2 := rfl

/-- Expected reconstruction MSE under the zero channel vanishes. -/
@[simp, grind =]
lemma mseError_zero_channel {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (embed : X → ℝ) (π : X → ℝ) :
    mseError embed π (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) = 0 := by
  simp [mseError_apply]

/-- Bounded mean-squared error gain function $g(w, x) = B - (\phi(w) - \phi(x))^2$ with
baseline bound $B \in \mathbb{R}$ and real coordinate map $\phi : X \to \mathbb{R}$. -/
def mseGain {X : Type*} (B : ℝ) (embed : X → ℝ) (w x : X) : ℝ :=
  B - (embed w - embed x) ^ 2

/-- Definitional unfolding of `mseGain`. -/
lemma mseGain_def {X : Type*} (B : ℝ) (embed : X → ℝ) :
    mseGain B embed = fun w x ↦ B - (embed w - embed x) ^ 2 := rfl

/-- Pointwise evaluation of `mseGain`. -/
@[simp, grind =]
lemma mseGain_apply {X : Type*} (B : ℝ) (embed : X → ℝ) (w x : X) :
    mseGain B embed w x = B - (embed w - embed x) ^ 2 := rfl

/-- Binary randomized response channel on `Bool` retaining the input bit with probability $p$ and
flipping it with probability $1 - p$. -/
def boolRandomizedResponse (p : ℝ) (x y : Bool) : ℝ :=
  if x = y then p else 1 - p

/-- Definitional unfolding of `boolRandomizedResponse`. -/
lemma boolRandomizedResponse_def (p : ℝ) :
    boolRandomizedResponse p = fun x y ↦ if x = y then p else 1 - p := rfl

/-- Pointwise evaluation of `boolRandomizedResponse`. -/
@[simp, grind =]
lemma boolRandomizedResponse_apply (p : ℝ) (x y : Bool) :
    boolRandomizedResponse p x y = if x = y then p else 1 - p := rfl

/-- Binary randomized response with parameter $p \in [0, 1]$ is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_boolRandomizedResponse {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDiscreteMarkovKernel (boolRandomizedResponse p) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x <;> cases y <;> simp <;> linarith
  · cases x <;> simp

/-- Binary randomized response with positive retention probability $p > 0$ has no all-zero
columns. -/
theorem noZeroCols_boolRandomizedResponse {p : ℝ} (hp0 : 0 < p) :
    NoZeroCols (boolRandomizedResponse p) := by
  intro y
  exact ⟨y, by simp [hp0]⟩

/-- Discrete Bayes' capacity of binary randomized response with $p \ge 1/2$ equals $2p$. -/
theorem discreteBayesCapacity_boolRandomizedResponse {p : ℝ} (hp : 1 / 2 ≤ p) :
    discreteBayesCapacity (boolRandomizedResponse p) = 2 * p := by
  rw [discreteBayesCapacity_apply, Fintype.sum_bool, bool_sup'_eq, bool_sup'_eq]
  simp only [boolRandomizedResponse_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  rw [max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

/-- Concrete non-vacuity witness on `Bool` and `Fin 3`: a noisy randomized response channel
$D$ on `Bool` (with $\mathcal{C}_{\mathrm{Bayes}}(D) = 3/2$) and a non-injective surjective
deterministic channel $C : \mathrm{Fin}\,3 \to \mathrm{Bool}$ such that
$\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) = \mathcal{C}_{\mathrm{Bayes}}(D) = 3/2$. -/
theorem exists_bool_and_fin3_channel_witnesses :
    ∃ (C : Fin 3 → Bool → ℝ) (D : Bool → Bool → ℝ),
      IsDiscreteMarkovKernel C ∧ NoZeroCols C ∧ IsDeterministicChannel C ∧
      IsDiscreteMarkovKernel D ∧ NoZeroCols D ∧ ¬ IsDeterministicChannel D ∧
      discreteBayesCapacity D = 3 / 2 ∧
      discreteBayesCapacity (compKernel C D) = 3 / 2 := by
  let f : Fin 3 → Bool := fun x ↦ decide (x.val < 2)
  let C : Fin 3 → Bool → ℝ := fun x y ↦ if y = f x then 1 else 0
  let D : Bool → Bool → ℝ := boolRandomizedResponse (3 / 4)
  have hC : IsDiscreteMarkovKernel C := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp [C]; split_ifs <;> norm_num
    · simp [C]
  have hC_det : IsDeterministicChannel C := fun x ↦ ⟨f x, by simp [C]⟩
  have hC_nz : NoZeroCols C := by
    intro y
    cases y
    · exact ⟨⟨2, by decide⟩, by simp [C, f]⟩
    · exact ⟨⟨0, by decide⟩, by simp [C, f]⟩
  have hD : IsDiscreteMarkovKernel D :=
    isDiscreteMarkovKernel_boolRandomizedResponse (by norm_num) (by norm_num)
  have hD_nz : NoZeroCols D := noZeroCols_boolRandomizedResponse (by norm_num)
  have hD_not_det : ¬ IsDeterministicChannel D := by
    rintro hdet
    obtain ⟨y, hy⟩ := hdet true
    cases y
    · simp [D] at hy
    · simp [D] at hy
      norm_num at hy
  have hcap_D : discreteBayesCapacity D = 3 / 2 := by
    rw [discreteBayesCapacity_boolRandomizedResponse (p := 3 / 4) (by norm_num)]
    norm_num
  have hcap_CD : discreteBayesCapacity (compKernel C D) = 3 / 2 := by
    rw [discreteBayesCapacity_compKernel_of_deterministic hC hC_nz hC_det hD, hcap_D]
  exact ⟨C, D, hC, hC_nz, hC_det, hD, hD_nz, hD_not_det, hcap_D, hcap_CD⟩

/-- Concrete `Bool` witness for the Sibson mutual information bridge: under the uniform input
measure $\mu$ on `Bool` and the identity Markov kernel,
$I_\infty(\mu, \mathrm{id}) = \log 2$. -/
theorem exists_bool_sibsonMutualInfo_top_witness :
    ∃ (μ : Measure Bool) (M : Bool → Bool → ℝ),
      IsProbabilityMeasure μ ∧ (∀ b : Bool, μ {b} ≠ 0) ∧
      IsDiscreteMarkovKernel M ∧
      (∀ x y : Bool,
        (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel Bool Bool) x {y} =
          ENNReal.ofReal (M x y)) ∧
      InformationTheory.sibsonMutualInfo ⊤ μ
        (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel Bool Bool) =
        ENNReal.ofReal (Real.log 2) := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμ_sing : ∀ b : Bool, μ {b} = 2⁻¹ := fun b ↦ by cases b <;> simp [μ]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hμ_supp : ∀ b : Bool, μ {b} ≠ 0 := fun b ↦ by rw [hμ_sing b]; simp
  have hM : IsDiscreteMarkovKernel (idKernel : Bool → Bool → ℝ) :=
    isDiscreteMarkovKernel_idKernel
  have hκ : ∀ x y : Bool,
      (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel Bool Bool) x {y} =
        ENNReal.ofReal (idKernel x y) := by
    intro x y
    rw [ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' x (measurableSet_singleton y),
      idKernel_eq_ite]
    by_cases hy : y = x
    · subst hy; simp
    · simp [Ne.symm hy]
  have hbridge :=
    sibsonMutualInfo_top_eq_log_discreteBayesCapacity μ hμ_supp idKernel hM
      ProbabilityTheory.Kernel.id hκ
  have hcap : discreteBayesCapacity (idKernel : Bool → Bool → ℝ) = 2 := by simp
  rw [hcap] at hbridge
  exact ⟨μ, idKernel, hμ_prob, hμ_supp, hM, hκ, hbridge⟩

private noncomputable def mseCounterexampleM1 (i j : Fin 3) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => 1
  | 2, 1 => 1 / 2
  | 2, 2 => 1 / 2
  | _, _ => 0

private noncomputable def mseCounterexampleM2 (i j : Fin 3) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 3 / 4
  | 0, 1 => 1 / 4
  | 1, 2 => 1
  | 2, 0 => 1 / 4
  | 2, 1 => 3 / 4
  | _, _ => 0

private lemma isDiscreteMarkovKernel_mseCounterexampleM1 :
    IsDiscreteMarkovKernel mseCounterexampleM1 := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;>
      · dsimp [mseCounterexampleM1]
        norm_num
  · fin_cases x <;>
      · rw [Fin.sum_univ_three]
        simp only [mseCounterexampleM1, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num

private lemma noZeroCols_mseCounterexampleM1 : NoZeroCols mseCounterexampleM1 := by
  intro y
  fin_cases y
  · exact ⟨0, by simp [mseCounterexampleM1]⟩
  · exact ⟨2, by simp [mseCounterexampleM1]⟩
  · exact ⟨2, by simp [mseCounterexampleM1]⟩

private lemma isDiscreteMarkovKernel_mseCounterexampleM2 :
    IsDiscreteMarkovKernel mseCounterexampleM2 := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;>
      · dsimp [mseCounterexampleM2]
        norm_num
  · fin_cases x <;>
      · rw [Fin.sum_univ_three]
        simp only [mseCounterexampleM2, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num

private lemma noZeroCols_mseCounterexampleM2 : NoZeroCols mseCounterexampleM2 := by
  intro y
  fin_cases y
  · exact ⟨0, by simp [mseCounterexampleM2]⟩
  · exact ⟨2, by simp [mseCounterexampleM2]⟩
  · exact ⟨1, by simp [mseCounterexampleM2]⟩

private lemma discreteBayesCapacity_mseCounterexampleM1 :
    discreteBayesCapacity mseCounterexampleM1 = 2 := by
  rw [discreteBayesCapacity_apply, Fin.sum_univ_three]
  simp_rw [fin3_sup'_eq]
  simp only [mseCounterexampleM1, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma discreteBayesCapacity_mseCounterexampleM2 :
    discreteBayesCapacity mseCounterexampleM2 = 5 / 2 := by
  rw [discreteBayesCapacity_apply, Fin.sum_univ_three]
  simp_rw [fin3_sup'_eq]
  simp only [mseCounterexampleM2, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma mseError_mseCounterexampleM1 :
    mseError (fun x : Fin 3 ↦ (x : ℝ)) (uniformPrior (Fin 3)) mseCounterexampleM1 = 1 / 3 := by
  rw [mseError_apply, Fin.sum_univ_three]
  simp_rw [fin3_inf'_eq, Fin.sum_univ_three]
  simp only [uniformPrior_apply, mseCounterexampleM1, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

private lemma mseError_mseCounterexampleM2 :
    mseError (fun x : Fin 3 ↦ (x : ℝ)) (uniformPrior (Fin 3)) mseCounterexampleM2 = 2 / 3 := by
  rw [mseError_apply, Fin.sum_univ_three]
  simp_rw [fin3_inf'_eq, Fin.sum_univ_three]
  simp only [uniformPrior_apply, mseCounterexampleM2, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- **Non-monotonicity of Bayes' capacity with respect to expected reconstruction MSE**: there
exist channels $M_1, M_2$ on $\mathrm{Fin}\,3$ (with no all-zero columns) such that
$\mathcal{C}_{\mathrm{Bayes}}(M_1) < \mathcal{C}_{\mathrm{Bayes}}(M_2)$ while $M_1$ incurs
strictly smaller expected reconstruction MSE than $M_2$ under the uniform prior. -/
theorem exists_bayesCapacity_lt_and_mseError_lt :
    ∃ (M₁ M₂ : Fin 3 → Fin 3 → ℝ),
      IsDiscreteMarkovKernel M₁ ∧ NoZeroCols M₁ ∧
      IsDiscreteMarkovKernel M₂ ∧ NoZeroCols M₂ ∧
      discreteBayesCapacity M₁ < discreteBayesCapacity M₂ ∧
      mseError (fun x : Fin 3 ↦ (x : ℝ)) (uniformPrior (Fin 3)) M₁ <
        mseError (fun x : Fin 3 ↦ (x : ℝ)) (uniformPrior (Fin 3)) M₂ := by
  refine ⟨mseCounterexampleM1, mseCounterexampleM2,
    isDiscreteMarkovKernel_mseCounterexampleM1, noZeroCols_mseCounterexampleM1,
    isDiscreteMarkovKernel_mseCounterexampleM2, noZeroCols_mseCounterexampleM2, ?_, ?_⟩
  · rw [discreteBayesCapacity_mseCounterexampleM1, discreteBayesCapacity_mseCounterexampleM2]
    norm_num
  · rw [mseError_mseCounterexampleM1, mseError_mseCounterexampleM2]
    norm_num

/-- **Non-monotonicity of Bayes' capacity with respect to MSE-gain multiplicative leakage**:
there exist channels $M_1, M_2$ on $\mathrm{Fin}\,3$ (with no all-zero columns) such that
$\mathcal{C}_{\mathrm{Bayes}}(M_1) < \mathcal{C}_{\mathrm{Bayes}}(M_2)$ while
$\mathcal{L}_{g_{\mathrm{MSE}}}(\upsilon, M_2) <
  \mathcal{L}_{g_{\mathrm{MSE}}}(\upsilon, M_1)$. -/
theorem exists_bayesCapacity_lt_and_mseLeakage_gt :
    ∃ (M₁ M₂ : Fin 3 → Fin 3 → ℝ),
      IsDiscreteMarkovKernel M₁ ∧ NoZeroCols M₁ ∧
      IsDiscreteMarkovKernel M₂ ∧ NoZeroCols M₂ ∧
      (∀ w x : Fin 3, 0 ≤ mseGain 4 (fun z : Fin 3 ↦ (z : ℝ)) w x) ∧
      discreteBayesCapacity M₁ < discreteBayesCapacity M₂ ∧
      multLeakage (uniformPrior (Fin 3)) M₂ (mseGain 4 fun z : Fin 3 ↦ (z : ℝ)) <
        multLeakage (uniformPrior (Fin 3)) M₁ (mseGain 4 fun z : Fin 3 ↦ (z : ℝ)) := by
  let embed : Fin 3 → ℝ := fun z ↦ (z : ℝ)
  let g : Fin 3 → Fin 3 → ℝ := mseGain 4 embed
  have hg_nn : ∀ w x : Fin 3, 0 ≤ g w x := by
    intro w x
    fin_cases w <;> fin_cases x <;>
      · dsimp [g, embed]
        norm_num
  have hprior : priorVulnerability (uniformPrior (Fin 3)) g = 10 / 3 := by
    rw [priorVulnerability_apply, fin3_sup'_eq]
    simp_rw [Fin.sum_univ_three]
    simp only [g, embed, uniformPrior_apply, mseGain_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hpost1 : posteriorVulnerability (uniformPrior (Fin 3)) mseCounterexampleM1 g = 11 / 3 := by
    rw [posteriorVulnerability_apply, Fin.sum_univ_three]
    simp_rw [fin3_sup'_eq, Fin.sum_univ_three]
    simp only [g, embed, uniformPrior_apply, mseCounterexampleM1, mseGain_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hpost2 : posteriorVulnerability (uniformPrior (Fin 3)) mseCounterexampleM2 g = 10 / 3 := by
    rw [posteriorVulnerability_apply, Fin.sum_univ_three]
    simp_rw [fin3_sup'_eq, Fin.sum_univ_three]
    simp only [g, embed, uniformPrior_apply, mseCounterexampleM2, mseGain_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨mseCounterexampleM1, mseCounterexampleM2,
    isDiscreteMarkovKernel_mseCounterexampleM1, noZeroCols_mseCounterexampleM1,
    isDiscreteMarkovKernel_mseCounterexampleM2, noZeroCols_mseCounterexampleM2,
    hg_nn, ?_, ?_⟩
  · rw [discreteBayesCapacity_mseCounterexampleM1, discreteBayesCapacity_mseCounterexampleM2]
    norm_num
  · change multLeakage (uniformPrior (Fin 3)) mseCounterexampleM2 g <
      multLeakage (uniformPrior (Fin 3)) mseCounterexampleM1 g
    rw [multLeakage_apply, multLeakage_apply, hpost1, hpost2, hprior]
    norm_num

end MSEAndWitnesses

end Papers.arxiv_2406_13569
