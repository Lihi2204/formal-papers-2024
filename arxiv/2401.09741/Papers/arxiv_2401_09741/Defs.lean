module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, Xiaojun Huang, "A note on
   weak mean equicontinuity and strong mean sensitivity", arXiv:2401.09741v1,
   https://arxiv.org/abs/2401.09741. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.OpenMultiplication
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.AverageShadowing.BesicovitchMetric
public import PaperLib.Dynamics.AverageShadowing.JoiningMetric
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Minimal.OpenFactor
public import PaperLib.Dynamics.Topological.GluingOrbit
public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Definitions for Weak Mean Equicontinuity and Strong Mean Sensitivity

This module defines the dynamical invariants, pseudometrics, equicontinuity loci, sensitivity
notions, sensitive tuple sets, density-equicontinuity predicates, and observable-relative
counterparts studied in Zhongxuan Yang and Xiaojun Huang, *"A note on weak mean equicontinuity and
strong mean sensitivity"*, `arXiv:2401.09741v1`.

## Main declarations

* `Papers.arxiv_2401_09741.permDistSum`, `weakMeanStep`, `upperWeakMeanDist`,
  `lowerWeakMeanDist`: permutation-matched orbital sums and the upper/lower weak-mean
  pseudometrics $\overline{F}$ and $\underline{F}$.
* `Papers.arxiv_2401_09741.IsWeaklyMeanAsymptoticPair`, `IsWeaklyMeanProximalPair`,
  `IsStrongMeanProximalPair`: weak-mean asymptotic and weak/strong mean proximal relations and
  cells.
* `Papers.arxiv_2401_09741.IsWeaklyMeanEquicontinuous`, `IsAlmostWeaklyMeanEquicontinuous`,
  `IsWeaklyEquicontinuousInMean`, `IsAlmostWeaklyEquicontinuousInMean`: pointwise, global, and
  almost weak mean equicontinuity predicates together with $\mathscr{E}_\varepsilon$ and
  $\mathscr{E}^*_\varepsilon$.
* `Papers.arxiv_2401_09741.IsStrongMeanSensitive`, `IsStrongSensitiveInMean`: strong mean
  sensitivity and strong sensitivity in the mean.
* `Papers.arxiv_2401_09741.fMeanSensitiveTuples`, `fSensitiveInMeanTuples`,
  `weaklyFSensitiveInMeanTuples`, `densityFSensitiveTuples`: localized $\overline{F}$-sensitive
  tuple sets $MS_{\overline{F}}$, $SM_{\overline{F}}$, $WSM_{\overline{F}}$, and
  $DS_{\overline{F}}$.
* `Papers.arxiv_2401_09741.IsWeaklyDensityTEquicontinuous`, `IsDensityFSensitive`: weak
  density-$t$-equicontinuity and density $\overline{F}$-sensitivity.
* `Papers.arxiv_2401_09741.upperFuncWeakMeanDist`, `IsFuncWeaklyMeanEquicontinuous`,
  `IsFuncStrongMeanSensitive`: observable-relative weak-mean pseudometrics and
  $f$-equicontinuity/$f$-sensitivity predicates.

## Source correspondence

* Section 1–2 (`main.tex`, lines 120–233): standing conventions,
  densities, invariant/ergodic measure supports, generic points, and $\overline{F}, \underline{F}$.
* Section 3 (`main.tex`, lines 235–282): proximal, regionally proximal, weak-mean asymptotic, and
  weak/strong mean proximal relations and factor maps.
* Section 4 (`main.tex`, lines 469–582): $\mathscr{E}, \mathscr{E}^*, \mathscr{E}_\varepsilon,
  \mathscr{E}^*_\varepsilon$, open-at-a-point and semi-open maps.
* Section 5 (`main.tex`, lines 622–725): strong mean sensitivity, strong sensitivity in the mean,
  and level sets $D_\eta, D_\eta(x)$.
* Section 6 (`main.tex`, lines 907–1011): Definitions 6.2, 6.4, 6.6, and 6.9.
* Section 7 (`main.tex`, lines 1236–1294): weak density-$t$-equicontinuity and Definitions 7.3–7.4.
* Section 8 (`main.tex`, lines 1400–1515): $d_f, \underline{d}_f, d_f^n, d_{\widetilde{f}}$ and
  Definitions 8.1, 8.2, and 8.7.
* Section 9 (`main.tex`, lines 1603–1620): classical mean sensitivity, sensitivity in the mean, and
  closed tail sets $F_m$.

## Formalization Notes

None in definitions; note that `funcWeakMeanEquicontinuousSetEps` records the literal $\inf$
formula of Definition 8.7 (`main.tex:1512`), alongside `funcExceedSetEps` for the complement
formulation used in Theorem 8.9 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_09741

open Filter Topology MeasureTheory

/-! ### Section 2: Measure Support, Empirical Limit Measures, and Orbital Sums -/

/-- The support $\mathrm{supp}(X, T) = \overline{\bigcup \{\mathrm{supp}(\mu) : \mu \in M(X, T)\}}$
of a topological dynamical system $(X, T)$, formed over all $T$-invariant Borel probability
measures on $X$. -/
def systemSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X) : Set X :=
  closure (⋃ (μ : Measure X) (_ : MeasurePreserving T μ μ) (_ : IsProbabilityMeasure μ),
    μ.support)

lemma systemSupport_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X) :
    systemSupport T =
      closure (⋃ (μ : Measure X) (_ : MeasurePreserving T μ μ) (_ : IsProbabilityMeasure μ),
        μ.support) := by rfl

/-- The set $M_x$ of weak-* cluster points of the empirical orbit measures of $x$ under $T$. -/
def empiricalLimitMeasures {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | MapClusterPt μ atTop (occupationProbMeasure (fun k ↦ T^[k] x))}

lemma empiricalLimitMeasures_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (T : X → X) (x : X) :
    empiricalLimitMeasures T x =
      {μ : ProbabilityMeasure X |
        MapClusterPt μ atTop (occupationProbMeasure (fun k ↦ T^[k] x))} := by rfl

@[simp]
lemma mem_empiricalLimitMeasures_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : X → X} {x : X} {μ : ProbabilityMeasure X} :
    μ ∈ empiricalLimitMeasures T x ↔
      MapClusterPt μ atTop (occupationProbMeasure (fun k ↦ T^[k] x)) := by rfl

/-- A point $x \in X$ is an observable-generic point of $(X, T)$ if the Cesàro time average
$\lim_{n \to \infty} \frac{1}{n} \sum_{k=1}^n f(T^k x)$ exists for all $f \in C(X, \mathbb{R})$. -/
def IsGenericObsPt {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∀ f : C(X, ℝ), ∃ c : ℝ,
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f (T^[k + 1] x)) / (n : ℝ)) atTop (𝓝 c)

lemma isGenericObsPt_def {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :
    IsGenericObsPt T x = ∀ f : C(X, ℝ), ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f (T^[k + 1] x)) / (n : ℝ)) atTop (𝓝 c) :=
  by rfl

@[simp]
lemma isGenericObsPt_iff {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} :
    IsGenericObsPt T x ↔ ∀ f : C(X, ℝ), ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f (T^[k + 1] x)) / (n : ℝ)) atTop (𝓝 c) :=
  by rfl

/-- Minimum over all permutations $\sigma \in S_n$ of $\sum_{k=0}^{n-1} c(x_k, y_{\sigma(k)})$. -/
noncomputable def permDistSum {X : Type*} (c : X → X → ℝ) {n : ℕ} (x y : Fin n → X) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
    (fun σ ↦ ∑ k : Fin n, c (x k) (y (σ k)))

lemma permDistSum_def {X : Type*} (c : X → X → ℝ) {n : ℕ} (x y : Fin n → X) :
    permDistSum c x y =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty
        (fun σ ↦ ∑ k : Fin n, c (x k) (y (σ k))) := by rfl

/-- Finite-$n$ weak-mean orbital step $\inf_{\sigma \in S_n} \frac{1}{n} \sum_{i=1}^n
d(T^i x, T^{\sigma(i)} y)$. -/
noncomputable def weakMeanStep {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y : X) : ℝ :=
  permDistSum dist (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) / (n : ℝ)

lemma weakMeanStep_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x y : X) :
    weakMeanStep T n x y =
      permDistSum dist (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) /
        (n : ℝ) := by rfl

/-- Zero-indexed finite-$n$ weak-mean orbital step $\inf_{\sigma \in S_n} \frac{1}{n}
\sum_{k=0}^{n-1} d(T^k x, T^{\sigma(k)} y)$ appearing in Lemma 2.1. -/
noncomputable def weakMeanStepZero {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y : X) : ℝ :=
  permDistSum dist (fun k : Fin n ↦ T^[k.1] x) (fun k : Fin n ↦ T^[k.1] y) / (n : ℝ)

lemma weakMeanStepZero_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x y : X) :
    weakMeanStepZero T n x y =
      permDistSum dist (fun k : Fin n ↦ T^[k.1] x) (fun k : Fin n ↦ T^[k.1] y) / (n : ℝ) := by rfl

/-- Upper weak-mean pseudometric $\overline{F}(x, y) = \limsup_{n \to \infty} \inf_{\sigma \in S_n}
\frac{1}{n} \sum_{i=1}^n d(T^i x, T^{\sigma(i)} y)$. -/
noncomputable def upperWeakMeanDist {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : ℝ :=
  limsup (fun n : ℕ ↦ weakMeanStep T n x y) atTop

lemma upperWeakMeanDist_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    upperWeakMeanDist T x y = limsup (fun n : ℕ ↦ weakMeanStep T n x y) atTop := by rfl

/-- Lower weak-mean pseudometric $\underline{F}(x, y) = \liminf_{n \to \infty}
\inf_{\sigma \in S_n} \frac{1}{n} \sum_{i=1}^n d(T^i x, T^{\sigma(i)} y)$. -/
noncomputable def lowerWeakMeanDist {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : ℝ :=
  liminf (fun n : ℕ ↦ weakMeanStep T n x y) atTop

lemma lowerWeakMeanDist_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    lowerWeakMeanDist T x y = liminf (fun n : ℕ ↦ weakMeanStep T n x y) atTop := by rfl

/-- Predicate expressing that the weak-mean limit $F(x, y) = \lim_{n \to \infty}
\text{weakMeanStep}_n(x, y)$ exists and equals $v$. -/
def HasWeakMeanDist {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) (v : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ weakMeanStep T n x y) atTop (𝓝 v)

lemma hasWeakMeanDist_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) (v : ℝ) :
    HasWeakMeanDist T x y v = Tendsto (fun n : ℕ ↦ weakMeanStep T n x y) atTop (𝓝 v) := by rfl

@[simp]
lemma hasWeakMeanDist_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} {v : ℝ} :
    HasWeakMeanDist T x y v ↔ Tendsto (fun n : ℕ ↦ weakMeanStep T n x y) atTop (𝓝 v) := by rfl

/-! ### Section 3: Proximality, and Weak/Strong Mean Asymptotic/Proximal Relations -/

/-- A pair $(x, y) \in X \times X$ is proximal under $T$ if for every $\varepsilon > 0$ there is a
positive integer $n \ge 1$ with $d(T^n x, T^n y) < \varepsilon$. -/
def IsProximalPair {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : Prop :=
  ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ dist (T^[n] x) (T^[n] y) < ε

lemma isProximalPair_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    IsProximalPair T x y = (∀ ε > 0, ∃ n : ℕ, 0 < n ∧ dist (T^[n] x) (T^[n] y) < ε) := by rfl

@[simp]
lemma isProximalPair_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    IsProximalPair T x y ↔ ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ dist (T^[n] x) (T^[n] y) < ε := by rfl

/-- A pair $(x, y) \in X \times X$ is regionally proximal under $T$ if for every $\varepsilon > 0$
there exist $x', y' \in X$ and $n \ge 1$ with $d(x, x') < \varepsilon$, $d(y, y') < \varepsilon$,
and $d(T^n x', T^n y') < \varepsilon$. -/
def IsRegionallyProximalPair {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : Prop :=
  ∀ ε > 0, ∃ x' y' : X, dist x x' < ε ∧ dist y y' < ε ∧
    ∃ n : ℕ, 0 < n ∧ dist (T^[n] x') (T^[n] y') < ε

lemma isRegionallyProximalPair_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    IsRegionallyProximalPair T x y =
      (∀ ε > 0, ∃ x' y' : X, dist x x' < ε ∧ dist y y' < ε ∧
        ∃ n : ℕ, 0 < n ∧ dist (T^[n] x') (T^[n] y') < ε) := by rfl

@[simp]
lemma isRegionallyProximalPair_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    IsRegionallyProximalPair T x y ↔
      ∀ ε > 0, ∃ x' y' : X, dist x x' < ε ∧ dist y y' < ε ∧
        ∃ n : ℕ, 0 < n ∧ dist (T^[n] x') (T^[n] y') < ε := by rfl

/-- A pair $(x, y)$ is weakly mean asymptotic if $\lim_{n \to \infty} \text{weakMeanStep}_n(x, y)
= 0$. -/
def IsWeaklyMeanAsymptoticPair {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : Prop :=
  Tendsto (fun n : ℕ ↦ weakMeanStep T n x y) atTop (nhds 0)

lemma isWeaklyMeanAsymptoticPair_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    IsWeaklyMeanAsymptoticPair T x y =
      Tendsto (fun n : ℕ ↦ weakMeanStep T n x y) atTop (nhds 0) := by rfl

@[simp]
lemma isWeaklyMeanAsymptoticPair_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    IsWeaklyMeanAsymptoticPair T x y ↔
      Tendsto (fun n : ℕ ↦ weakMeanStep T n x y) atTop (nhds 0) := by rfl

/-- Weakly mean asymptotic relation $\mathrm{WMAsym}(T) \subseteq X \times X$. -/
def weakMeanAsymptoticRel {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set (X × X) :=
  {p : X × X | IsWeaklyMeanAsymptoticPair T p.1 p.2}

lemma weakMeanAsymptoticRel_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakMeanAsymptoticRel T = {p : X × X | IsWeaklyMeanAsymptoticPair T p.1 p.2} := by rfl

@[simp]
lemma mem_weakMeanAsymptoticRel_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X × X} :
    p ∈ weakMeanAsymptoticRel T ↔ IsWeaklyMeanAsymptoticPair T p.1 p.2 := by rfl

/-- Weakly mean asymptotic cell $\mathrm{WMAsym}(T, x) = \{y \in X : (x, y) \in
\mathrm{WMAsym}(T)\}$. -/
def weakMeanAsymptoticCell {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Set X :=
  {y : X | IsWeaklyMeanAsymptoticPair T x y}

lemma weakMeanAsymptoticCell_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    weakMeanAsymptoticCell T x = {y : X | IsWeaklyMeanAsymptoticPair T x y} := by rfl

@[simp]
lemma mem_weakMeanAsymptoticCell_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    y ∈ weakMeanAsymptoticCell T x ↔ IsWeaklyMeanAsymptoticPair T x y := by rfl

/-- A pair $(x, y)$ is weakly mean proximal if $\underline{F}(x, y) = 0$. -/
def IsWeaklyMeanProximalPair {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : Prop :=
  lowerWeakMeanDist T x y = 0

lemma isWeaklyMeanProximalPair_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    IsWeaklyMeanProximalPair T x y = (lowerWeakMeanDist T x y = 0) := by rfl

@[simp]
lemma isWeaklyMeanProximalPair_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    IsWeaklyMeanProximalPair T x y ↔ lowerWeakMeanDist T x y = 0 := by rfl

/-- Weakly mean proximal relation $\mathrm{WMProx}(T) \subseteq X \times X$. -/
def weakMeanProximalRel {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set (X × X) :=
  {p : X × X | IsWeaklyMeanProximalPair T p.1 p.2}

lemma weakMeanProximalRel_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakMeanProximalRel T = {p : X × X | IsWeaklyMeanProximalPair T p.1 p.2} := by rfl

@[simp]
lemma mem_weakMeanProximalRel_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X × X} :
    p ∈ weakMeanProximalRel T ↔ IsWeaklyMeanProximalPair T p.1 p.2 := by rfl

/-- Weakly mean proximal cell $\mathrm{WMProx}(T, x) = \{y \in X : (x, y) \in
\mathrm{WMProx}(T)\}$. -/
def weakMeanProximalCell {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Set X :=
  {y : X | IsWeaklyMeanProximalPair T x y}

lemma weakMeanProximalCell_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    weakMeanProximalCell T x = {y : X | IsWeaklyMeanProximalPair T x y} := by rfl

@[simp]
lemma mem_weakMeanProximalCell_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    y ∈ weakMeanProximalCell T x ↔ IsWeaklyMeanProximalPair T x y := by rfl

/-- Finite-$n$ supremum-over-permutations orbital step $\sup_{\sigma \in S_n} \frac{1}{n}
\sum_{i=1}^n d(T^i x, T^{\sigma(i)} y)$. -/
noncomputable def strongMeanStep {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y : X) : ℝ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
    (fun σ ↦ ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))) / (n : ℝ)

lemma strongMeanStep_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x y : X) :
    strongMeanStep T n x y =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
        (fun σ ↦ ∑ i : Fin n, dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))) / (n : ℝ) := by rfl

/-- A pair $(x, y)$ is strong mean proximal if $\liminf_{n \to \infty} \sup_{\sigma \in S_n}
\frac{1}{n} \sum_{i=1}^n d(T^i x, T^{\sigma(i)} y) = 0$. -/
def IsStrongMeanProximalPair {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : Prop :=
  liminf (fun n : ℕ ↦ strongMeanStep T n x y) atTop = 0

lemma isStrongMeanProximalPair_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    IsStrongMeanProximalPair T x y =
      (liminf (fun n : ℕ ↦ strongMeanStep T n x y) atTop = 0) := by rfl

@[simp]
lemma isStrongMeanProximalPair_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    IsStrongMeanProximalPair T x y ↔
      liminf (fun n : ℕ ↦ strongMeanStep T n x y) atTop = 0 := by rfl

/-- Strong mean proximal relation $\mathrm{SMProx}(T) \subseteq X \times X$. -/
def strongMeanProximalRel {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set (X × X) :=
  {p : X × X | IsStrongMeanProximalPair T p.1 p.2}

lemma strongMeanProximalRel_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    strongMeanProximalRel T = {p : X × X | IsStrongMeanProximalPair T p.1 p.2} := by rfl

@[simp]
lemma mem_strongMeanProximalRel_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X × X} :
    p ∈ strongMeanProximalRel T ↔ IsStrongMeanProximalPair T p.1 p.2 := by rfl

/-- Strong mean proximal cell $\mathrm{SMProx}(T, x) = \{y \in X : (x, y) \in
\mathrm{SMProx}(T)\}$. -/
def strongMeanProximalCell {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Set X :=
  {y : X | IsStrongMeanProximalPair T x y}

lemma strongMeanProximalCell_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    strongMeanProximalCell T x = {y : X | IsStrongMeanProximalPair T x y} := by rfl

@[simp]
lemma mem_strongMeanProximalCell_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x y : X} :
    y ∈ strongMeanProximalCell T x ↔ IsStrongMeanProximalPair T x y := by rfl

/-! ### Section 4: Weak Mean Equicontinuity, Almost Weak Mean Equicontinuity, and Openness -/

/-- A point $x \in X$ is weakly mean equicontinuous if for every $\varepsilon > 0$ there exists
$\delta > 0$ such that $\overline{F}(x, y) < \varepsilon$ for all $y \in B(x, \delta)$. -/
def IsWeaklyMeanEquicontinuousPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, upperWeakMeanDist T x y < ε

lemma isWeaklyMeanEquicontinuousPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    IsWeaklyMeanEquicontinuousPt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, upperWeakMeanDist T x y < ε) := by rfl

@[simp]
lemma isWeaklyMeanEquicontinuousPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsWeaklyMeanEquicontinuousPt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, upperWeakMeanDist T x y < ε := by rfl

/-- The set $\mathscr{E}$ of weakly mean equicontinuous points of $(X, T)$. -/
def weakMeanEquicontinuousSet {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set X :=
  {x : X | IsWeaklyMeanEquicontinuousPt T x}

lemma weakMeanEquicontinuousSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakMeanEquicontinuousSet T = {x : X | IsWeaklyMeanEquicontinuousPt T x} := by rfl

@[simp]
lemma mem_weakMeanEquicontinuousSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    x ∈ weakMeanEquicontinuousSet T ↔ IsWeaklyMeanEquicontinuousPt T x := by rfl

/-- The $\varepsilon$-equicontinuity set $\mathscr{E}_\varepsilon = \{x \in X : \exists \delta > 0,
\forall y, z \in B(x, \delta), \overline{F}(y, z) < \varepsilon\}$. -/
def weakMeanEquicontinuousSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) : Set X :=
  {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, upperWeakMeanDist T y z < ε}

lemma weakMeanEquicontinuousSetEps_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) :
    weakMeanEquicontinuousSetEps T ε =
      {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        upperWeakMeanDist T y z < ε} := by rfl

@[simp]
lemma mem_weakMeanEquicontinuousSetEps_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {ε : ℝ}
    {x : X} :
    x ∈ weakMeanEquicontinuousSetEps T ε ↔
      ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, upperWeakMeanDist T y z < ε :=
  by rfl

/-- $(X, T)$ is weakly mean equicontinuous if every point of $X$ is weakly mean equicontinuous. -/
def IsWeaklyMeanEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∀ x : X, IsWeaklyMeanEquicontinuousPt T x

lemma isWeaklyMeanEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsWeaklyMeanEquicontinuous T = ∀ x : X, IsWeaklyMeanEquicontinuousPt T x := by rfl

@[simp]
lemma isWeaklyMeanEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsWeaklyMeanEquicontinuous T ↔ ∀ x : X, IsWeaklyMeanEquicontinuousPt T x := by rfl

/-- $(X, T)$ is almost weakly mean equicontinuous if it is point-transitive (`main.tex:245`)
and admits at least one weakly mean equicontinuous point (`main.tex:482`). -/
def IsAlmostWeaklyMeanEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  Dynamics.IsPointTransitive T ∧ (weakMeanEquicontinuousSet T).Nonempty

lemma isAlmostWeaklyMeanEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsAlmostWeaklyMeanEquicontinuous T =
      (Dynamics.IsPointTransitive T ∧ (weakMeanEquicontinuousSet T).Nonempty) := by rfl

@[simp]
lemma isAlmostWeaklyMeanEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAlmostWeaklyMeanEquicontinuous T ↔
      Dynamics.IsPointTransitive T ∧ (weakMeanEquicontinuousSet T).Nonempty := by rfl

/-- Supremum over all $n \ge 1$ of the finite-$n$ weak-mean step
$\sup_{n \ge 1} \inf_{\sigma \in S_n} \frac{1}{n} \sum_{i=1}^n d(T^i x, T^{\sigma(i)} y)$. -/
noncomputable def supWeakMeanStep {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) : ℝ :=
  ⨆ n : ℕ, weakMeanStep T (n + 1) x y

lemma supWeakMeanStep_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y : X) :
    supWeakMeanStep T x y = ⨆ n : ℕ, weakMeanStep T (n + 1) x y := by rfl

/-- A point $x \in X$ is weakly equicontinuous in the mean if for every $\varepsilon > 0$ there is
$\delta > 0$ such that $\sup_{n \ge 1} \text{weakMeanStep}_n(x, y) < \varepsilon$ for all
$y \in B(x, \delta)$. -/
def IsWeaklyEquicontinuousInMeanPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, supWeakMeanStep T x y < ε

lemma isWeaklyEquicontinuousInMeanPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    IsWeaklyEquicontinuousInMeanPt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, supWeakMeanStep T x y < ε) := by rfl

@[simp]
lemma isWeaklyEquicontinuousInMeanPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsWeaklyEquicontinuousInMeanPt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, supWeakMeanStep T x y < ε := by rfl

/-- The set $\mathscr{E}^*$ of weakly equicontinuous in the mean points of $(X, T)$. -/
def weakEquicontinuousInMeanSet {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set X :=
  {x : X | IsWeaklyEquicontinuousInMeanPt T x}

lemma weakEquicontinuousInMeanSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakEquicontinuousInMeanSet T = {x : X | IsWeaklyEquicontinuousInMeanPt T x} := by rfl

@[simp]
lemma mem_weakEquicontinuousInMeanSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    x ∈ weakEquicontinuousInMeanSet T ↔ IsWeaklyEquicontinuousInMeanPt T x := by rfl

/-- The $\varepsilon$-locus $\mathscr{E}^*_\varepsilon = \{x \in X : \exists \delta > 0,
\forall y, z \in B(x, \delta), \sup_{n \ge 1} \text{weakMeanStep}_n(y, z) < \varepsilon\}$. -/
def weakEquicontinuousInMeanSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) :
    Set X :=
  {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, supWeakMeanStep T y z < ε}

lemma weakEquicontinuousInMeanSetEps_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) :
    weakEquicontinuousInMeanSetEps T ε =
      {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        supWeakMeanStep T y z < ε} := by rfl

@[simp]
lemma mem_weakEquicontinuousInMeanSetEps_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {ε : ℝ} {x : X} :
    x ∈ weakEquicontinuousInMeanSetEps T ε ↔
      ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ, supWeakMeanStep T y z < ε := by rfl

/-- $(X, T)$ is weakly equicontinuous in the mean if every point of $X$ is weakly equicontinuous
in the mean. -/
def IsWeaklyEquicontinuousInMean {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∀ x : X, IsWeaklyEquicontinuousInMeanPt T x

lemma isWeaklyEquicontinuousInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsWeaklyEquicontinuousInMean T = ∀ x : X, IsWeaklyEquicontinuousInMeanPt T x := by rfl

@[simp]
lemma isWeaklyEquicontinuousInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsWeaklyEquicontinuousInMean T ↔ ∀ x : X, IsWeaklyEquicontinuousInMeanPt T x := by rfl

/-- $(X, T)$ is almost weakly equicontinuous in the mean if it is point-transitive
(`main.tex:245`) and admits at least one weakly equicontinuous in the mean point
(`main.tex:482`). -/
def IsAlmostWeaklyEquicontinuousInMean {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  Dynamics.IsPointTransitive T ∧ (weakEquicontinuousInMeanSet T).Nonempty

lemma isAlmostWeaklyEquicontinuousInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsAlmostWeaklyEquicontinuousInMean T =
      (Dynamics.IsPointTransitive T ∧ (weakEquicontinuousInMeanSet T).Nonempty) := by rfl

@[simp]
lemma isAlmostWeaklyEquicontinuousInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAlmostWeaklyEquicontinuousInMean T ↔
      Dynamics.IsPointTransitive T ∧ (weakEquicontinuousInMeanSet T).Nonempty := by rfl

/-- A map $\pi : X \to Y$ is semi-open if the image $\pi(U)$ of every nonempty open subset
$U \subseteq X$ has nonempty interior in $Y$. -/
def IsSemiOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → (interior (π '' U)).Nonempty

lemma isSemiOpenMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) :
    IsSemiOpenMap π = ∀ U : Set X, IsOpen U → U.Nonempty → (interior (π '' U)).Nonempty := by rfl

@[simp]
lemma isSemiOpenMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} :
    IsSemiOpenMap π ↔ ∀ U : Set X, IsOpen U → U.Nonempty → (interior (π '' U)).Nonempty :=
  by rfl

/-! ### Section 5: Strong Mean Sensitivity and Strong Sensitivity in the Mean -/

/-- A point $x \in X$ is strong mean sensitive if there exists $\delta > 0$ such that every ball
$B(x, \varepsilon)$ contains $y$ with $\overline{F}(x, y) > \delta$. -/
def IsStrongMeanSensitivePt {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∃ y ∈ Metric.ball x ε, δ < upperWeakMeanDist T x y

lemma isStrongMeanSensitivePt_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    IsStrongMeanSensitivePt T x =
      (∃ δ > 0, ∀ ε > 0, ∃ y ∈ Metric.ball x ε, δ < upperWeakMeanDist T x y) := by rfl

@[simp]
lemma isStrongMeanSensitivePt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsStrongMeanSensitivePt T x ↔
      ∃ δ > 0, ∀ ε > 0, ∃ y ∈ Metric.ball x ε, δ < upperWeakMeanDist T x y := by rfl

/-- $(X, T)$ is strong mean sensitive if there exists $\delta > 0$ such that for every $x \in X$
and $\varepsilon > 0$ there is $y \in B(x, \varepsilon)$ with $\overline{F}(x, y) > \delta$. -/
def IsStrongMeanSensitive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ δ > 0, ∀ (x : X), ∀ ε > 0, ∃ y ∈ Metric.ball x ε, δ < upperWeakMeanDist T x y

lemma isStrongMeanSensitive_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsStrongMeanSensitive T =
      (∃ δ > 0, ∀ (x : X), ∀ ε > 0, ∃ y ∈ Metric.ball x ε, δ < upperWeakMeanDist T x y) := by rfl

@[simp]
lemma isStrongMeanSensitive_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsStrongMeanSensitive T ↔
      ∃ δ > 0, ∀ (x : X), ∀ ε > 0, ∃ y ∈ Metric.ball x ε, δ < upperWeakMeanDist T x y := by rfl

/-- Level set $D_\eta(x) = \{y \in X : \overline{F}(x, y) \ge \eta\}$ from Proposition 5.1(3). -/
def strongMeanSensitiveCell {X : Type*} [PseudoMetricSpace X] (T : X → X) (η : ℝ) (x : X) :
    Set X :=
  {y : X | η ≤ upperWeakMeanDist T x y}

lemma strongMeanSensitiveCell_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (η : ℝ) (x : X) :
    strongMeanSensitiveCell T η x = {y : X | η ≤ upperWeakMeanDist T x y} := by rfl

@[simp]
lemma mem_strongMeanSensitiveCell_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {η : ℝ}
    {x y : X} :
    y ∈ strongMeanSensitiveCell T η x ↔ η ≤ upperWeakMeanDist T x y := by rfl

/-- Level relation $D_\eta = \{(x, y) \in X \times X : \overline{F}(x, y) \ge \eta\}$ from
Proposition 5.1(4). -/
def strongMeanSensitiveRel {X : Type*} [PseudoMetricSpace X] (T : X → X) (η : ℝ) : Set (X × X) :=
  {p : X × X | η ≤ upperWeakMeanDist T p.1 p.2}

lemma strongMeanSensitiveRel_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (η : ℝ) :
    strongMeanSensitiveRel T η = {p : X × X | η ≤ upperWeakMeanDist T p.1 p.2} := by rfl

@[simp]
lemma mem_strongMeanSensitiveRel_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {η : ℝ}
    {p : X × X} :
    p ∈ strongMeanSensitiveRel T η ↔ η ≤ upperWeakMeanDist T p.1 p.2 := by rfl

/-- A point $x \in X$ is strong sensitive in the mean if there is $\delta > 0$ such that every ball
$B(x, \varepsilon)$ contains $y$ and $n \ge 1$ with $\text{weakMeanStep}_n(x, y) > \delta$. -/
def IsStrongSensitiveInMeanPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∃ (n : ℕ), 1 ≤ n ∧ ∃ y ∈ Metric.ball x ε, δ < weakMeanStep T n x y

lemma isStrongSensitiveInMeanPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    IsStrongSensitiveInMeanPt T x =
      (∃ δ > 0, ∀ ε > 0, ∃ (n : ℕ), 1 ≤ n ∧ ∃ y ∈ Metric.ball x ε, δ < weakMeanStep T n x y) :=
  by rfl

@[simp]
lemma isStrongSensitiveInMeanPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsStrongSensitiveInMeanPt T x ↔
      ∃ δ > 0, ∀ ε > 0, ∃ (n : ℕ), 1 ≤ n ∧ ∃ y ∈ Metric.ball x ε, δ < weakMeanStep T n x y :=
  by rfl

/-- $(X, T)$ is strong sensitive in the mean if there exists $\delta > 0$ such that for every
$x \in X$ and $\varepsilon > 0$ there exist $n \ge 1$ and $y \in B(x, \varepsilon)$ satisfying
$\text{weakMeanStep}_n(x, y) > \delta$. -/
def IsStrongSensitiveInMean {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ δ > 0, ∀ (x : X), ∀ ε > 0, ∃ (n : ℕ), 1 ≤ n ∧ ∃ y ∈ Metric.ball x ε, δ < weakMeanStep T n x y

lemma isStrongSensitiveInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsStrongSensitiveInMean T =
      (∃ δ > 0, ∀ (x : X), ∀ ε > 0,
        ∃ (n : ℕ), 1 ≤ n ∧ ∃ y ∈ Metric.ball x ε, δ < weakMeanStep T n x y) := by rfl

@[simp]
lemma isStrongSensitiveInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsStrongSensitiveInMean T ↔
      ∃ δ > 0, ∀ (x : X), ∀ ε > 0,
        ∃ (n : ℕ), 1 ≤ n ∧ ∃ y ∈ Metric.ball x ε, δ < weakMeanStep T n x y := by rfl

/-! ### Section 6: Permutation Exceedance Counts and $\overline{F}$-Sensitive Tuples -/

/-- Minimum over $\sigma \in S_n$ of $\#\{1 \le i \le n : d(T^i x, T^{\sigma(i)} y) > \eta\}$. -/
noncomputable def permExceedCount {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (η : ℝ)
    (x y : X) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
    (@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
      (Classical.decPred _) Finset.univ).card)

lemma permExceedCount_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (η : ℝ)
    (x y : X) :
    permExceedCount T n η x y =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
        (@Finset.filter (Fin n) (fun i ↦ η < dist (T^[i.1 + 1] x) (T^[(σ i).1 + 1] y))
          (Classical.decPred _) Finset.univ).card) := by rfl

/-- Minimum over $\sigma \in S_n$ of $\#\{1 \le i \le n : T^i y_1 \in U_1 \land
T^{\sigma(i)} y_2 \in U_2\}$. -/
noncomputable def permHitCount {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X) (y₁ y₂ : X) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
    (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁ ∧ T^[(σ i).1 + 1] y₂ ∈ U₂)
      (Classical.decPred _) Finset.univ).card)

lemma permHitCount_def {X : Type*} (T : X → X) (n : ℕ) (U₁ U₂ : Set X) (y₁ y₂ : X) :
    permHitCount T n U₁ U₂ y₁ y₂ =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
        (@Finset.filter (Fin n) (fun i ↦ T^[i.1 + 1] y₁ ∈ U₁ ∧ T^[(σ i).1 + 1] y₂ ∈ U₂)
          (Classical.decPred _) Finset.univ).card) := by rfl

/-- Definition 6.2: $(x_1, x_2) \in X \times X$ is an $\overline{F}$-mean sensitive tuple if
$x_1 \neq x_2$ and for every $\varepsilon > 0$ there is $c > 0$ such that every nonempty open
$U \subseteq X$ contains $y_1, y_2 \in U$ with $\limsup_{n \to \infty} \frac{1}{n}
\text{permHitCount}_n(B(x_1, \varepsilon), B(x_2, \varepsilon), y_1, y_2) > c$. -/
def IsFMeanSensitiveTuple {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₁ x₂ : X) : Prop :=
  x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ y₁ ∈ U, ∃ y₂ ∈ U,
      c < limsup (fun n : ℕ ↦
        (permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (n : ℝ)) atTop

lemma isFMeanSensitiveTuple_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₁ x₂ : X) :
    IsFMeanSensitiveTuple T x₁ x₂ =
      (x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ y₁ ∈ U, ∃ y₂ ∈ U,
          c < limsup (fun n : ℕ ↦
            (permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) /
              (n : ℝ)) atTop) := by rfl

@[simp]
lemma isFMeanSensitiveTuple_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x₁ x₂ : X} :
    IsFMeanSensitiveTuple T x₁ x₂ ↔
      x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ y₁ ∈ U, ∃ y₂ ∈ U,
          c < limsup (fun n : ℕ ↦
            (permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) /
              (n : ℝ)) atTop := by rfl

/-- Set $MS_{\overline{F}}(X, T)$ of $\overline{F}$-mean sensitive tuples. -/
def fMeanSensitiveTuples {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set (X × X) :=
  {p : X × X | IsFMeanSensitiveTuple T p.1 p.2}

lemma fMeanSensitiveTuples_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    fMeanSensitiveTuples T = {p : X × X | IsFMeanSensitiveTuple T p.1 p.2} := by rfl

@[simp]
lemma mem_fMeanSensitiveTuples_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X × X} :
    p ∈ fMeanSensitiveTuples T ↔ IsFMeanSensitiveTuple T p.1 p.2 := by rfl

/-- Definition 6.4: $(x_1, x_2) \in X \times X$ is an $\overline{F}$-sensitive in the mean tuple
if $x_1 \neq x_2$ and for every $\varepsilon > 0$ there is $c > 0$ such that every nonempty open
$U \subseteq X$ admits $m \ge 1$ and $y_1, y_2 \in U$ with
$\frac{1}{m} \text{permHitCount}_m(B(x_1, \varepsilon), B(x_2, \varepsilon), y_1, y_2) > c$. -/
def IsFSensitiveInMeanTuple {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₁ x₂ : X) : Prop :=
  x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ y₁ ∈ U, ∃ y₂ ∈ U,
      c < (permHitCount T m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (m : ℝ)

lemma isFSensitiveInMeanTuple_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₁ x₂ : X) :
    IsFSensitiveInMeanTuple T x₁ x₂ =
      (x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (m : ℕ), 1 ≤ m ∧ ∃ y₁ ∈ U, ∃ y₂ ∈ U,
          c < (permHitCount T m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (m : ℝ)) :=
  by rfl

@[simp]
lemma isFSensitiveInMeanTuple_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x₁ x₂ : X} :
    IsFSensitiveInMeanTuple T x₁ x₂ ↔
      x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (m : ℕ), 1 ≤ m ∧ ∃ y₁ ∈ U, ∃ y₂ ∈ U,
          c < (permHitCount T m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (m : ℝ) :=
  by rfl

/-- Set $SM_{\overline{F}}(X, T)$ of $\overline{F}$-sensitive in the mean tuples. -/
def fSensitiveInMeanTuples {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set (X × X) :=
  {p : X × X | IsFSensitiveInMeanTuple T p.1 p.2}

lemma fSensitiveInMeanTuples_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    fSensitiveInMeanTuples T = {p : X × X | IsFSensitiveInMeanTuple T p.1 p.2} := by rfl

@[simp]
lemma mem_fSensitiveInMeanTuples_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X × X} :
    p ∈ fSensitiveInMeanTuples T ↔ IsFSensitiveInMeanTuple T p.1 p.2 := by rfl

/-- Definition 6.6: $(X, T)$ is weakly $\overline{F}$-sensitive in the mean if there is
$\delta > 0$ such that for every $\varepsilon > 0$ there exist $m \ge 1$ and distinct points
$x_1, x_2 \in X$ with $d(x_1, x_2) < \varepsilon$ and $\text{weakMeanStep}_m(x_1, x_2) > \delta$. -/
def IsWeaklyFSensitiveInMean {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∃ (m : ℕ), 1 ≤ m ∧ ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ dist x₁ x₂ < ε ∧
    δ < weakMeanStep T m x₁ x₂

lemma isWeaklyFSensitiveInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsWeaklyFSensitiveInMean T =
      (∃ δ > 0, ∀ ε > 0, ∃ (m : ℕ), 1 ≤ m ∧ ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ dist x₁ x₂ < ε ∧
        δ < weakMeanStep T m x₁ x₂) := by rfl

@[simp]
lemma isWeaklyFSensitiveInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsWeaklyFSensitiveInMean T ↔
      ∃ δ > 0, ∀ ε > 0, ∃ (m : ℕ), 1 ≤ m ∧ ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ dist x₁ x₂ < ε ∧
        δ < weakMeanStep T m x₁ x₂ := by rfl

/-- Definition 6.9: $(x_1, x_2) \in X \times X$ is a weakly $\overline{F}$-sensitive in the mean
tuple if $x_1 \neq x_2$ and for every $\varepsilon > 0$ there is $c > 0$ such that for every
$\tau > 0$ there exist $m \ge 1$ and $y_1, y_2 \in X$ with $d(y_1, y_2) < \tau$ and
$\frac{1}{m} \text{permHitCount}_m(B(x_1, \varepsilon), B(x_2, \varepsilon), y_1, y_2) > c$. -/
def IsWeaklyFSensitiveInMeanTuple {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₁ x₂ : X) :
    Prop :=
  x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ τ > 0,
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ y₁ y₂ : X, dist y₁ y₂ < τ ∧
      c < (permHitCount T m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (m : ℝ)

lemma isWeaklyFSensitiveInMeanTuple_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (x₁ x₂ : X) :
    IsWeaklyFSensitiveInMeanTuple T x₁ x₂ =
      (x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ τ > 0,
        ∃ (m : ℕ), 1 ≤ m ∧ ∃ y₁ y₂ : X, dist y₁ y₂ < τ ∧
          c < (permHitCount T m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (m : ℝ)) :=
  by rfl

@[simp]
lemma isWeaklyFSensitiveInMeanTuple_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {x₁ x₂ : X} :
    IsWeaklyFSensitiveInMeanTuple T x₁ x₂ ↔
      x₁ ≠ x₂ ∧ ∀ ε > 0, ∃ c > 0, ∀ τ > 0,
        ∃ (m : ℕ), 1 ≤ m ∧ ∃ y₁ y₂ : X, dist y₁ y₂ < τ ∧
          c < (permHitCount T m (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (m : ℝ) :=
  by rfl

/-- Set $WSM_{\overline{F}}(X, T)$ of weakly $\overline{F}$-sensitive in the mean tuples. -/
def weaklyFSensitiveInMeanTuples {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set (X × X) :=
  {p : X × X | IsWeaklyFSensitiveInMeanTuple T p.1 p.2}

lemma weaklyFSensitiveInMeanTuples_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weaklyFSensitiveInMeanTuples T = {p : X × X | IsWeaklyFSensitiveInMeanTuple T p.1 p.2} := by rfl

@[simp]
lemma mem_weaklyFSensitiveInMeanTuples_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {p : X × X} :
    p ∈ weaklyFSensitiveInMeanTuples T ↔ IsWeaklyFSensitiveInMeanTuple T p.1 p.2 := by rfl

/-! ### Section 7: Weak Density-Equicontinuity and Density $\overline{F}$-Sensitivity -/

/-- $(X, T)$ is weakly density-$t$-equicontinuous ($t \in [0, 1]$) if for every $\varepsilon > 0$
there is $\delta > 0$ such that $d(x, y) < \delta$ implies
$\limsup_{n \to \infty} \frac{1}{n} \text{permExceedCount}_n(\varepsilon, x, y) \le 1 - t$. -/
def IsWeaklyDensityTEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
    limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop ≤ 1 - t

lemma isWeaklyDensityTEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (t : ℝ) :
    IsWeaklyDensityTEquicontinuous T t =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
        limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop ≤ 1 - t) := by rfl

@[simp]
lemma isWeaklyDensityTEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {t : ℝ} :
    IsWeaklyDensityTEquicontinuous T t ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
        limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop ≤ 1 - t := by rfl

/-- $(X, T)$ is weakly density-equicontinuous when it is weakly density-$1$-equicontinuous. -/
def IsWeaklyDensityEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  IsWeaklyDensityTEquicontinuous T 1

lemma isWeaklyDensityEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsWeaklyDensityEquicontinuous T = IsWeaklyDensityTEquicontinuous T 1 := by rfl

@[simp]
lemma isWeaklyDensityEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsWeaklyDensityEquicontinuous T ↔ IsWeaklyDensityTEquicontinuous T 1 := by rfl

/-- A point $x \in X$ is weakly density-equicontinuous if for every $\varepsilon > 0$ there is
$\delta > 0$ such that $d(x, y) < \delta$ implies
$\limsup_{n \to \infty} \frac{1}{n} \text{permExceedCount}_n(\varepsilon, x, y) = 0$. -/
def IsWeaklyDensityEquicontinuousPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
    limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop = 0

lemma isWeaklyDensityEquicontinuousPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    IsWeaklyDensityEquicontinuousPt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
        limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop = 0) := by rfl

@[simp]
lemma isWeaklyDensityEquicontinuousPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsWeaklyDensityEquicontinuousPt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
        limsup (fun n : ℕ ↦ (permExceedCount T n ε x y : ℝ) / (n : ℝ)) atTop = 0 := by rfl

/-- Set $D_{\overline{F}}(X, T)$ of weakly density-equicontinuous points of $(X, T)$. -/
def weakDensityEquicontinuousSet {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set X :=
  {x : X | IsWeaklyDensityEquicontinuousPt T x}

lemma weakDensityEquicontinuousSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakDensityEquicontinuousSet T = {x : X | IsWeaklyDensityEquicontinuousPt T x} := by rfl

@[simp]
lemma mem_weakDensityEquicontinuousSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {x : X} :
    x ∈ weakDensityEquicontinuousSet T ↔ IsWeaklyDensityEquicontinuousPt T x := by rfl

/-- Open $\varepsilon$-locus $D_\varepsilon(X, T)$ of Section 7 (`main.tex:1267`). -/
def weakDensityEquicontinuousSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) :
    Set X :=
  {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
    limsup (fun n : ℕ ↦ (permExceedCount T n ε y z : ℝ) / (n : ℝ)) atTop = 0}

lemma weakDensityEquicontinuousSetEps_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) :
    weakDensityEquicontinuousSetEps T ε =
      {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        limsup (fun n : ℕ ↦ (permExceedCount T n ε y z : ℝ) / (n : ℝ)) atTop = 0} := by rfl

@[simp]
lemma mem_weakDensityEquicontinuousSetEps_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {ε : ℝ} {x : X} :
    x ∈ weakDensityEquicontinuousSetEps T ε ↔
      ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        limsup (fun n : ℕ ↦ (permExceedCount T n ε y z : ℝ) / (n : ℝ)) atTop = 0 := by rfl

/-- $(X, T)$ is almost weakly density-equicontinuous if there exists a point that is both
transitive and weakly density-equicontinuous (`main.tex:1262`). -/
def IsAlmostWeaklyDensityEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ x : X, Dynamics.IsTransitivePoint T x ∧ IsWeaklyDensityEquicontinuousPt T x

lemma isAlmostWeaklyDensityEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsAlmostWeaklyDensityEquicontinuous T =
      (∃ x : X, Dynamics.IsTransitivePoint T x ∧ IsWeaklyDensityEquicontinuousPt T x) := by rfl

@[simp]
lemma isAlmostWeaklyDensityEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAlmostWeaklyDensityEquicontinuous T ↔
      ∃ x : X, Dynamics.IsTransitivePoint T x ∧ IsWeaklyDensityEquicontinuousPt T x := by rfl

/-- Definition 7.3: $(X, T)$ is density $\overline{F}$-sensitive if there exists $\delta > 0$ such
that every nonempty open $U \subseteq X$ contains $x, y \in U$ with
$\limsup_{n \to \infty} \frac{1}{n} \text{permExceedCount}_n(\delta, x, y) > 0$. -/
def IsDensityFSensitive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
    0 < limsup (fun n : ℕ ↦ (permExceedCount T n δ x y : ℝ) / (n : ℝ)) atTop

lemma isDensityFSensitive_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsDensityFSensitive T =
      (∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
        0 < limsup (fun n : ℕ ↦ (permExceedCount T n δ x y : ℝ) / (n : ℝ)) atTop) := by rfl

@[simp]
lemma isDensityFSensitive_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsDensityFSensitive T ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
        0 < limsup (fun n : ℕ ↦ (permExceedCount T n δ x y : ℝ) / (n : ℝ)) atTop := by rfl

/-- Definition 7.4: $(x_1, x_2) \in X \times X \setminus \Delta(X)$ is a density
$\overline{F}$-sensitive tuple if for every $\varepsilon > 0$ and nonempty open $U \subseteq X$
there exist $y_1, y_2 \in U$ with $\limsup_{n \to \infty} \frac{1}{n}
\text{permHitCount}_n(B(x_1, \varepsilon), B(x_2, \varepsilon), y_1, y_2) > 0$. -/
def IsDensityFSensitiveTuple {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₁ x₂ : X) : Prop :=
  x₁ ≠ x₂ ∧ ∀ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ y₁ ∈ U, ∃ y₂ ∈ U,
    0 < limsup (fun n : ℕ ↦
      (permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) / (n : ℝ)) atTop

lemma isDensityFSensitiveTuple_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x₁ x₂ : X) :
    IsDensityFSensitiveTuple T x₁ x₂ =
      (x₁ ≠ x₂ ∧ ∀ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ y₁ ∈ U, ∃ y₂ ∈ U,
        0 < limsup (fun n : ℕ ↦
          (permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) /
            (n : ℝ)) atTop) := by rfl

@[simp]
lemma isDensityFSensitiveTuple_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x₁ x₂ : X} :
    IsDensityFSensitiveTuple T x₁ x₂ ↔
      x₁ ≠ x₂ ∧ ∀ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ y₁ ∈ U, ∃ y₂ ∈ U,
        0 < limsup (fun n : ℕ ↦
          (permHitCount T n (Metric.ball x₁ ε) (Metric.ball x₂ ε) y₁ y₂ : ℝ) /
            (n : ℝ)) atTop := by rfl

/-- Set $DS_{\overline{F}}(X, T)$ of density $\overline{F}$-sensitive tuples. -/
def densityFSensitiveTuples {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set (X × X) :=
  {p : X × X | IsDensityFSensitiveTuple T p.1 p.2}

lemma densityFSensitiveTuples_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    densityFSensitiveTuples T = {p : X × X | IsDensityFSensitiveTuple T p.1 p.2} := by rfl

@[simp]
lemma mem_densityFSensitiveTuples_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {p : X × X} :
    p ∈ densityFSensitiveTuples T ↔ IsDensityFSensitiveTuple T p.1 p.2 := by rfl

/-! ### Section 8: Weak Mean Equicontinuity and Sensitivity Relative to $f \in C(X, \mathbb{R})$ -/

/-- Finite-$n$ observable weak-mean step $d_f^n(x, y) = \inf_{\sigma \in S_n} \frac{1}{n}
\sum_{i=1}^n |f(T^i x) - f(T^{\sigma(i)} y)|$. -/
noncomputable def funcWeakMeanStep {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y : X) : ℝ :=
  permDistSum (fun a b ↦ |f a - f b|)
    (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) / (n : ℝ)

lemma funcWeakMeanStep_def {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y : X) :
    funcWeakMeanStep T f n x y =
      permDistSum (fun a b ↦ |f a - f b|)
        (fun i : Fin n ↦ T^[i.1 + 1] x) (fun i : Fin n ↦ T^[i.1 + 1] y) / (n : ℝ) := by rfl

/-- Zero-indexed observable step $\inf_{\sigma \in S_n} \frac{1}{n} \sum_{k=0}^{n-1}
|f(T^k x) - f(T^{\sigma(k)} y)|$ from Proposition 8.3. -/
noncomputable def funcWeakMeanStepZero {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y : X) :
    ℝ :=
  permDistSum (fun a b ↦ |f a - f b|)
    (fun k : Fin n ↦ T^[k.1] x) (fun k : Fin n ↦ T^[k.1] y) / (n : ℝ)

lemma funcWeakMeanStepZero_def {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x y : X) :
    funcWeakMeanStepZero T f n x y =
      permDistSum (fun a b ↦ |f a - f b|)
        (fun k : Fin n ↦ T^[k.1] x) (fun k : Fin n ↦ T^[k.1] y) / (n : ℝ) := by rfl

/-- Upper observable weak-mean pseudometric $d_f(x, y) = \limsup_{n \to \infty} d_f^n(x, y)$. -/
noncomputable def upperFuncWeakMeanDist {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) : ℝ :=
  limsup (fun n : ℕ ↦ funcWeakMeanStep T f n x y) atTop

lemma upperFuncWeakMeanDist_def {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    upperFuncWeakMeanDist T f x y = limsup (fun n : ℕ ↦ funcWeakMeanStep T f n x y) atTop := by rfl

/-- Lower observable weak-mean pseudometric $\underline{d}_f(x, y) = \liminf_{n \to \infty}
d_f^n(x, y)$. -/
noncomputable def lowerFuncWeakMeanDist {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) : ℝ :=
  liminf (fun n : ℕ ↦ funcWeakMeanStep T f n x y) atTop

lemma lowerFuncWeakMeanDist_def {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    lowerFuncWeakMeanDist T f x y = liminf (fun n : ℕ ↦ funcWeakMeanStep T f n x y) atTop := by rfl

/-- Minimum over $\sigma \in S_n$ of $\Delta_\sigma^f(x, y, \delta) =
\#\{1 \le i \le n : |f(T^i x) - f(T^{\sigma(i)} y)| > \delta\}$. -/
noncomputable def funcPermExceedCount {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (δ : ℝ)
    (x y : X) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
    (@Finset.filter (Fin n) (fun i ↦ δ < |f (T^[i.1 + 1] x) - f (T^[(σ i).1 + 1] y)|)
      (Classical.decPred _) Finset.univ).card)

lemma funcPermExceedCount_def {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (δ : ℝ) (x y : X) :
    funcPermExceedCount T f n δ x y =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
        (@Finset.filter (Fin n) (fun i ↦ δ < |f (T^[i.1 + 1] x) - f (T^[(σ i).1 + 1] y)|)
          (Classical.decPred _) Finset.univ).card) := by rfl

/-- Density-based observable pseudometric $d_{\widetilde{f}}(x, y)$ of Lemma 8.5
(`main.tex:1479`). -/
noncomputable def funcDensityWeakMeanDist {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧
    limsup (fun n : ℕ ↦ (funcPermExceedCount T f n ε x y : ℝ) / (n : ℝ)) atTop < ε}

lemma funcDensityWeakMeanDist_def {X : Type*} (T : X → X) (f : X → ℝ) (x y : X) :
    funcDensityWeakMeanDist T f x y =
      sInf {ε : ℝ | 0 < ε ∧
        limsup (fun n : ℕ ↦ (funcPermExceedCount T f n ε x y : ℝ) / (n : ℝ)) atTop < ε} := by rfl

/-- Definition 8.1: $x \in X$ is an $f$-weakly mean equicontinuity point if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, y) < \delta \implies d_f(x, y) <
\varepsilon$. -/
def IsFuncWeaklyMeanEquicontinuousPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ)
    (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, upperFuncWeakMeanDist T f x y < ε

lemma isFuncWeaklyMeanEquicontinuousPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) (x : X) :
    IsFuncWeaklyMeanEquicontinuousPt T f x =
      (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, upperFuncWeakMeanDist T f x y < ε) := by rfl

@[simp]
lemma isFuncWeaklyMeanEquicontinuousPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} {x : X} :
    IsFuncWeaklyMeanEquicontinuousPt T f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, upperFuncWeakMeanDist T f x y < ε := by rfl

/-- Set $E^f$ of $f$-weakly mean equicontinuity points (`Definition 8.7`). -/
def funcWeakMeanEquicontinuousSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) :
    Set X :=
  {x : X | IsFuncWeaklyMeanEquicontinuousPt T f x}

lemma funcWeakMeanEquicontinuousSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) :
    funcWeakMeanEquicontinuousSet T f = {x : X | IsFuncWeaklyMeanEquicontinuousPt T f x} := by rfl

@[simp]
lemma mem_funcWeakMeanEquicontinuousSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} {x : X} :
    x ∈ funcWeakMeanEquicontinuousSet T f ↔ IsFuncWeaklyMeanEquicontinuousPt T f x := by rfl

/-- Literal set $E_\varepsilon^f$ from Definition 8.7 (`main.tex:1512`). -/
def funcWeakMeanEquicontinuousSetEps {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ)
    (ε : ℝ) : Set X :=
  {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
    1 - ε ≤ liminf (fun n : ℕ ↦
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
        (@Finset.filter (Fin n) (fun i ↦ |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε)
          (Classical.decPred _) Finset.univ).card) : ℕ) : ℝ) / (n : ℝ)) atTop}

lemma funcWeakMeanEquicontinuousSetEps_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) (ε : ℝ) :
    funcWeakMeanEquicontinuousSetEps T f ε =
      {x : X | ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        1 - ε ≤ liminf (fun n : ℕ ↦
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (fun σ ↦
            (@Finset.filter (Fin n) (fun i ↦ |f (T^[i.1 + 1] y) - f (T^[(σ i).1 + 1] z)| ≤ ε)
              (Classical.decPred _) Finset.univ).card) : ℕ) : ℝ) / (n : ℝ)) atTop} := by rfl

/-- $(X, T)$ is $f$-weakly mean equicontinuous if every point of $X$ is an $f$-weakly mean
equicontinuity point. -/
def IsFuncWeaklyMeanEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) :
    Prop :=
  ∀ x : X, IsFuncWeaklyMeanEquicontinuousPt T f x

lemma isFuncWeaklyMeanEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) :
    IsFuncWeaklyMeanEquicontinuous T f = ∀ x : X, IsFuncWeaklyMeanEquicontinuousPt T f x := by rfl

@[simp]
lemma isFuncWeaklyMeanEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} :
    IsFuncWeaklyMeanEquicontinuous T f ↔ ∀ x : X, IsFuncWeaklyMeanEquicontinuousPt T f x :=
  by rfl

/-- Set $C_{me} \subseteq C(X, \mathbb{R})$ of weakly mean equicontinuous continuous functions. -/
def weakMeanEquicontinuousFuncs {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set C(X, ℝ) :=
  {f : C(X, ℝ) | IsFuncWeaklyMeanEquicontinuous T f}

lemma weakMeanEquicontinuousFuncs_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakMeanEquicontinuousFuncs T = {f : C(X, ℝ) | IsFuncWeaklyMeanEquicontinuous T f} := by rfl

@[simp]
lemma mem_weakMeanEquicontinuousFuncs_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : C(X, ℝ)} :
    f ∈ weakMeanEquicontinuousFuncs T ↔ IsFuncWeaklyMeanEquicontinuous T f := by rfl

/-- $(X, T)$ is $f$-almost weakly mean equicontinuous if $E^f$ is residual in $X$
(`Definition 8.1`). -/
def IsFuncAlmostWeaklyMeanEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) : Prop :=
  funcWeakMeanEquicontinuousSet T f ∈ residual X

lemma isFuncAlmostWeaklyMeanEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) :
    IsFuncAlmostWeaklyMeanEquicontinuous T f =
      (funcWeakMeanEquicontinuousSet T f ∈ residual X) := by rfl

@[simp]
lemma isFuncAlmostWeaklyMeanEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} :
    IsFuncAlmostWeaklyMeanEquicontinuous T f ↔ funcWeakMeanEquicontinuousSet T f ∈ residual X :=
  by rfl

/-- Definition 8.1: $x \in X$ is an $f$-weakly equicontinuous in the mean point if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, y) < \delta$ implies
$d_f^n(x, y) < \varepsilon$ for every $n \ge 1$. -/
def IsFuncWeaklyEquicontinuousInMeanPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ)
    (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ n : ℕ, 1 ≤ n → funcWeakMeanStep T f n x y < ε

lemma isFuncWeaklyEquicontinuousInMeanPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) (x : X) :
    IsFuncWeaklyEquicontinuousInMeanPt T f x =
      (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ n : ℕ, 1 ≤ n →
        funcWeakMeanStep T f n x y < ε) := by rfl

@[simp]
lemma isFuncWeaklyEquicontinuousInMeanPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} {x : X} :
    IsFuncWeaklyEquicontinuousInMeanPt T f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ n : ℕ, 1 ≤ n →
        funcWeakMeanStep T f n x y < ε := by rfl

/-- Set of $f$-weakly equicontinuous in the mean points. -/
def funcWeakEquicontinuousInMeanSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) :
    Set X :=
  {x : X | IsFuncWeaklyEquicontinuousInMeanPt T f x}

lemma funcWeakEquicontinuousInMeanSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) :
    funcWeakEquicontinuousInMeanSet T f = {x : X | IsFuncWeaklyEquicontinuousInMeanPt T f x} :=
  by rfl

@[simp]
lemma mem_funcWeakEquicontinuousInMeanSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} {x : X} :
    x ∈ funcWeakEquicontinuousInMeanSet T f ↔ IsFuncWeaklyEquicontinuousInMeanPt T f x := by rfl

/-- $(X, T)$ is $f$-weakly equicontinuous in the mean if every point of $X$ is an $f$-weakly
equicontinuous in the mean point. -/
def IsFuncWeaklyEquicontinuousInMean {X : Type*} [PseudoMetricSpace X] (T : X → X) (f : X → ℝ) :
    Prop :=
  ∀ x : X, IsFuncWeaklyEquicontinuousInMeanPt T f x

lemma isFuncWeaklyEquicontinuousInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) :
    IsFuncWeaklyEquicontinuousInMean T f = ∀ x : X, IsFuncWeaklyEquicontinuousInMeanPt T f x :=
  by rfl

@[simp]
lemma isFuncWeaklyEquicontinuousInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} :
    IsFuncWeaklyEquicontinuousInMean T f ↔ ∀ x : X, IsFuncWeaklyEquicontinuousInMeanPt T f x :=
  by rfl

/-- Set $C_{em} \subseteq C(X, \mathbb{R})$ of weakly equicontinuous in the mean functions. -/
def weakEquicontinuousInMeanFuncs {X : Type*} [PseudoMetricSpace X] (T : X → X) : Set C(X, ℝ) :=
  {f : C(X, ℝ) | IsFuncWeaklyEquicontinuousInMean T f}

lemma weakEquicontinuousInMeanFuncs_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    weakEquicontinuousInMeanFuncs T = {f : C(X, ℝ) | IsFuncWeaklyEquicontinuousInMean T f} := by rfl

@[simp]
lemma mem_weakEquicontinuousInMeanFuncs_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : C(X, ℝ)} :
    f ∈ weakEquicontinuousInMeanFuncs T ↔ IsFuncWeaklyEquicontinuousInMean T f := by rfl

/-- $(X, T)$ is $f$-almost weakly equicontinuous in the mean if the set of $f$-weakly
equicontinuous in the mean points is residual in $X$ (`Definition 8.1`). -/
def IsFuncAlmostWeaklyEquicontinuousInMean {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) : Prop :=
  funcWeakEquicontinuousInMeanSet T f ∈ residual X

lemma isFuncAlmostWeaklyEquicontinuousInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (f : X → ℝ) :
    IsFuncAlmostWeaklyEquicontinuousInMean T f =
      (funcWeakEquicontinuousInMeanSet T f ∈ residual X) := by rfl

@[simp]
lemma isFuncAlmostWeaklyEquicontinuousInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {f : X → ℝ} :
    IsFuncAlmostWeaklyEquicontinuousInMean T f ↔
      funcWeakEquicontinuousInMeanSet T f ∈ residual X := by rfl

/-- Definition 8.2: $(X, T)$ is $f$-strong mean sensitive if there exists $\delta > 0$ such that
every nonempty open $U \subseteq X$ contains $x, y \in U$ with $d_f(x, y) > \delta$. -/
def IsFuncStrongMeanSensitive {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) : Prop :=
  ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
    δ < upperFuncWeakMeanDist T f x y

lemma isFuncStrongMeanSensitive_def {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) :
    IsFuncStrongMeanSensitive T f =
      (∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
        δ < upperFuncWeakMeanDist T f x y) := by rfl

@[simp]
lemma isFuncStrongMeanSensitive_iff {X : Type*} [TopologicalSpace X] {T : X → X} {f : X → ℝ} :
    IsFuncStrongMeanSensitive T f ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
        δ < upperFuncWeakMeanDist T f x y := by rfl

/-- Set $C_{ms} \subseteq C(X, \mathbb{R})$ of strong mean sensitive functions. -/
def strongMeanSensitiveFuncs {X : Type*} [TopologicalSpace X] (T : X → X) : Set C(X, ℝ) :=
  {f : C(X, ℝ) | IsFuncStrongMeanSensitive T f}

lemma strongMeanSensitiveFuncs_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    strongMeanSensitiveFuncs T = {f : C(X, ℝ) | IsFuncStrongMeanSensitive T f} := by rfl

@[simp]
lemma mem_strongMeanSensitiveFuncs_iff {X : Type*} [TopologicalSpace X] {T : X → X}
    {f : C(X, ℝ)} :
    f ∈ strongMeanSensitiveFuncs T ↔ IsFuncStrongMeanSensitive T f := by rfl

/-- Definition 8.2: $(X, T)$ is $f$-strong sensitive in the mean if there exists $\delta > 0$ such
that every nonempty open $U \subseteq X$ admits $n \ge 1$ and $x, y \in U$ with
$d_f^n(x, y) > \delta$. -/
def IsFuncStrongSensitiveInMean {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) : Prop :=
  ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (n : ℕ), 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U,
    δ < funcWeakMeanStep T f n x y

lemma isFuncStrongSensitiveInMean_def {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) :
    IsFuncStrongSensitiveInMean T f =
      (∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (n : ℕ), 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U,
        δ < funcWeakMeanStep T f n x y) := by rfl

@[simp]
lemma isFuncStrongSensitiveInMean_iff {X : Type*} [TopologicalSpace X] {T : X → X} {f : X → ℝ} :
    IsFuncStrongSensitiveInMean T f ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (n : ℕ), 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U,
        δ < funcWeakMeanStep T f n x y := by rfl

/-- Set $C_{sm} \subseteq C(X, \mathbb{R})$ of strong sensitive in the mean functions. -/
def strongSensitiveInMeanFuncs {X : Type*} [TopologicalSpace X] (T : X → X) : Set C(X, ℝ) :=
  {f : C(X, ℝ) | IsFuncStrongSensitiveInMean T f}

lemma strongSensitiveInMeanFuncs_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    strongSensitiveInMeanFuncs T = {f : C(X, ℝ) | IsFuncStrongSensitiveInMean T f} := by rfl

@[simp]
lemma mem_strongSensitiveInMeanFuncs_iff {X : Type*} [TopologicalSpace X] {T : X → X}
    {f : C(X, ℝ)} :
    f ∈ strongSensitiveInMeanFuncs T ↔ IsFuncStrongSensitiveInMean T f := by rfl

/-! ### Section 9 (Appendix): Classical Mean Equicontinuity and Mean Sensitivity -/

/-- Finite-$n$ Besicovitch orbital average $\frac{1}{n} \sum_{k=1}^n d(T^k x, T^k y)$ used in the
Appendix (`main.tex:1608–1618`). -/
noncomputable def meanOrbitalStep {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ)
    (x y : X) : ℝ :=
  (∑ k ∈ Finset.range n, dist (T^[k + 1] x) (T^[k + 1] y)) / (n : ℝ)

lemma meanOrbitalStep_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalStep T n x y =
      (∑ k ∈ Finset.range n, dist (T^[k + 1] x) (T^[k + 1] y)) / (n : ℝ) := by rfl

/-- $(X, T)$ is mean sensitive if there is $\delta > 0$ such that every nonempty open
$U \subseteq X$ contains $x, y \in U$ with $\limsup_{n \to \infty} \frac{1}{n} \sum_{k=1}^n
d(T^k x, T^k y) > \delta$ (`main.tex:1606`). -/
def IsMeanSensitive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
    δ < limsup (fun n : ℕ ↦ meanOrbitalStep T n x y) atTop

lemma isMeanSensitive_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsMeanSensitive T =
      (∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
        δ < limsup (fun n : ℕ ↦ meanOrbitalStep T n x y) atTop) := by rfl

@[simp]
lemma isMeanSensitive_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsMeanSensitive T ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U,
        δ < limsup (fun n : ℕ ↦ meanOrbitalStep T n x y) atTop := by rfl

/-- $(X, T)$ is sensitive in the mean if there is $\delta > 0$ such that every nonempty open
$U \subseteq X$ admits $n \ge 1$ and $x, y \in U$ with $\frac{1}{n} \sum_{k=1}^n d(T^k x, T^k y)
> \delta$ (`main.tex:1610`). -/
def IsSensitiveInMean {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (n : ℕ), 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U,
    δ < meanOrbitalStep T n x y

lemma isSensitiveInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsSensitiveInMean T =
      (∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (n : ℕ), 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U,
        δ < meanOrbitalStep T n x y) := by rfl

@[simp]
lemma isSensitiveInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsSensitiveInMean T ↔
      ∃ δ > 0, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (n : ℕ), 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U,
        δ < meanOrbitalStep T n x y := by rfl

/-- Closed tail set $F_m = \{(x, y) \in X \times X : \forall n > m, \frac{1}{n} \sum_{k=1}^n
d(T^k x, T^k y) \le \delta / 3\}$ from the Claim in the Appendix (`main.tex:1618`). -/
def meanBoundedTailSet {X : Type*} [PseudoMetricSpace X] (T : X → X) (δ : ℝ) (m : ℕ) :
    Set (X × X) :=
  {p : X × X | ∀ n : ℕ, m < n → meanOrbitalStep T n p.1 p.2 ≤ δ / 3}

lemma meanBoundedTailSet_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (δ : ℝ) (m : ℕ) :
    meanBoundedTailSet T δ m =
      {p : X × X | ∀ n : ℕ, m < n → meanOrbitalStep T n p.1 p.2 ≤ δ / 3} := by rfl

@[simp]
lemma mem_meanBoundedTailSet_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {δ : ℝ} {m : ℕ}
    {p : X × X} :
    p ∈ meanBoundedTailSet T δ m ↔ ∀ n : ℕ, m < n → meanOrbitalStep T n p.1 p.2 ≤ δ / 3 :=
  by rfl

/-- Pointwise Besicovitch mean equicontinuity at $x \in X$ (used in Appendix Theorem 7). -/
def IsMeanEquicontinuousPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
    limsup (fun n : ℕ ↦ meanOrbitalStep T n x y) atTop < ε

lemma isMeanEquicontinuousPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    IsMeanEquicontinuousPt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
        limsup (fun n : ℕ ↦ meanOrbitalStep T n x y) atTop < ε) := by rfl

@[simp]
lemma isMeanEquicontinuousPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsMeanEquicontinuousPt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
        limsup (fun n : ℕ ↦ meanOrbitalStep T n x y) atTop < ε := by rfl

/-- $(X, T)$ is almost mean equicontinuous if it is point-transitive (`main.tex:245`) and admits
at least one mean equicontinuous point (`Appendix Theorem 7`, `main.tex:1658`). -/
def IsAlmostMeanEquicontinuous {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  Dynamics.IsPointTransitive T ∧ ∃ x : X, IsMeanEquicontinuousPt T x

lemma isAlmostMeanEquicontinuous_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsAlmostMeanEquicontinuous T =
      (Dynamics.IsPointTransitive T ∧ ∃ x : X, IsMeanEquicontinuousPt T x) := by rfl

@[simp]
lemma isAlmostMeanEquicontinuous_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAlmostMeanEquicontinuous T ↔
      Dynamics.IsPointTransitive T ∧ ∃ x : X, IsMeanEquicontinuousPt T x := by rfl

/-- Pointwise equicontinuity in the mean at $x \in X$ (used in Appendix Theorem 7). -/
def IsEquicontinuousInMeanPt {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ n : ℕ, 1 ≤ n → meanOrbitalStep T n x y < ε

lemma isEquicontinuousInMeanPt_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (x : X) :
    IsEquicontinuousInMeanPt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ n : ℕ, 1 ≤ n →
        meanOrbitalStep T n x y < ε) := by rfl

@[simp]
lemma isEquicontinuousInMeanPt_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} :
    IsEquicontinuousInMeanPt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ n : ℕ, 1 ≤ n →
        meanOrbitalStep T n x y < ε := by rfl

/-- $(X, T)$ is almost equicontinuous in the mean if it is point-transitive (`main.tex:245`) and
admits at least one equicontinuous in the mean point (`Appendix Theorem 7`, `main.tex:1658`). -/
def IsAlmostEquicontinuousInMean {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  Dynamics.IsPointTransitive T ∧ ∃ x : X, IsEquicontinuousInMeanPt T x

lemma isAlmostEquicontinuousInMean_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsAlmostEquicontinuousInMean T =
      (Dynamics.IsPointTransitive T ∧ ∃ x : X, IsEquicontinuousInMeanPt T x) := by rfl

@[simp]
lemma isAlmostEquicontinuousInMean_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsAlmostEquicontinuousInMean T ↔
      Dynamics.IsPointTransitive T ∧ ∃ x : X, IsEquicontinuousInMeanPt T x := by rfl

end Papers.arxiv_2401_09741
