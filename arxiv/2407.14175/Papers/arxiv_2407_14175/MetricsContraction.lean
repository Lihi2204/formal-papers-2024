module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2407_14175.ReturnConvergence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Affine

/-!
# Analysis Metrics, Contraction of the DBO, and Birnbaum–Orlicz Moment Spaces

This module formalizes Section 3 (opening, `\label{sec:metrics}`), Section 3.1 (`\label{thm:hom}`),
and Appendix A.2 (`\label{def:properties}`) of `arXiv:2407.14175v1`, including the
$\infty$-convexity formulation for $w_\infty$ and the Kantorovich optimal-transport metric $w_\beta$
for $\beta \in (0, 1)$.

## Main declarations

- `Papers.«arxiv-2407.14175».AnalysisMetric`, `Papers.«arxiv-2407.14175».stateSupDist`,
  `Papers.«arxiv-2407.14175».inMetricSpace`: extended metrics on `ProbabilityMeasure ℝ`, their
  state-supremum lift $\bar{d}$, and finite-distance spaces $\mathscr{P}_d(\mathbb{R})$.
- `Papers.«arxiv-2407.14175».wOT`, `Papers.«arxiv-2407.14175».wInfty`,
  `Papers.«arxiv-2407.14175».wQuant`, `Papers.«arxiv-2407.14175».lBeta`,
  `Papers.«arxiv-2407.14175».ksEDist`: Kantorovich $\beta$-Wasserstein metrics
  ($\beta \in (0, \infty]$), the quantile-integral functional ($\beta \in (0, 1)$),
  Birnbaum–Orlicz distances $\ell_\beta$, and Kolmogorov–Smirnov distance
  $\mathrm{ks} = \ell_\infty$.
- `Papers.«arxiv-2407.14175».IsCHomogeneous`, `Papers.«arxiv-2407.14175».IsRegularMetric`,
  `Papers.«arxiv-2407.14175».IsPConvex`, `Papers.«arxiv-2407.14175».IsConvexMetric`,
  `Papers.«arxiv-2407.14175».IsInfConvex`: metric properties (`\label{def:properties}`) and
  $\infty$-convexity for $w_\infty$.
- `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_dbo_le`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_dbo_iterate_returnDist_le`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.stateSupDist_returnDist_le_div`: Theorem 5
  (`\label{thm:hom}`) for both `IsConvexMetric` and `IsInfConvex`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`):
- Section 3 (`\label{sec:metrics}`), Section 3.1 (`\label{thm:hom}`),
- Appendix A.2 (`\label{def:properties}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Extended Analysis Metrics, State-Supremum Lift, and Metric Domains -/

/-- A `[0, ∞]`-valued extended metric on `ProbabilityMeasure ℝ` (`\label{sec:metrics}`). -/
structure AnalysisMetric where
  /-- Extended distance function
  $d : \mathscr{P}(\mathbb{R}) \times \mathscr{P}(\mathbb{R}) \to [0, \infty]$. -/
  dist : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞
  /-- Identity of indiscernibles: $d(\mu, \nu) = 0 \iff \mu = \nu$. -/
  eq_zero_iff : ∀ μ ν, dist μ ν = 0 ↔ μ = ν
  /-- Symmetry: $d(\mu, \nu) = d(\nu, \mu)$. -/
  symm : ∀ μ ν, dist μ ν = dist ν μ
  /-- Triangle inequality: $d(\mu, \zeta) \le d(\mu, \nu) + d(\nu, \zeta)$. -/
  triangle : ∀ μ ν ζ, dist μ ζ ≤ dist μ ν + dist ν ζ

instance instCoeFunAnalysisMetric :
    CoeFun AnalysisMetric (fun _ ↦ ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) :=
  ⟨AnalysisMetric.dist⟩

namespace AnalysisMetric

@[simp]
lemma coe_mk (f : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) (h0 hs ht) :
    ((⟨f, h0, hs, ht⟩ : AnalysisMetric) :
      ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) = f := rfl

@[simp]
lemma self (d : AnalysisMetric) (μ : ProbabilityMeasure ℝ) : d μ μ = 0 :=
  (d.eq_zero_iff μ μ).mpr rfl

end AnalysisMetric

/-- Point mass $\delta_x$ as a `ProbabilityMeasure ℝ`. -/
def diracProb (x : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac x, inferInstance⟩

lemma diracProb_def (x : ℝ) : diracProb x = ⟨Measure.dirac x, inferInstance⟩ := by
  unfold diracProb; rfl

@[simp]
lemma coe_diracProb (x : ℝ) : (diracProb x : Measure ℝ) = Measure.dirac x := by
  rw [diracProb_def]; rfl

/-- Pushforward $a^\# \mu = \mathcal{L}(a X)$ on `ProbabilityMeasure ℝ` (`\label{app:metric}`). -/
def scaleProb (a : ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(μ : Measure ℝ).map (fun x ↦ a * x), by
    have : Measurable (fun x : ℝ ↦ a * x) := by fun_prop
    infer_instance⟩

lemma scaleProb_def (a : ℝ) (μ : ProbabilityMeasure ℝ) :
    scaleProb a μ = ⟨(μ : Measure ℝ).map (fun x ↦ a * x), by
      have : Measurable (fun x : ℝ ↦ a * x) := by fun_prop
      infer_instance⟩ := by
  unfold scaleProb; rfl

@[simp]
lemma coe_scaleProb (a : ℝ) (μ : ProbabilityMeasure ℝ) :
    (scaleProb a μ : Measure ℝ) = (μ : Measure ℝ).map (fun x ↦ a * x) := by
  rw [scaleProb_def]; rfl

/-- Convolution $\mu * \nu$ on `ProbabilityMeasure ℝ` (`\label{app:metric}`). -/
def convProb (μ ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(μ : Measure ℝ) ∗ (ν : Measure ℝ), inferInstance⟩

lemma convProb_def (μ ν : ProbabilityMeasure ℝ) :
    convProb μ ν = ⟨(μ : Measure ℝ) ∗ (ν : Measure ℝ), inferInstance⟩ := by
  unfold convProb; rfl

@[simp]
lemma coe_convProb (μ ν : ProbabilityMeasure ℝ) :
    (convProb μ ν : Measure ℝ) = (μ : Measure ℝ) ∗ (ν : Measure ℝ) := by
  rw [convProb_def]; rfl

/-- Finite convex mixture $\sum_{i=1}^m \alpha_i \mu_i$ on `ProbabilityMeasure ℝ` for weights
$\alpha_i \ge 0$ summing to $1$. -/
def mixProb {m : ℕ} (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (μ : Fin m → ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨∑ i : Fin m, ENNReal.ofReal (α i) • (μ i : Measure ℝ), by
    refine ⟨?_⟩
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα_nn i), hα_sum, ENNReal.ofReal_one]⟩

lemma mixProb_def {m : ℕ} (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (μ : Fin m → ProbabilityMeasure ℝ) :
    (mixProb α hα_nn hα_sum μ : Measure ℝ) =
      ∑ i : Fin m, ENNReal.ofReal (α i) • (μ i : Measure ℝ) := by
  unfold mixProb
  rfl

@[simp]
lemma coe_mixProb {m : ℕ} (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (μ : Fin m → ProbabilityMeasure ℝ) :
    (mixProb α hα_nn hα_sum μ : Measure ℝ) =
      ∑ i : Fin m, ENNReal.ofReal (α i) • (μ i : Measure ℝ) :=
  mixProb_def α hα_nn hα_sum μ

/-- Membership in the finite-distance domain $\mathscr{P}_d(\mathbb{R}) =
\{\mu \in \mathscr{P}(\mathbb{R}) : d(\mu, \delta_0) < \infty\}$. -/
def inMetricSpace (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (μ : ProbabilityMeasure ℝ) : Prop :=
  d μ (diracProb 0) ≠ ∞

lemma inMetricSpace_def (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (μ : ProbabilityMeasure ℝ) :
    inMetricSpace d μ = (d μ (diracProb 0) ≠ ∞) := by
  unfold inMetricSpace
  rfl

@[simp]
lemma inMetricSpace_iff (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (μ : ProbabilityMeasure ℝ) :
    inMetricSpace d μ ↔ d μ (diracProb 0) ≠ ∞ := by
  rw [inMetricSpace_def]

lemma AnalysisMetric.dist_ne_top_of_inMetricSpace (d : AnalysisMetric)
    {μ ν : ProbabilityMeasure ℝ} (hμ : inMetricSpace d μ) (hν : inMetricSpace d ν) :
    d μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hμ, ?_⟩) (d.triangle μ (diracProb 0) ν)
  rwa [d.symm]

/-- State-supremum lift $\bar{d}(\eta, \eta') = \sup_{s \in \mathcal{S}} d(\eta_s, \eta'_s)$
on $\mathscr{P}(\mathbb{R})^{\mathcal{S}}$. -/
def stateSupDist {S : Type*} [Fintype S]
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η η' : S → ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun s ↦ d (η s) (η' s)

lemma stateSupDist_def {S : Type*} [Fintype S]
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η η' : S → ProbabilityMeasure ℝ) :
    stateSupDist d η η' = Finset.univ.sup fun s ↦ d (η s) (η' s) := by
  unfold stateSupDist
  rfl

@[simp]
lemma stateSupDist_le_iff {S : Type*} [Fintype S]
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η η' : S → ProbabilityMeasure ℝ) (B : ℝ≥0∞) :
    stateSupDist d η η' ≤ B ↔ ∀ s : S, d (η s) (η' s) ≤ B := by
  simp [stateSupDist_def]

lemma le_stateSupDist {S : Type*} [Fintype S]
    (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞)
    (η η' : S → ProbabilityMeasure ℝ) (s : S) :
    d (η s) (η' s) ≤ stateSupDist d η η' := by
  rw [stateSupDist_def]
  exact Finset.le_sup (f := fun s' ↦ d (η s') (η' s')) (Finset.mem_univ s)

@[simp]
lemma AnalysisMetric.stateSupDist_self {S : Type*} [Fintype S] (d : AnalysisMetric)
    (η : S → ProbabilityMeasure ℝ) :
    stateSupDist d η η = 0 := by
  simp [stateSupDist_def]

lemma AnalysisMetric.stateSupDist_eq_zero_iff {S : Type*} [Fintype S] (d : AnalysisMetric)
    (η η' : S → ProbabilityMeasure ℝ) :
    stateSupDist d η η' = 0 ↔ η = η' := by
  rw [← nonpos_iff_eq_zero, stateSupDist_le_iff]
  simp only [nonpos_iff_eq_zero, d.eq_zero_iff]
  exact funext_iff.symm

lemma AnalysisMetric.stateSupDist_symm {S : Type*} [Fintype S] (d : AnalysisMetric)
    (η η' : S → ProbabilityMeasure ℝ) :
    stateSupDist d η η' = stateSupDist d η' η := by
  simp_rw [stateSupDist_def, d.symm]

lemma AnalysisMetric.stateSupDist_triangle {S : Type*} [Fintype S] (d : AnalysisMetric)
    (η₁ η₂ η₃ : S → ProbabilityMeasure ℝ) :
    stateSupDist d η₁ η₃ ≤ stateSupDist d η₁ η₂ + stateSupDist d η₂ η₃ := by
  rw [stateSupDist_le_iff]
  intro s
  exact (d.triangle (η₁ s) (η₂ s) (η₃ s)).trans
    (add_le_add (le_stateSupDist d η₁ η₂ s) (le_stateSupDist d η₂ η₃ s))

/-! ### 2. Metric Properties (`def:properties`) and Theorem 5 (`thm:hom`) -/

/-- `$c$-homogeneity` (`\label{def:properties}`): for all $\gamma \in [0, 1]$ and
$\mu, \nu \in \mathscr{P}(\mathbb{R})$, $d(\gamma^\# \mu, \gamma^\# \nu) = \gamma^c d(\mu, \nu)$. -/
def IsCHomogeneous (c : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ μ ν : ProbabilityMeasure ℝ,
    d (scaleProb γ μ) (scaleProb γ ν) = ENNReal.ofReal (γ ^ c) * d μ ν

lemma isCHomogeneous_def (c : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) :
    IsCHomogeneous c d =
      (∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ μ ν : ProbabilityMeasure ℝ,
        d (scaleProb γ μ) (scaleProb γ ν) = ENNReal.ofReal (γ ^ c) * d μ ν) := by
  unfold IsCHomogeneous
  rfl

/-- Convolution `regularity` (`\label{def:properties}`): for all
$\mu, \nu, \vartheta \in \mathscr{P}(\mathbb{R})$,
$d(\mu * \vartheta, \nu * \vartheta) \le d(\mu, \nu)$. -/
def IsRegularMetric (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) : Prop :=
  ∀ μ ν ϑ : ProbabilityMeasure ℝ, d (convProb μ ϑ) (convProb ν ϑ) ≤ d μ ν

lemma isRegularMetric_def (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) :
    IsRegularMetric d =
      (∀ μ ν ϑ : ProbabilityMeasure ℝ, d (convProb μ ϑ) (convProb ν ϑ) ≤ d μ ν) := by
  unfold IsRegularMetric
  rfl

/-- `$p$-convexity` (`\label{def:properties}`): for all finite probability mixtures,
$d(\sum_i \alpha_i \mu_i, \sum_i \alpha_i \nu_i)^p \le \sum_i \alpha_i d(\mu_i, \nu_i)^p$. -/
def IsPConvex (p : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) : Prop :=
  ∀ (m : ℕ) (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (μ ν : Fin m → ProbabilityMeasure ℝ),
    d (mixProb α hα_nn hα_sum μ) (mixProb α hα_nn hα_sum ν) ^ p ≤
      ∑ i : Fin m, ENNReal.ofReal (α i) * d (μ i) (ν i) ^ p

lemma isPConvex_def (p : ℝ) (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) :
    IsPConvex p d =
      (∀ (m : ℕ) (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
        (μ ν : Fin m → ProbabilityMeasure ℝ),
        d (mixProb α hα_nn hα_sum μ) (mixProb α hα_nn hα_sum ν) ^ p ≤
          ∑ i : Fin m, ENNReal.ofReal (α i) * d (μ i) (ν i) ^ p) := by
  unfold IsPConvex
  rfl

/-- `convex` (`\label{def:properties}`): there exists $p \in [1, \infty)$ such that $d$ is
$p$-convex. -/
def IsConvexMetric (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) : Prop :=
  ∃ p : ℝ, 1 ≤ p ∧ IsPConvex p d

lemma isConvexMetric_def (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) :
    IsConvexMetric d = (∃ p : ℝ, 1 ≤ p ∧ IsPConvex p d) := by
  unfold IsConvexMetric
  rfl

/-- `$\infty$-convexity` (quasi-convexity on mixtures, repairing `\label{def:properties}` for
$w_\infty$): $d(\sum_i \alpha_i \mu_i, \sum_i \alpha_i \nu_i) \le
\sup_{i : \alpha_i > 0} d(\mu_i, \nu_i)$. -/
def IsInfConvex (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) : Prop :=
  ∀ (m : ℕ) (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (μ ν : Fin m → ProbabilityMeasure ℝ),
    d (mixProb α hα_nn hα_sum μ) (mixProb α hα_nn hα_sum ν) ≤
      ⨆ (i : Fin m) (_ : 0 < α i), d (μ i) (ν i)

lemma isInfConvex_def (d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞) :
    IsInfConvex d =
      (∀ (m : ℕ) (α : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
        (μ ν : Fin m → ProbabilityMeasure ℝ),
        d (mixProb α hα_nn hα_sum μ) (mixProb α hα_nn hα_sum ν) ≤
          ⨆ (i : Fin m) (_ : 0 < α i), d (μ i) (ν i)) := by
  unfold IsInfConvex
  rfl

/-- Every `IsConvexMetric` is `IsInfConvex`. -/
theorem IsConvexMetric.isInfConvex {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hconv : IsConvexMetric d) : IsInfConvex d := by
  rw [isConvexMetric_def] at hconv
  rcases hconv with ⟨p, hp1, hpconv⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [isPConvex_def] at hpconv
  rw [isInfConvex_def]
  intro m α hα_nn hα_sum μ ν
  let B : ℝ≥0∞ := ⨆ (i : Fin m) (_ : 0 < α i), d (μ i) (ν i)
  have hterm : ∀ i : Fin m,
      ENNReal.ofReal (α i) * d (μ i) (ν i) ^ p ≤ ENNReal.ofReal (α i) * B ^ p := by
    intro i
    rcases (hα_nn i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · gcongr
      exact le_iSup₂ (f := fun j (_ : 0 < α j) ↦ d (μ j) (ν j)) i hpos
  have hsum : ∑ i : Fin m, ENNReal.ofReal (α i) * d (μ i) (ν i) ^ p ≤ B ^ p := by
    calc ∑ i : Fin m, ENNReal.ofReal (α i) * d (μ i) (ν i) ^ p
        ≤ ∑ i : Fin m, ENNReal.ofReal (α i) * B ^ p :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin m, ENNReal.ofReal (α i)) * B ^ p := (Finset.sum_mul ..).symm
      _ = B ^ p := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα_nn i), hα_sum, ENNReal.ofReal_one,
            one_mul]
  have hrpow := (hpconv m α hα_nn hα_sum μ ν).trans hsum
  exact (ENNReal.rpow_le_rpow_iff hp0).mp hrpow

/-- Left-convolution regularity follows from right-convolution regularity via commutativity of
convolution on `ℝ`. -/
lemma IsRegularMetric.conv_left {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hreg : IsRegularMetric d) (ϑ μ ν : ProbabilityMeasure ℝ) :
    d (convProb ϑ μ) (convProb ϑ ν) ≤ d μ ν := by
  have h1 : convProb ϑ μ = convProb μ ϑ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [Measure.conv_comm]
  have h2 : convProb ϑ ν = convProb ν ϑ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [Measure.conv_comm]
  rw [h1, h2]
  exact hreg μ ν ϑ

namespace DistributionalMDP

section Contraction

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma dbo_eq_mixProb (η : S → ProbabilityMeasure ℝ) (s : S) :
    ∃ (e : Fin (Fintype.card (A × S)) ≃ A × S)
      (α : Fin (Fintype.card (A × S)) → ℝ)
      (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1),
      (∀ i, α i = mdp.transitionWeight s (e i).1 (e i).2) ∧
      mdp.dbo η s = mixProb α hα_nn hα_sum
        (fun i ↦ convProb (mdp.r s (e i).1 (e i).2) (scaleProb mdp.γ (η (e i).2))) := by
  let e : Fin (Fintype.card (A × S)) ≃ A × S := (Fintype.equivFin (A × S)).symm
  let α : Fin (Fintype.card (A × S)) → ℝ := fun i ↦ mdp.transitionWeight s (e i).1 (e i).2
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ mdp.transitionWeight_nonneg s (e i).1 (e i).2
  have hα_sum : ∑ i, α i = 1 := by
    calc ∑ i, α i = ∑ p : A × S, mdp.transitionWeight s p.1 p.2 :=
          Equiv.sum_comp e (fun p : A × S ↦ mdp.transitionWeight s p.1 p.2)
      _ = ∑ a : A, ∑ s' : S, mdp.transitionWeight s a s' := Fintype.sum_prod_type _
      _ = 1 := mdp.sum_transitionWeight s
  refine ⟨e, α, hα_nn, hα_sum, fun _ ↦ rfl, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [dbo_apply_measure, coe_mixProb]
  simp only [α, ofReal_transitionWeight, coe_convProb, coe_scaleProb]
  symm
  let f : A × S → Measure ℝ := fun p ↦
    mdp.transitionEWeight s p.1 p.2 •
      ((mdp.r s p.1 p.2 : Measure ℝ) ∗ (η p.2 : Measure ℝ).map (fun y ↦ mdp.γ * y))
  calc ∑ i, f (e i) = ∑ p : A × S, f p := Equiv.sum_comp e f
    _ = ∑ a : A, ∑ s' : S, f (a, s') := Fintype.sum_prod_type f

/-- **Theorem 5 (`thm:hom`, `eq:contraction`, $\infty$-convex version)**: If $d$ is
$c$-homogeneous, regular, and $\infty$-convex, then $\mathcal{T}$ is a $\gamma^c$-contraction with
respect to $\bar{d}$ on $\mathscr{P}(\mathbb{R})^{\mathcal{S}}$. -/
theorem stateSupDist_dbo_le_of_isInfConvex {c : ℝ}
    {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    (η η' : S → ProbabilityMeasure ℝ) :
    stateSupDist d (mdp.dbo η) (mdp.dbo η') ≤
      ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d η η' := by
  rw [stateSupDist_le_iff]
  intro s
  obtain ⟨e, α, hα_nn, hα_sum, hα_eq, hdbo_η⟩ := mdp.dbo_eq_mixProb η s
  obtain ⟨e', α', hα'_nn, hα'_sum, _, hdbo_η'⟩ := mdp.dbo_eq_mixProb η' s
  have heq : mixProb α' hα'_nn hα'_sum
      (fun i ↦ convProb (mdp.r s (e' i).1 (e' i).2) (scaleProb mdp.γ (η' (e' i).2))) =
      mixProb α hα_nn hα_sum
      (fun i ↦ convProb (mdp.r s (e i).1 (e i).2) (scaleProb mdp.γ (η' (e i).2))) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hdbo_η', dbo_apply_measure, coe_mixProb]
    simp_rw [hα_eq, ofReal_transitionWeight, coe_convProb, coe_scaleProb]
    let g : A × S → Measure ℝ := fun p ↦
      mdp.transitionEWeight s p.1 p.2 •
        ((mdp.r s p.1 p.2 : Measure ℝ) ∗ (η' p.2 : Measure ℝ).map (fun y ↦ mdp.γ * y))
    exact ((Equiv.sum_comp e g).trans (Fintype.sum_prod_type g)).symm
  rw [hdbo_η, hdbo_η', heq]
  refine (hinf _ α hα_nn hα_sum _ _).trans (iSup₂_le fun i _ ↦ ?_)
  calc d (convProb (mdp.r s (e i).1 (e i).2) (scaleProb mdp.γ (η (e i).2)))
          (convProb (mdp.r s (e i).1 (e i).2) (scaleProb mdp.γ (η' (e i).2)))
      ≤ d (scaleProb mdp.γ (η (e i).2)) (scaleProb mdp.γ (η' (e i).2)) :=
        hreg.conv_left _ _ _
    _ = ENNReal.ofReal (mdp.γ ^ c) * d (η (e i).2) (η' (e i).2) :=
        hhom mdp.γ mdp.γ_nonneg mdp.γ_lt_one.le _ _
    _ ≤ ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d η η' :=
        mul_le_mul_right (le_stateSupDist d η η' (e i).2) _

/-- **Theorem 5 (`thm:hom`, `eq:contraction`)**: If $d$ is $c$-homogeneous, regular, and convex,
then $\mathcal{T}$ is a $\gamma^c$-contraction with respect to $\bar{d}$. -/
theorem stateSupDist_dbo_le {c : ℝ}
    {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hconv : IsConvexMetric d)
    (η η' : S → ProbabilityMeasure ℝ) :
    stateSupDist d (mdp.dbo η) (mdp.dbo η') ≤
      ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d η η' :=
  mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hconv.isInfConvex η η'

/-- **Theorem 5(i) (`thm:hom`, $\infty$-convex version)**: Under `(A1)` and a $c$-homogeneous,
regular, $\infty$-convex metric $d$,
$\bar{d}(\mathcal{T}^{\circ n} \eta, \eta^*) \le \gamma^{c n} \bar{d}(\eta, \eta^*)$. -/
theorem stateSupDist_dbo_iterate_returnDist_le_of_isInfConvex {c : ℝ}
    {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hinf : IsInfConvex d) (η : S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (mdp.dbo^[n] η) mdp.returnDist ≤
      ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η mdp.returnDist := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc stateSupDist d (mdp.dbo (mdp.dbo^[n] η)) mdp.returnDist
        = stateSupDist d (mdp.dbo (mdp.dbo^[n] η)) (mdp.dbo mdp.returnDist) := by
          rw [mdp.dbo_returnDist hA1]
      _ ≤ ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d (mdp.dbo^[n] η) mdp.returnDist :=
          mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hinf _ _
      _ ≤ ENNReal.ofReal (mdp.γ ^ c) *
            (ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η mdp.returnDist) :=
          mul_le_mul_right ih _
      _ = ENNReal.ofReal (mdp.γ ^ (c * ((n + 1 : ℕ) : ℝ))) * stateSupDist d η mdp.returnDist := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg mdp.γ_nonneg c),
            ← Real.rpow_add mdp.γ_pos, Nat.cast_add, Nat.cast_one]
          ring_nf

/-- **Theorem 5(i) (`thm:hom`)**: Under `(A1)` and a $c$-homogeneous, regular, convex metric $d$,
$\bar{d}(\mathcal{T}^{\circ n} \eta, \eta^*) \le \gamma^{c n} \bar{d}(\eta, \eta^*)$. -/
theorem stateSupDist_dbo_iterate_returnDist_le {c : ℝ}
    {d : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ≥0∞}
    (hA1 : mdp.HasLogMoment) (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d)
    (hconv : IsConvexMetric d) (η : S → ProbabilityMeasure ℝ) (n : ℕ) :
    stateSupDist d (mdp.dbo^[n] η) mdp.returnDist ≤
      ENNReal.ofReal (mdp.γ ^ (c * (n : ℝ))) * stateSupDist d η mdp.returnDist :=
  mdp.stateSupDist_dbo_iterate_returnDist_le_of_isInfConvex hA1 hhom hreg hconv.isInfConvex η n

/-- **Theorem 5(ii) (`thm:hom`, $\infty$-convex version)**: If $\bar{d}(\eta, \eta^*) < \infty$,
then $\bar{d}(\eta, \eta^*) \le \bar{d}(\eta, \mathcal{T}\eta) / (1 - \gamma^c)$. -/
theorem stateSupDist_returnDist_le_div_of_isInfConvex {c : ℝ} (hc : 0 < c)
    (d : AnalysisMetric) (hA1 : mdp.HasLogMoment)
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    (η : S → ProbabilityMeasure ℝ) (hfin : stateSupDist d η mdp.returnDist ≠ ∞) :
    stateSupDist d η mdp.returnDist ≤
      stateSupDist d η (mdp.dbo η) / ENNReal.ofReal (1 - mdp.γ ^ c) := by
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  have hγc_nn : 0 ≤ mdp.γ ^ c := Real.rpow_nonneg mdp.γ_nonneg c
  have h1_pos : 0 < 1 - mdp.γ ^ c := sub_pos.mpr hγc_lt
  have htri : stateSupDist d η mdp.returnDist ≤
      stateSupDist d η (mdp.dbo η) +
        ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d η mdp.returnDist := by
    calc stateSupDist d η mdp.returnDist
        ≤ stateSupDist d η (mdp.dbo η) + stateSupDist d (mdp.dbo η) mdp.returnDist :=
          d.stateSupDist_triangle η (mdp.dbo η) mdp.returnDist
      _ = stateSupDist d η (mdp.dbo η) + stateSupDist d (mdp.dbo η) (mdp.dbo mdp.returnDist) := by
          rw [mdp.dbo_returnDist hA1]
      _ ≤ stateSupDist d η (mdp.dbo η) +
            ENNReal.ofReal (mdp.γ ^ c) * stateSupDist d η mdp.returnDist :=
          add_le_add le_rfl (mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hinf η mdp.returnDist)
  by_cases htop : stateSupDist d η (mdp.dbo η) = ∞
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr h1_pos))
      (Or.inl ENNReal.ofReal_ne_top)]
    have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨htop, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩) htri
    rw [ENNReal.toReal_add htop (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hγc_nn] at hR
    have hmul : (stateSupDist d η mdp.returnDist).toReal * (1 - mdp.γ ^ c) ≤
        (stateSupDist d η (mdp.dbo η)).toReal := by linarith
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hmul

/-- **Theorem 5(ii) (`thm:hom`)**: If $\bar{d}(\eta, \eta^*) < \infty$, then
$\bar{d}(\eta, \eta^*) \le \bar{d}(\eta, \mathcal{T}\eta) / (1 - \gamma^c)$. -/
theorem stateSupDist_returnDist_le_div {c : ℝ} (hc : 0 < c)
    (d : AnalysisMetric) (hA1 : mdp.HasLogMoment)
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hconv : IsConvexMetric d)
    (η : S → ProbabilityMeasure ℝ) (hfin : stateSupDist d η mdp.returnDist ≠ ∞) :
    stateSupDist d η mdp.returnDist ≤
      stateSupDist d η (mdp.dbo η) / ENNReal.ofReal (1 - mdp.γ ^ c) :=
  mdp.stateSupDist_returnDist_le_div_of_isInfConvex hc d hA1 hhom hreg hconv.isInfConvex η hfin

/-- Remark following Theorem 5 (`(A1.d)` invariance): if all immediate reward laws belong to
$\mathscr{P}_d(\mathbb{R})$ for a $c$-homogeneous, regular, $\infty$-convex metric $d$, then
$\mathcal{T}$ maps $\mathscr{P}_d(\mathbb{R})^{\mathcal{S}}$ into itself. -/
theorem inMetricSpace_dbo_of_rewards {c : ℝ} (d : AnalysisMetric)
    (hhom : IsCHomogeneous c d) (hreg : IsRegularMetric d) (hinf : IsInfConvex d)
    (hr : ∀ s a s', inMetricSpace d (mdp.r s a s'))
    {η : S → ProbabilityMeasure ℝ} (hη : ∀ s, inMetricSpace d (η s)) (s : S) :
    inMetricSpace d (mdp.dbo η s) := by
  rw [inMetricSpace_iff]
  let z0 : S → ProbabilityMeasure ℝ := fun _ ↦ diracProb 0
  have h1 : d (mdp.dbo η s) (mdp.dbo z0 s) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      ((le_stateSupDist d (mdp.dbo η) (mdp.dbo z0) s).trans
        (mdp.stateSupDist_dbo_le_of_isInfConvex hhom hreg hinf η z0))
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [ne_eq, stateSupDist_def, Finset.sup_eq_top_iff]
    push Not
    intro s' _
    exact hη s'
  have h2 : d (mdp.dbo z0 s) (diracProb 0) ≠ ∞ := by
    obtain ⟨e, α, hα_nn, hα_sum, _, hdbo⟩ := mdp.dbo_eq_mixProb z0 s
    have hz0_eq : diracProb 0 = mixProb α hα_nn hα_sum (fun _ ↦ diracProb 0) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_mixProb, coe_diracProb]
      simp only [← Finset.sum_smul]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα_nn i), hα_sum, ENNReal.ofReal_one, one_smul]
    have hconv_z0 : ∀ i,
        convProb (mdp.r s (e i).1 (e i).2) (scaleProb mdp.γ (z0 (e i).2)) =
          mdp.r s (e i).1 (e i).2 := by
      intro i
      apply ProbabilityMeasure.toMeasure_injective
      simp [z0, Measure.map_dirac' (f := fun x : ℝ ↦ mdp.γ * x) (by fun_prop)]
    rw [hdbo, hz0_eq]
    refine ne_top_of_le_ne_top ?_ (hinf _ α hα_nn hα_sum _ _)
    have hsup_le : (⨆ (i : Fin (Fintype.card (A × S))) (_ : 0 < α i),
        d (convProb (mdp.r s (e i).1 (e i).2) (scaleProb mdp.γ (z0 (e i).2))) (diracProb 0)) ≤
        Finset.univ.sup (fun i ↦ d (mdp.r s (e i).1 (e i).2) (diracProb 0)) := by
      refine iSup₂_le fun i _ ↦ ?_
      rw [hconv_z0 i]
      exact Finset.le_sup (f := fun j ↦ d (mdp.r s (e j).1 (e j).2) (diracProb 0))
        (Finset.mem_univ i)
    refine ne_top_of_le_ne_top ?_ hsup_le
    rw [ne_eq, Finset.sup_eq_top_iff]
    push Not
    intro i _
    exact hr s (e i).1 (e i).2
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (d.triangle (mdp.dbo η s) (mdp.dbo z0 s) (diracProb 0))

end Contraction

end DistributionalMDP

/-! ### 3. Wasserstein, Birnbaum–Orlicz, and Kolmogorov–Smirnov Metrics -/

/-- The Kantorovich optimal-transport $\beta$-Wasserstein distance ($\beta \in (0, \infty)$) on
`ProbabilityMeasure ℝ`, uniting $\inf_{\pi \in \Pi(\mu, \nu)} \int |x - y|^\beta\,d\pi$ for
$\beta \in (0, 1)$ with `TauCeti.wassersteinEDist (ENNReal.ofReal β)` for $\beta \ge 1$. -/
def wOT (β : ℝ) (μ ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  if β < 1 then
    TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β) (μ : Measure ℝ) (ν : Measure ℝ)
  else
    TauCeti.wassersteinEDist (ENNReal.ofReal β) (μ : Measure ℝ) (ν : Measure ℝ)

lemma wOT_def (β : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν =
      if β < 1 then
        TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β) (μ : Measure ℝ) (ν : Measure ℝ)
      else
        TauCeti.wassersteinEDist (ENNReal.ofReal β) (μ : Measure ℝ) (ν : Measure ℝ) := by
  unfold wOT
  rfl

lemma wOT_of_lt_one {β : ℝ} (hβ1 : β < 1) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν =
      TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
        (μ : Measure ℝ) (ν : Measure ℝ) := by
  rw [wOT_def, ite_eq_left hβ1]

lemma wOT_of_one_le {β : ℝ} (hβ1 : 1 ≤ β) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν =
      TauCeti.wassersteinEDist (ENNReal.ofReal β) (μ : Measure ℝ) (ν : Measure ℝ) := by
  rw [wOT_def, ite_eq_right (not_lt.mpr hβ1)]

/-- Unified transport-cost representation: for every $\beta > 0$,
`wOT β μ ν ^ max 1 β = transportCost (edist ^ β) μ ν`. -/
theorem wOT_rpow_max_eq_transportCost {β : ℝ} (hβ : 0 < β) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν ^ max (1 : ℝ) β =
      TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
        (μ : Measure ℝ) (ν : Measure ℝ) := by
  rcases lt_or_ge β 1 with hlt | hge
  · rw [wOT_of_lt_one hlt, max_eq_left hlt.le, ENNReal.rpow_one]
  · have hp0 : ENNReal.ofReal β ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hβ
    have hptop : ENNReal.ofReal β ≠ ∞ := ENNReal.ofReal_ne_top
    rw [wOT_of_one_le hge, max_eq_right hge]
    simpa [ENNReal.toReal_ofReal hβ.le] using
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hptop
        (μ : Measure ℝ) (ν : Measure ℝ)

theorem wOT_eq_transportCost_rpow {β : ℝ} (hβ : 0 < β) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν =
      TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
        (μ : Measure ℝ) (ν : Measure ℝ) ^ (1 / max (1 : ℝ) β) := by
  have hm_pos : (0 : ℝ) < max 1 β := lt_of_lt_of_le zero_lt_one (le_max_left 1 β)
  rw [← wOT_rpow_max_eq_transportCost hβ, ← ENNReal.rpow_mul,
    mul_one_div_cancel hm_pos.ne', ENNReal.rpow_one]

/-- Every coupling of $\mu$ and $\nu$ bounds `wOT β μ ν ^ max 1 β`. -/
theorem wOT_rpow_max_le_lintegral {β : ℝ} (hβ : 0 < β) {μ ν : ProbabilityMeasure ℝ}
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π (μ : Measure ℝ) (ν : Measure ℝ)) :
    wOT β μ ν ^ max (1 : ℝ) β ≤ ∫⁻ z, edist z.1 z.2 ^ β ∂π := by
  rw [wOT_rpow_max_eq_transportCost hβ]
  exact TauCeti.transportCost_le_lintegral hπ _

/-- For $\beta \ge 1$, `wOT` coincides with the quantile $L^\beta(0, 1)$ distance. -/
theorem wOT_eq_lintegral_quantile_sub {β : ℝ} (hβ1 : 1 ≤ β) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν =
      (∫⁻ u in Ioo (0 : ℝ) 1,
        ‖(μ : Measure ℝ).quantile u - (ν : Measure ℝ).quantile u‖ₑ ^ β) ^ (1 / β) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hβ1)]
  rw [wOT_of_one_le hβ1,
    TauCeti.wassersteinEDist_eq_lintegral_rpow_enorm_quantile_sub hp1 ENNReal.ofReal_ne_top]
  simp [ENNReal.toReal_ofReal (zero_le_one.trans hβ1)]

/-- The paper's quantile-integral functional (`\label{sec:metrics}`, p. 6):
$w_{\mathrm{quant},\beta}(\mu, \nu) =
(\int_0^1 |F_\mu^{-1}(u) - F_\nu^{-1}(u)|^\beta\,du)^{1 / (1 \vee \beta)}$.
Coincides with `wOT β` for $\beta \ge 1$ and upper-bounds `wOT β` for $\beta \in (0, 1)$. -/
def wQuant (β : ℝ) (μ ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  (∫⁻ u in Ioo (0 : ℝ) 1,
    ‖(μ : Measure ℝ).quantile u - (ν : Measure ℝ).quantile u‖ₑ ^ β) ^ (1 / max (1 : ℝ) β)

lemma wQuant_def (β : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    wQuant β μ ν =
      (∫⁻ u in Ioo (0 : ℝ) 1,
        ‖(μ : Measure ℝ).quantile u - (ν : Measure ℝ).quantile u‖ₑ ^ β) ^ (1 / max (1 : ℝ) β) := by
  unfold wQuant
  rfl

lemma wQuant_of_lt_one {β : ℝ} (hβ1 : β < 1) (μ ν : ProbabilityMeasure ℝ) :
    wQuant β μ ν =
      ∫⁻ u in Ioo (0 : ℝ) 1,
        ‖(μ : Measure ℝ).quantile u - (ν : Measure ℝ).quantile u‖ₑ ^ β := by
  rw [wQuant_def, max_eq_left hβ1.le, div_one, ENNReal.rpow_one]

lemma wQuant_eq_wOT_of_one_le {β : ℝ} (hβ1 : 1 ≤ β) (μ ν : ProbabilityMeasure ℝ) :
    wQuant β μ ν = wOT β μ ν := by
  rw [wQuant_def, max_eq_right hβ1, wOT_eq_lintegral_quantile_sub hβ1]

/-- For every $\beta > 0$, the Kantorovich optimal-transport metric is bounded above by the
monotone-coupling quantile integral: `wOT β μ ν ≤ wQuant β μ ν`. -/
theorem wOT_le_wQuant {β : ℝ} (hβ : 0 < β) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν ≤ wQuant β μ ν := by
  rw [wOT_eq_transportCost_rpow hβ, wQuant_def]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hq : Measurable fun t : ℝ ↦
      ((μ : Measure ℝ).quantile t, (ν : Measure ℝ).quantile t) := by fun_prop
  have hcost : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β := by fun_prop
  refine (TauCeti.transportCost_le_lintegral
    ((μ : Measure ℝ).isCoupling_quantileCoupling (ν : Measure ℝ)) _).trans_eq ?_
  rw [Measure.quantileCoupling_def, lintegral_map hcost hq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp [eDist_eq_eNorm_sub]

/-- At a Dirac basepoint $\delta_z$, `wOT` and `wQuant` coincide for all $\beta > 0$. -/
theorem wOT_diracProb_right_eq_lintegral {β : ℝ} (hβ : 0 < β)
    (μ : ProbabilityMeasure ℝ) (z : ℝ) :
    wOT β μ (diracProb z) =
      (∫⁻ x : ℝ, edist x z ^ β ∂(μ : Measure ℝ)) ^ (1 / max (1 : ℝ) β) := by
  rw [wOT_eq_transportCost_rpow hβ, coe_diracProb,
    TauCeti.transportCost_dirac_right (by fun_prop)]

theorem wOT_eq_zero_iff {β : ℝ} (hβ : 0 < β) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν = 0 ↔ μ = ν := by
  rcases lt_or_ge β 1 with hlt | hge
  · rw [wOT_of_lt_one hlt]
    constructor
    · intro h0
      obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
        (μ : Measure ℝ) (ν : Measure ℝ) β
      have hint : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ β ∂π = 0 := hπ.lintegral_eq.trans h0
      have hae0 : (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β) =ᵐ[π] 0 :=
        (lintegral_eq_zero_iff (by fun_prop)).mp hint
      have hdiag : (Prod.fst : ℝ × ℝ → ℝ) =ᵐ[π] Prod.snd := by
        filter_upwards [hae0] with z hz
        change edist z.1 z.2 ^ β = 0 at hz
        have hed : edist z.1 z.2 = 0 := by
          rcases ENNReal.rpow_eq_zero_iff.mp hz with ⟨h, _⟩ | ⟨htop, hneg⟩
          · exact h
          · linarith
        exact (edist_eq_zero.mp hed)
      apply ProbabilityMeasure.toMeasure_injective
      rw [← hπ.toIsCoupling.fst_eq, ← hπ.toIsCoupling.snd_eq,
        Measure.fst, Measure.snd, Measure.map_congr hdiag]
    · rintro rfl
      refine le_antisymm ?_ (zero_le ..)
      refine (TauCeti.transportCost_le_lintegral
        (TauCeti.isCoupling_graphPlan_id (μ : Measure ℝ)) _).trans_eq ?_
      rw [TauCeti.graphPlan_def, lintegral_map (by fun_prop) (by fun_prop)]
      simp [hβ]
  · rw [wOT_of_one_le hge,
      TauCeti.wassersteinEDist_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hβ)
        ENNReal.ofReal_ne_top]
    exact ProbabilityMeasure.toMeasure_injective.eq_iff

theorem wOT_symm (β : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν = wOT β ν μ := by
  by_cases hlt : β < 1
  · rw [wOT_of_lt_one hlt, wOT_of_lt_one hlt]
    exact TauCeti.transportCost_comm (fun z ↦ by simp [edist_comm]) _ _
  · rw [wOT_of_one_le (not_lt.mp hlt), wOT_of_one_le (not_lt.mp hlt)]
    exact TauCeti.wassersteinEDist_comm measurable_edist _ _ _

theorem wOT_triangle {β : ℝ} (hβ : 0 < β) (μ ν ζ : ProbabilityMeasure ℝ) :
    wOT β μ ζ ≤ wOT β μ ν + wOT β ν ζ := by
  rcases lt_or_ge β 1 with hlt | hge
  · rw [wOT_of_lt_one hlt, wOT_of_lt_one hlt, wOT_of_lt_one hlt]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum ↦ ?_
    have hfin1 : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
        (μ : Measure ℝ) (ν : Measure ℝ) < ∞ :=
      lt_of_le_of_lt le_self_add hsum
    have hfin2 : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
        (ν : Measure ℝ) (ζ : Measure ℝ) < ∞ :=
      lt_of_le_of_lt le_add_self hsum
    have hδ : (ε / 2 : ℝ≥0∞) ≠ 0 := by simp [hε.ne']
    obtain ⟨π₁, hπ₁, hc₁⟩ := TauCeti.transportCost_lt_iff.mp
      (ENNReal.lt_add_right hfin1.ne hδ)
    obtain ⟨π₂, hπ₂, hc₂⟩ := TauCeti.transportCost_lt_iff.mp
      (ENNReal.lt_add_right hfin2.ne hδ)
    have : IsFiniteMeasure π₂ := hπ₂.isFiniteMeasure
    obtain ⟨γ, hγ₁, hγ₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁ π₂
      (hπ₁.snd_eq.trans hπ₂.fst_eq.symm)
    have hcoup : TauCeti.IsCoupling (γ.map (Prod.map id Prod.snd))
        (μ : Measure ℝ) (ζ : Measure ℝ) :=
      ⟨(MeasureTheory.Measure.fst_map_prodMap_id_snd hγ₁).trans hπ₁.fst_eq,
        (MeasureTheory.Measure.snd_map_prodMap_id_snd hγ₂).trans hπ₂.snd_eq⟩
    calc TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
            (μ : Measure ℝ) (ζ : Measure ℝ)
        ≤ ∫⁻ q, edist q.1 q.2 ^ β ∂(γ.map (Prod.map id Prod.snd)) :=
          TauCeti.transportCost_le_lintegral hcoup _
      _ ≤ (∫⁻ w, edist w.1 w.2 ^ β ∂π₁) + ∫⁻ v, edist v.1 v.2 ^ β ∂π₂ :=
          MeasureTheory.lintegral_map_prodMap_id_snd_le hγ₁ hγ₂ (by fun_prop) (by fun_prop)
            fun x y z ↦ (ENNReal.rpow_le_rpow (edist_triangle x y z) hβ.le).trans
              (ENNReal.rpow_add_le_add_rpow _ _ hβ.le hlt.le)
      _ ≤ (TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
            (μ : Measure ℝ) (ν : Measure ℝ) + ε / 2) +
          (TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
            (ν : Measure ℝ) (ζ : Measure ℝ) + ε / 2) :=
          add_le_add hc₁.le hc₂.le
      _ = TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
            (μ : Measure ℝ) (ν : Measure ℝ) +
          TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ β)
            (ν : Measure ℝ) (ζ : Measure ℝ) + ε := by
          rw [add_add_add_comm, ENNReal.add_halves]
  · rw [wOT_of_one_le hge, wOT_of_one_le hge, wOT_of_one_le hge]
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β := by
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hβ.le]
    exact TauCeti.wassersteinEDist_triangle measurable_edist hp1 _ _ _

/-- `wOT β` packaged as an `AnalysisMetric` for $\beta \in (0, \infty)$. -/
def wOTMetric (β : ℝ) (hβ : 0 < β) : AnalysisMetric where
  dist := wOT β
  eq_zero_iff := wOT_eq_zero_iff hβ
  symm := wOT_symm β
  triangle := wOT_triangle hβ

@[simp]
lemma wOTMetric_apply (β : ℝ) (hβ : 0 < β) (μ ν : ProbabilityMeasure ℝ) :
    wOTMetric β hβ μ ν = wOT β μ ν := by
  unfold wOTMetric
  rfl

/-- Domain characterization (`\label{sec:metrics}`, p. 6):
$\mathscr{P}_{w_\beta}(\mathbb{R}) = \mathscr{P}_\beta(\mathbb{R})$ for $\beta \in (0, \infty)$. -/
theorem inMetricSpace_wOT_iff {β : ℝ} (hβ : 0 < β) (μ : ProbabilityMeasure ℝ) :
    inMetricSpace (wOT β) μ ↔ TauCeti.HasFiniteMoment (ENNReal.ofReal β) (μ : Measure ℝ) := by
  have hp0 : ENNReal.ofReal β ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hβ
  have hptop : ENNReal.ofReal β ≠ ∞ := ENNReal.ofReal_ne_top
  have hm_pos : (0 : ℝ) < 1 / max (1 : ℝ) β := by positivity
  rw [inMetricSpace_iff, wOT_symm,
    TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hptop (0 : ℝ),
    ENNReal.toReal_ofReal hβ.le, wOT_eq_transportCost_rpow hβ, coe_diracProb,
    TauCeti.transportCost_dirac_left (by fun_prop), ne_eq, ENNReal.rpow_eq_top_iff]
  dsimp only
  constructor
  · intro hne hint
    exact hne (Or.inr ⟨hint, hm_pos⟩)
  · rintro hint (⟨_, hneg⟩ | ⟨h, _⟩)
    · linarith
    · exact hint h

/-- Homogeneity of `wOT β` (`\label{thm:hom}`, lines 361–363): `wOT β` is
$\min\{1, \beta\}$-homogeneous for all $\beta \in (0, \infty)$. -/
theorem isCHomogeneous_wOT {β : ℝ} (hβ : 0 < β) :
    IsCHomogeneous (min 1 β) (wOT β) := by
  rw [isCHomogeneous_def]
  intro γ hγ0 hγ1 μ ν
  rcases hγ0.eq_or_lt with rfl | hγpos
  · have hmin_pos : 0 < min (1 : ℝ) β := lt_min zero_lt_one hβ
    have hmap : ∀ ρ : ProbabilityMeasure ℝ, scaleProb 0 ρ = diracProb 0 := fun ρ ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      simp [Measure.map_const]
    rw [hmap μ, hmap ν, (wOT_eq_zero_iff hβ _ _).mpr rfl, Real.zero_rpow hmin_pos.ne',
      ENNReal.ofReal_zero, zero_mul]
  · have hscale_le : ∀ (a : ℝ) (ha : 0 < a) (ρ₁ ρ₂ : ProbabilityMeasure ℝ),
        wOT β (scaleProb a ρ₁) (scaleProb a ρ₂) ≤
          ENNReal.ofReal (a ^ min (1 : ℝ) β) * wOT β ρ₁ ρ₂ := by
      intro a ha ρ₁ ρ₂
      have hm_pos : (0 : ℝ) < max 1 β := lt_of_lt_of_le zero_lt_one (le_max_left 1 β)
      have hexp : min (1 : ℝ) β * max (1 : ℝ) β = β := by
        rcases lt_or_ge β 1 with hlt | hge
        · rw [min_eq_right hlt.le, max_eq_left hlt.le, mul_one]
        · rw [min_eq_left hge, max_eq_right hge, one_mul]
      rw [← ENNReal.rpow_le_rpow_iff hm_pos, ENNReal.mul_rpow_of_nonneg _ _ hm_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha.le (min (1 : ℝ) β)) hm_pos.le,
        ← Real.rpow_mul ha.le, hexp,
        wOT_rpow_max_eq_transportCost hβ, wOT_rpow_max_eq_transportCost hβ]
      have ha0 : ENNReal.ofReal (a ^ β) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos ha β)
      rw [← TauCeti.transportCost_const_mul ha0 ENNReal.ofReal_ne_top]
      refine TauCeti.le_transportCost fun π hπ ↦ ?_
      have hm : Measurable (fun x : ℝ ↦ a * x) := by fun_prop
      have hcoup : TauCeti.IsCoupling (π.map (Prod.map (fun x ↦ a * x) (fun x ↦ a * x)))
          (scaleProb a ρ₁ : Measure ℝ) (scaleProb a ρ₂ : Measure ℝ) :=
        hπ.map hm hm
      refine (TauCeti.transportCost_le_lintegral hcoup _).trans ?_
      rw [lintegral_map (by fun_prop) (hm.prodMap hm)]
      refine lintegral_mono fun z ↦ ?_
      change edist (a * z.1) (a * z.2) ^ β ≤ ENNReal.ofReal (a ^ β) * edist z.1 z.2 ^ β
      exact le_of_eq (by
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos ha,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha.le (abs_nonneg _)) hβ.le,
          Real.mul_rpow ha.le (abs_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)])
    apply le_antisymm (hscale_le γ hγpos μ ν)
    have hinv_mu : scaleProb γ⁻¹ (scaleProb γ μ) = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_scaleProb, coe_scaleProb, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : ℝ ↦ γ⁻¹ * x) ∘ fun x : ℝ ↦ γ * x) = id := by
        ext x; simp [inv_mul_cancel_left₀ hγpos.ne']
      simp [hcomp]
    have hinv_nu : scaleProb γ⁻¹ (scaleProb γ ν) = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_scaleProb, coe_scaleProb, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : ℝ ↦ γ⁻¹ * x) ∘ fun x : ℝ ↦ γ * x) = id := by
        ext x; simp [inv_mul_cancel_left₀ hγpos.ne']
      simp [hcomp]
    have hrev := hscale_le γ⁻¹ (inv_pos.mpr hγpos) (scaleProb γ μ) (scaleProb γ ν)
    rw [hinv_mu, hinv_nu] at hrev
    calc ENNReal.ofReal (γ ^ min (1 : ℝ) β) * wOT β μ ν
        ≤ ENNReal.ofReal (γ ^ min (1 : ℝ) β) *
            (ENNReal.ofReal (γ⁻¹ ^ min (1 : ℝ) β) * wOT β (scaleProb γ μ) (scaleProb γ ν)) :=
          mul_le_mul_right hrev _
      _ = wOT β (scaleProb γ μ) (scaleProb γ ν) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hγ0 _),
            ← Real.mul_rpow hγ0 (inv_nonneg.mpr hγ0), mul_inv_cancel₀ hγpos.ne',
            Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- Convolution regularity of `wOT β` for all $\beta \in (0, \infty)$. -/
theorem isRegularMetric_wOT {β : ℝ} (hβ : 0 < β) :
    IsRegularMetric (wOT β) := by
  have hm_pos : (0 : ℝ) < max 1 β := lt_max_of_lt_right hβ
  rw [isRegularMetric_def]
  intro μ ν ϑ
  rw [← ENNReal.rpow_le_rpow_iff hm_pos,
    wOT_rpow_max_eq_transportCost hβ, wOT_rpow_max_eq_transportCost hβ]
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  let ζ : Measure (ℝ × ℝ) :=
    (π.prod (ϑ : Measure ℝ)).map (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 + p.2, p.1.2 + p.2))
  have hmeas_pair : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 + p.2, p.1.2 + p.2)) := by fun_prop
  have hcoup : TauCeti.IsCoupling ζ (convProb μ ϑ : Measure ℝ) (convProb ν ϑ : Measure ℝ) := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst hmeas_pair, coe_convProb, Measure.conv]
      have hf : (Prod.fst ∘ fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 + p.2, p.1.2 + p.2)) =
          (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map Prod.fst id := rfl
      rw [hf, ← Measure.map_map measurable_add (measurable_fst.prodMap measurable_id),
        ← Measure.map_prod_map π (ϑ : Measure ℝ) measurable_fst measurable_id,
        ← Measure.fst, hπ.fst_eq]
      simp
    · rw [Measure.snd, Measure.map_map measurable_snd hmeas_pair, coe_convProb, Measure.conv]
      have hf : (Prod.snd ∘ fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 + p.2, p.1.2 + p.2)) =
          (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map Prod.snd id := rfl
      rw [hf, ← Measure.map_map measurable_add (measurable_snd.prodMap measurable_id),
        ← Measure.map_prod_map π (ϑ : Measure ℝ) measurable_snd measurable_id,
        ← Measure.snd, hπ.snd_eq]
      simp
  refine (TauCeti.transportCost_le_lintegral hcoup _).trans ?_
  rw [lintegral_map (by fun_prop) hmeas_pair]
  have heq : (fun x : (ℝ × ℝ) × ℝ ↦ edist (x.1.1 + x.2) (x.1.2 + x.2) ^ β) =
      fun x ↦ edist x.1.1 x.1.2 ^ β := by
    ext x; simp [edist_add_right]
  rw [heq, lintegral_prod _ (by fun_prop)]
  simp [measure_univ]

/-- `wOT β` is $\max\{1, \beta\}$-convex (hence `IsConvexMetric`) for all $\beta \in (0, \infty)$.
-/
theorem isPConvex_wOT {β : ℝ} (hβ : 0 < β) :
    IsPConvex (max 1 β) (wOT β) := by
  rw [isPConvex_def]
  intro m α hα_nn hα_sum μ ν
  simp_rw [wOT_rpow_max_eq_transportCost hβ, coe_mixProb]
  exact (TauCeti.transportCost_finset_sum_le Finset.univ _ _ _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ TauCeti.transportCost_smul ENNReal.ofReal_ne_top _ _ _)

theorem isConvexMetric_wOT {β : ℝ} (hβ : 0 < β) :
    IsConvexMetric (wOT β) :=
  ⟨max 1 β, le_max_left 1 β, isPConvex_wOT hβ⟩

/-- The $\infty$-Wasserstein metric $w_\infty(\mu, \nu)$ on `ProbabilityMeasure ℝ`. -/
def wInfty (μ ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist ∞ (μ : Measure ℝ) (ν : Measure ℝ)

lemma wInfty_def (μ ν : ProbabilityMeasure ℝ) :
    wInfty μ ν = TauCeti.wassersteinEDist ∞ (μ : Measure ℝ) (ν : Measure ℝ) := by
  unfold wInfty; rfl

theorem wInfty_eq_essSup_quantile_sub (μ ν : ProbabilityMeasure ℝ) :
    wInfty μ ν =
      essSup (fun u ↦ ‖(μ : Measure ℝ).quantile u - (ν : Measure ℝ).quantile u‖ₑ)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [wInfty_def, TauCeti.wassersteinEDist_top_eq_essSup_enorm_quantile_sub]

/-- `wInfty` packaged as an `AnalysisMetric`. -/
def wInftyMetric : AnalysisMetric where
  dist := wInfty
  eq_zero_iff μ ν := by
    rw [wInfty_def, TauCeti.wassersteinEDist_top_eq_zero_iff]
    exact ProbabilityMeasure.toMeasure_injective.eq_iff
  symm μ ν := by
    rw [wInfty_def, wInfty_def]
    exact TauCeti.wassersteinEDist_comm measurable_edist ∞ _ _
  triangle μ ν ζ := by
    rw [wInfty_def, wInfty_def, wInfty_def]
    exact TauCeti.wassersteinEDist_triangle measurable_edist le_top _ _ _

@[simp]
lemma wInftyMetric_apply (μ ν : ProbabilityMeasure ℝ) :
    wInftyMetric μ ν = wInfty μ ν := by
  unfold wInftyMetric; rfl

/-- For $\beta \ge 1$, `wOT β μ ν ≤ wInfty μ ν` (`\label{ex:qdp-time}`, p. 8). -/
theorem wOT_le_wInfty {β : ℝ} (hβ1 : 1 ≤ β) (μ ν : ProbabilityMeasure ℝ) :
    wOT β μ ν ≤ wInfty μ ν := by
  rw [wOT_of_one_le hβ1, wInfty_def]
  exact TauCeti.wassersteinEDist_mono_exponent le_top _ _

/-- Domain characterization (`\label{sec:metrics}`, p. 6):
$\mu \in \mathscr{P}_{w_\infty}(\mathbb{R})$ iff $\mu$ has bounded support. -/
theorem inMetricSpace_wInfty_iff (μ : ProbabilityMeasure ℝ) :
    inMetricSpace wInfty μ ↔
      ∃ rmin rmax : ℝ, rmin ≤ rmax ∧ ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc rmin rmax := by
  rw [inMetricSpace_iff, wInfty_def, coe_diracProb,
    TauCeti.wassersteinEDist_dirac_right measurable_edist ∞,
    eLpNorm_exponent_top measurable_edist_left.aestronglyMeasurable]
  constructor
  · intro hfin
    let R : ℝ := (eLpNormEssSup (fun x : ℝ ↦ edist x 0) (μ : Measure ℝ)).toReal
    have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
    refine ⟨-R, R, by linarith, ?_⟩
    have hae := ae_le_eLpNormEssSup (f := fun x : ℝ ↦ edist x 0) (μ := (μ : Measure ℝ))
    filter_upwards [hae] with x hx
    simp only [eNorm_eq_self] at hx
    have habs : |x| ≤ R := by
      have hreal := ENNReal.toReal_mono hfin hx
      rw [edist_dist, Real.dist_eq, sub_zero, ENNReal.toReal_ofReal (abs_nonneg x)] at hreal
      exact hreal
    exact abs_le.mp habs
  · rintro ⟨rmin, rmax, _, hae⟩
    let B : ℝ := max |rmin| |rmax|
    have hle : eLpNormEssSup (fun x : ℝ ↦ edist x 0) (μ : Measure ℝ) ≤ ENNReal.ofReal B := by
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [hae] with x hx
      simp only [eNorm_eq_self, edist_dist, Real.dist_eq, sub_zero]
      refine ENNReal.ofReal_le_ofReal (abs_le.mpr ?_)
      exact ⟨by linarith [hx.1, neg_abs_le rmin, le_max_left |rmin| |rmax|],
        by linarith [hx.2, le_abs_self rmax, le_max_right |rmin| |rmax|]⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- `wInfty` is $1$-homogeneous. -/
theorem isCHomogeneous_wInfty : IsCHomogeneous 1 wInfty := by
  rw [isCHomogeneous_def]
  intro γ hγ0 _ μ ν
  rw [Real.rpow_one]
  rcases hγ0.eq_or_lt with rfl | hγpos
  · have hmap : ∀ ρ : ProbabilityMeasure ℝ, scaleProb 0 ρ = diracProb 0 := fun ρ ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      simp [Measure.map_const]
    rw [hmap μ, hmap ν, wInfty_def, coe_diracProb, TauCeti.wassersteinEDist_self,
      ENNReal.ofReal_zero, zero_mul]
  · have hscale_le : ∀ (a : ℝ) (ha : 0 ≤ a) (ρ₁ ρ₂ : ProbabilityMeasure ℝ),
        wInfty (scaleProb a ρ₁) (scaleProb a ρ₂) ≤ ENNReal.ofReal a * wInfty ρ₁ ρ₂ := by
      intro a ha ρ₁ ρ₂
      rw [wInfty_def, wInfty_def, coe_scaleProb, coe_scaleProb]
      let a' : ℝ≥0 := ⟨a, ha⟩
      have ha'_coe : (a' : ℝ≥0∞) = ENNReal.ofReal a := ENNReal.coe_nnreal_eq a'
      have hlip : LipschitzWith a' (fun x : ℝ ↦ a * x) := by
        intro x y
        rw [ha'_coe]
        simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ha,
          ENNReal.ofReal_mul ha, le_rfl]
      have hres := TauCeti.wassersteinEDist_map_le_mul measurable_edist (by fun_prop) hlip
        (ρ₁ : Measure ℝ) (ρ₂ : Measure ℝ) (p := ∞)
      rwa [ha'_coe] at hres
    apply le_antisymm (hscale_le γ hγ0 μ ν)
    have hinv_mu : scaleProb γ⁻¹ (scaleProb γ μ) = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_scaleProb, coe_scaleProb, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : ℝ ↦ γ⁻¹ * x) ∘ fun x : ℝ ↦ γ * x) = id := by
        ext x; simp [inv_mul_cancel_left₀ hγpos.ne']
      simp [hcomp]
    have hinv_nu : scaleProb γ⁻¹ (scaleProb γ ν) = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_scaleProb, coe_scaleProb, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : ℝ ↦ γ⁻¹ * x) ∘ fun x : ℝ ↦ γ * x) = id := by
        ext x; simp [inv_mul_cancel_left₀ hγpos.ne']
      simp [hcomp]
    have hrev := hscale_le γ⁻¹ (inv_nonneg.mpr hγ0) (scaleProb γ μ) (scaleProb γ ν)
    rw [hinv_mu, hinv_nu] at hrev
    calc ENNReal.ofReal γ * wInfty μ ν
        ≤ ENNReal.ofReal γ * (ENNReal.ofReal γ⁻¹ * wInfty (scaleProb γ μ) (scaleProb γ ν)) :=
          mul_le_mul_right hrev _
      _ = wInfty (scaleProb γ μ) (scaleProb γ ν) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hγ0, mul_inv_cancel₀ hγpos.ne',
            ENNReal.ofReal_one, one_mul]

/-- `wInfty` is regular under convolution. -/
theorem isRegularMetric_wInfty : IsRegularMetric wInfty := by
  rw [isRegularMetric_def]
  intro μ ν ϑ
  rw [wInfty_def, wInfty_def, coe_convProb, coe_convProb]
  exact TauCeti.wassersteinEDist_conv_right_le measurable_edist _ _ _

/-- `wInfty` is $\infty$-convex (`IsInfConvex`). -/
theorem isInfConvex_wInfty : IsInfConvex wInfty := by
  rw [isInfConvex_def]
  intro m α hα_nn hα_sum μ ν
  rw [wInfty_def, TauCeti.wassersteinEDist_top_eq_iSup]
  refine iSup_le fun p ↦ ?_
  by_cases hp0 : (p : ℝ≥0∞) = 0
  · rw [hp0, TauCeti.wassersteinEDist_exponent_zero measurable_edist
      ⟨_, TauCeti.isCoupling_prod
        (mixProb α hα_nn hα_sum μ : Measure ℝ) (mixProb α hα_nn hα_sum ν : Measure ℝ)⟩]
    exact zero_le ..
  · let B : ℝ≥0∞ := ⨆ (i : Fin m) (_ : 0 < α i), wInfty (μ i) (ν i)
    have hpr : 0 < (p : ℝ) := by
      have : (0 : ℝ≥0) < p := pos_iff_ne_zero.mpr fun h ↦ hp0 (by simp [h])
      exact_mod_cast this
    rw [coe_mixProb, coe_mixProb, ← ENNReal.rpow_le_rpow_iff hpr]
    have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le measurable_edist hp0
      ENNReal.coe_ne_top Finset.univ (a := fun i ↦ ENNReal.ofReal (α i))
      (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun i ↦ (μ i : Measure ℝ)) (fun i ↦ (ν i : Measure ℝ))
    rw [ENNReal.coe_toReal] at hmix
    refine hmix.trans ?_
    have hterm : ∀ i : Fin m,
        ENNReal.ofReal (α i) *
            TauCeti.wassersteinEDist p (μ i : Measure ℝ) (ν i : Measure ℝ) ^ (p : ℝ) ≤
          ENNReal.ofReal (α i) * B ^ (p : ℝ) := by
      intro i
      rcases (hα_nn i).eq_or_lt with h0 | hpos
      · simp [← h0]
      · gcongr
        exact (TauCeti.wassersteinEDist_mono_exponent le_top _ _).trans
          (le_iSup₂ (f := fun j (_ : 0 < α j) ↦ wInfty (μ j) (ν j)) i hpos)
    calc ∑ i : Fin m, ENNReal.ofReal (α i) *
            TauCeti.wassersteinEDist p (μ i : Measure ℝ) (ν i : Measure ℝ) ^ (p : ℝ)
        ≤ ∑ i : Fin m, ENNReal.ofReal (α i) * B ^ (p : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin m, ENNReal.ofReal (α i)) * B ^ (p : ℝ) := (Finset.sum_mul ..).symm
      _ = B ^ (p : ℝ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα_nn i), hα_sum, ENNReal.ofReal_one,
            one_mul]

/-- The Birnbaum–Orlicz distance $\ell_\beta(\mu, \nu)$ ($\beta \in (0, \infty)$,
`\label{sec:metrics}`, p. 6):
$\ell_\beta(\mu, \nu) =
(\int_{-\infty}^\infty |F_\mu(x) - F_\nu(x)|^\beta\,dx)^{1 / (1 \vee \beta)}$. -/
def lBeta (β : ℝ) (μ ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  (∫⁻ x : ℝ, ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ ^ β) ^ (1 / max (1 : ℝ) β)

lemma lBeta_def (β : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    lBeta β μ ν =
      (∫⁻ x : ℝ, ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ ^ β) ^
        (1 / max (1 : ℝ) β) := by
  unfold lBeta; rfl

lemma lBeta_of_one_le {β : ℝ} (hβ1 : 1 ≤ β) (μ ν : ProbabilityMeasure ℝ) :
    lBeta β μ ν =
      (∫⁻ x : ℝ, ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ ^ β) ^ (1 / β) := by
  rw [lBeta_def, max_eq_right hβ1]

lemma lBeta_eq_eLpNorm {β : ℝ} (hβ1 : 1 ≤ β) (μ ν : ProbabilityMeasure ℝ) :
    lBeta β μ ν =
      eLpNorm (fun x : ℝ ↦ cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x)
        (ENNReal.ofReal β) volume := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have hp0 : ENNReal.ofReal β ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hβ0
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x) volume :=
    ((monotone_cdf _).measurable.sub (monotone_cdf _).measurable).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hβ0.le, lBeta_of_one_le hβ1]

/-- Identity $\ell_1 = w_1$ (`\label{sec:metrics}`, p. 6). -/
theorem lBeta_one_eq_wOT_one (μ ν : ProbabilityMeasure ℝ) :
    lBeta 1 μ ν = wOT 1 μ ν := by
  rw [lBeta_of_one_le le_rfl, div_one, ENNReal.rpow_one, wOT_of_one_le le_rfl,
    ENNReal.ofReal_one, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  simp

theorem lBeta_eq_zero_iff {β : ℝ} (hβ : 0 < β) (μ ν : ProbabilityMeasure ℝ) :
    lBeta β μ ν = 0 ↔ μ = ν := by
  rw [lBeta_def]
  constructor
  · intro h0
    have hint : (∫⁻ x : ℝ, ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ ^ β) = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h, _⟩ | ⟨_, hneg⟩
      · exact h
      · have : (0 : ℝ) < 1 / max (1 : ℝ) β := by positivity
        linarith
    have hmeas : Measurable
        (fun x : ℝ ↦ ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ ^ β) :=
      (((monotone_cdf _).measurable.sub (monotone_cdf _).measurable).eNorm).pow_const β
    have hae := (lintegral_eq_zero_iff hmeas).mp hint
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.eq_of_cdf
    ext t
    by_contra hne
    have hpos : 0 < |cdf (μ : Measure ℝ) t - cdf (ν : Measure ℝ) t| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hcont : ContinuousWithinAt
        (fun x : ℝ ↦ |cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x|) (Ici t) t :=
      (((cdf (μ : Measure ℝ)).right_continuous t).sub
        ((cdf (ν : Measure ℝ)).right_continuous t)).abs
    have hev := hcont.eventually (eventually_gt_nhds (half_lt_self hpos))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hsub : Ioo t (t + δ) ⊆
        {x : ℝ | ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ ^ β ≠ 0} := by
      intro x hx
      have hdist : dist x t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        linarith [hx.2]
      have hgt := hball hdist hx.1.le
      simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.rpow_eq_zero_iff, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_eq_zero, ENNReal.ofReal_ne_top, false_and, or_false, not_and]
      intro habs
      linarith [half_pos hpos]
    have hvol0 : volume (Ioo t (t + δ)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith
  · rintro rfl
    simp [hβ]

theorem lBeta_symm (β : ℝ) (μ ν : ProbabilityMeasure ℝ) :
    lBeta β μ ν = lBeta β ν μ := by
  rw [lBeta_def, lBeta_def]
  congr 1
  exact lintegral_congr fun x ↦ by rw [eNorm_sub_rev]

theorem lBeta_triangle {β : ℝ} (hβ : 0 < β) (μ ν ζ : ProbabilityMeasure ℝ) :
    lBeta β μ ζ ≤ lBeta β μ ν + lBeta β ν ζ := by
  rcases lt_or_ge β 1 with hlt | hge
  · rw [lBeta_def, lBeta_def, lBeta_def, max_eq_left hlt.le, div_one]
    simp only [ENNReal.rpow_one]
    have hmeas1 : Measurable
        (fun x : ℝ ↦ ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ ^ β) :=
      (((monotone_cdf _).measurable.sub (monotone_cdf _).measurable).eNorm).pow_const β
    rw [← lintegral_add_left hmeas1]
    refine lintegral_mono fun x ↦ ?_
    have htri : ‖cdf (μ : Measure ℝ) x - cdf (ζ : Measure ℝ) x‖ₑ ≤
        ‖cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x‖ₑ +
          ‖cdf (ν : Measure ℝ) x - cdf (ζ : Measure ℝ) x‖ₑ := by
      simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] using
        ENNReal.ofReal_le_ofReal (abs_sub_le (cdf (μ : Measure ℝ) x)
          (cdf (ν : Measure ℝ) x) (cdf (ζ : Measure ℝ) x))
    exact (ENNReal.rpow_le_rpow htri hβ.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hβ.le hlt.le)
  · rw [lBeta_eq_eLpNorm hge, lBeta_eq_eLpNorm hge, lBeta_eq_eLpNorm hge]
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β := by
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hβ.le]
    have hsum : (fun x : ℝ ↦ cdf (μ : Measure ℝ) x - cdf (ζ : Measure ℝ) x) =
        (fun x : ℝ ↦ cdf (μ : Measure ℝ) x - cdf (ν : Measure ℝ) x) +
          (fun x : ℝ ↦ cdf (ν : Measure ℝ) x - cdf (ζ : Measure ℝ) x) := by
      ext x; simp
    rw [hsum]
    exact eLpNorm_add_le hp1

/-- `lBeta β` packaged as an `AnalysisMetric` for $\beta \in (0, \infty)$. -/
def lBetaMetric (β : ℝ) (hβ : 0 < β) : AnalysisMetric where
  dist := lBeta β
  eq_zero_iff := lBeta_eq_zero_iff hβ
  symm := lBeta_symm β
  triangle := lBeta_triangle hβ

@[simp]
lemma lBetaMetric_apply (β : ℝ) (hβ : 0 < β) (μ ν : ProbabilityMeasure ℝ) :
    lBetaMetric β hβ μ ν = lBeta β μ ν := by
  unfold lBetaMetric; rfl

/-- For $\beta \in [1, \infty)$, `lBeta β` is $(1/\beta)$-homogeneous (`\label{thm:hom}`,
line 364). -/
theorem isCHomogeneous_lBeta {β : ℝ} (hβ1 : 1 ≤ β) :
    IsCHomogeneous (1 / β) (lBeta β) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  rw [isCHomogeneous_def]
  intro γ hγ0 _ μ ν
  rcases hγ0.eq_or_lt with rfl | hγpos
  · have hmap : ∀ ρ : ProbabilityMeasure ℝ, scaleProb 0 ρ = diracProb 0 := fun ρ ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      simp [Measure.map_const]
    rw [hmap μ, hmap ν, (lBeta_eq_zero_iff hβ0 _ _).mpr rfl,
      Real.zero_rpow (one_div_pos.mpr hβ0).ne', ENNReal.ofReal_zero, zero_mul]
  · rw [lBeta_of_one_le hβ1, lBeta_of_one_le hβ1]
    have hcdf : ∀ (ρ : ProbabilityMeasure ℝ) (x : ℝ),
        cdf (scaleProb γ ρ : Measure ℝ) x = cdf (ρ : Measure ℝ) (x / γ) := by
      intro ρ x
      have heq : (scaleProb γ ρ : Measure ℝ) = (ρ : Measure ℝ).map (fun y ↦ 0 + γ * y) := by
        simp
      rw [heq, TauCeti.Probability.cdf_map_affine_of_pos hγpos, sub_zero]
    simp_rw [hcdf]
    have hchg : (∫⁻ x : ℝ, ‖cdf (μ : Measure ℝ) (x / γ) - cdf (ν : Measure ℝ) (x / γ)‖ₑ ^ β) =
        ENNReal.ofReal γ *
          ∫⁻ u : ℝ, ‖cdf (μ : Measure ℝ) u - cdf (ν : Measure ℝ) u‖ₑ ^ β := by
      have himg : (fun u : ℝ ↦ γ * u) '' Set.univ = Set.univ := by
        ext x
        simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
        exact ⟨x / γ, mul_div_cancel₀ x hγpos.ne'⟩
      have hinj : Set.InjOn (fun u : ℝ ↦ γ * u) Set.univ :=
        fun u₁ _ u₂ _ h ↦ mul_left_cancel₀ hγpos.ne' h
      have hderiv : ∀ u ∈ (Set.univ : Set ℝ),
          HasDerivWithinAt (fun y : ℝ ↦ γ * y) γ Set.univ u := by
        intro u _
        simpa only [mul_one] using ((hasDerivAt_id' u).const_mul γ).hasDerivWithinAt
      have hli := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj
        (fun x : ℝ ↦ ‖cdf (μ : Measure ℝ) (x / γ) - cdf (ν : Measure ℝ) (x / γ)‖ₑ ^ β)
      rw [himg, Measure.restrict_univ] at hli
      rw [hli, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u ↦ ?_
      rw [abs_of_pos hγpos, mul_div_cancel_left₀ u hγpos.ne']
    rw [hchg, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hβ0.le),
      ENNReal.ofReal_rpow_of_pos hγpos]

/-- For $\beta \in [1, \infty)$, `lBeta β` is regular under convolution (`\label{thm:hom}`,
line 364). -/
theorem isRegularMetric_lBeta {β : ℝ} (hβ1 : 1 ≤ β) :
    IsRegularMetric (lBeta β) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  rw [isRegularMetric_def]
  intro μ ν ϑ
  rw [lBeta_of_one_le hβ1, lBeta_of_one_le hβ1]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hβ0.le)
  have hconv_cdf : ∀ (ρ : ProbabilityMeasure ℝ) (x : ℝ),
      cdf (convProb ρ ϑ : Measure ℝ) x = ∫ y : ℝ, cdf (ρ : Measure ℝ) (x - y) ∂(ϑ : Measure ℝ) := by
    intro ρ x
    rw [coe_convProb, Measure.conv_comm, Measure.cdf_conv]
  simp_rw [hconv_cdf]
  have hf_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ cdf (μ : Measure ℝ) (x - y)) (ϑ : Measure ℝ) :=
    fun x ↦ Integrable.of_bound
      (((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      1 (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  have hg_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ cdf (ν : Measure ℝ) (x - y)) (ϑ : Measure ℝ) :=
    fun x ↦ Integrable.of_bound
      (((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      1 (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  have hpoint : ∀ x : ℝ,
      ‖(∫ y : ℝ, cdf (μ : Measure ℝ) (x - y) ∂(ϑ : Measure ℝ)) -
          ∫ y : ℝ, cdf (ν : Measure ℝ) (x - y) ∂(ϑ : Measure ℝ)‖ₑ ^ β ≤
        ∫⁻ y : ℝ, ‖cdf (μ : Measure ℝ) (x - y) - cdf (ν : Measure ℝ) (x - y)‖ₑ ^ β
          ∂(ϑ : Measure ℝ) := by
    intro x
    rw [← integral_sub (hf_int x) (hg_int x)]
    have hjens : ‖∫ y : ℝ, (cdf (μ : Measure ℝ) (x - y) - cdf (ν : Measure ℝ) (x - y))
        ∂(ϑ : Measure ℝ)‖ₑ ≤
        ∫⁻ y : ℝ, ‖cdf (μ : Measure ℝ) (x - y) - cdf (ν : Measure ℝ) (x - y)‖ₑ
          ∂(ϑ : Measure ℝ) :=
      eNorm_integral_le_lintegral_eNorm _
    refine (ENNReal.rpow_le_rpow hjens hβ0.le).trans ?_
    have hmeas_sub : AEMeasurable
        (fun y : ℝ ↦ ‖cdf (μ : Measure ℝ) (x - y) - cdf (ν : Measure ℝ) (x - y)‖ₑ)
        (ϑ : Measure ℝ) :=
      (((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)).sub
        ((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id))).eNorm.aemeasurable
    rcases hβ1.eq_or_lt with rfl | hβgt
    · simp
    · let q : ℝ := β / (β - 1)
      have hpq : β.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hβgt, ?_⟩
        dsimp [q]
        rw [inv_div]
        have : β - 1 ≠ 0 := sub_ne_zero.mpr hβgt.ne'
        field_simp
        ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (ϑ : Measure ℝ) hpq hmeas_sub
        aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold hβ0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hβ0.ne', ENNReal.rpow_one] at hpow
  refine (lintegral_mono hpoint).trans ?_
  have hjoint : Measurable
      (fun p : ℝ × ℝ ↦
        ‖cdf (μ : Measure ℝ) (p.1 - p.2) - cdf (ν : Measure ℝ) (p.1 - p.2)‖ₑ ^ β) :=
    ((((monotone_cdf _).measurable.comp (measurable_fst.sub measurable_snd)).sub
      ((monotone_cdf _).measurable.comp (measurable_fst.sub measurable_snd))).eNorm).pow_const β
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have htrans : ∀ y : ℝ,
      (∫⁻ x : ℝ, ‖cdf (μ : Measure ℝ) (x - y) - cdf (ν : Measure ℝ) (x - y)‖ₑ ^ β) =
        ∫⁻ u : ℝ, ‖cdf (μ : Measure ℝ) u - cdf (ν : Measure ℝ) u‖ₑ ^ β := by
    intro y
    exact lintegral_sub_right_eq_self
      (fun u : ℝ ↦ ‖cdf (μ : Measure ℝ) u - cdf (ν : Measure ℝ) u‖ₑ ^ β) y
  simp_rw [htrans]
  simp [measure_univ]

/-- For $\beta \in [1, \infty)$, `lBeta β` is $\beta$-convex (hence `IsConvexMetric`,
`\label{thm:hom}`, line 364). -/
theorem isPConvex_lBeta {β : ℝ} (hβ1 : 1 ≤ β) :
    IsPConvex β (lBeta β) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  rw [isPConvex_def]
  intro m α hα_nn hα_sum μ ν
  have hrpow_eq : ∀ ρ₁ ρ₂ : ProbabilityMeasure ℝ,
      lBeta β ρ₁ ρ₂ ^ β =
        ∫⁻ x : ℝ, ‖cdf (ρ₁ : Measure ℝ) x - cdf (ρ₂ : Measure ℝ) x‖ₑ ^ β := by
    intro ρ₁ ρ₂
    rw [lBeta_of_one_le hβ1, ← ENNReal.rpow_mul, one_div_mul_cancel hβ0.ne', ENNReal.rpow_one]
  simp_rw [hrpow_eq]
  have hmix_cdf : ∀ (ρ : Fin m → ProbabilityMeasure ℝ) (x : ℝ),
      cdf (mixProb α hα_nn hα_sum ρ : Measure ℝ) x =
        ∑ i : Fin m, α i * cdf (ρ i : Measure ℝ) x := by
    intro ρ x
    rw [cdf_eq_real, measureReal_def, coe_mixProb]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum
      (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα_nn i), ← measureReal_def, ← cdf_eq_real]
  have hconv_pt : ∀ x : ℝ,
      ‖cdf (mixProb α hα_nn hα_sum μ : Measure ℝ) x -
          cdf (mixProb α hα_nn hα_sum ν : Measure ℝ) x‖ₑ ^ β ≤
        ∑ i : Fin m, ENNReal.ofReal (α i) *
          ‖cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x‖ₑ ^ β := by
    intro x
    have hdiff :
        cdf (mixProb α hα_nn hα_sum μ : Measure ℝ) x -
            cdf (mixProb α hα_nn hα_sum ν : Measure ℝ) x =
          ∑ i : Fin m, α i * (cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x) := by
      rw [hmix_cdf μ x, hmix_cdf ν x, ← Finset.sum_sub_distrib]
      simp_rw [mul_sub]
    have habs : |∑ i : Fin m, α i * (cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x)| ≤
        ∑ i : Fin m, α i * |cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hα_nn i)]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ β) := convexOn_rpow hβ1
    have hjens := hconv.map_sum_le (t := Finset.univ) (w := α)
      (p := fun i : Fin m ↦ |cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x|)
      (fun i _ ↦ hα_nn i) hα_sum (fun i _ ↦ abs_nonneg _)
    simp only [smul_eq_mul] at hjens
    have hreal : |∑ i : Fin m, α i * (cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x)| ^ β ≤
        ∑ i : Fin m, α i * |cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x| ^ β :=
      (Real.rpow_le_rpow (abs_nonneg _) habs hβ0.le).trans hjens
    rw [hdiff, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ0.le]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hα_nn i)
      (Real.rpow_nonneg (abs_nonneg _) _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (hα_nn i), Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ0.le]
  refine (lintegral_mono hconv_pt).trans_eq ?_
  have hsum_eq :
      (∫⁻ x : ℝ, ∑ i : Fin m, ENNReal.ofReal (α i) *
        ‖cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x‖ₑ ^ β) =
      ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫⁻ x : ℝ, ENNReal.ofReal (α i) *
        ‖cdf (μ i : Measure ℝ) x - cdf (ν i : Measure ℝ) x‖ₑ ^ β := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left
        (f := fun x : ℝ ↦ ENNReal.ofReal (α a) *
          ‖cdf (μ a : Measure ℝ) x - cdf (ν a : Measure ℝ) x‖ₑ ^ β)
        (((((monotone_cdf _).measurable.sub
          (monotone_cdf _).measurable).eNorm).pow_const β).const_mul _), ih]
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact lintegral_const_mul _ (((((monotone_cdf _).measurable.sub
    (monotone_cdf _).measurable).eNorm).pow_const β))

theorem isConvexMetric_lBeta {β : ℝ} (hβ1 : 1 ≤ β) :
    IsConvexMetric (lBeta β) :=
  ⟨β, hβ1, isPConvex_lBeta hβ1⟩

/-- The Kolmogorov–Smirnov distance $\mathrm{ks} = \ell_\infty$ on `ProbabilityMeasure ℝ`,
defined on top of `ProbabilityTheory.kolmogorovSmirnovDist`. -/
def ksEDist (μ ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kolmogorovSmirnovDist (μ : Measure ℝ) (ν : Measure ℝ))

lemma ksEDist_def (μ ν : ProbabilityMeasure ℝ) :
    ksEDist μ ν = ENNReal.ofReal (kolmogorovSmirnovDist (μ : Measure ℝ) (ν : Measure ℝ)) := by
  unfold ksEDist
  rfl

/-- `ksEDist` packaged as an `AnalysisMetric` on the whole of `ProbabilityMeasure ℝ`. -/
def ksMetric : AnalysisMetric where
  dist := ksEDist
  eq_zero_iff μ ν := by
    rw [ksEDist_def, ENNReal.ofReal_eq_zero,
      (kolmogorovSmirnovDist_nonneg (μ : Measure ℝ) (ν : Measure ℝ)).ge_iff_eq',
      kolmogorovSmirnovDist_eq_zero_iff]
    exact ProbabilityMeasure.toMeasure_injective.eq_iff
  symm μ ν := by
    rw [ksEDist_def, ksEDist_def, kolmogorovSmirnovDist_comm]
  triangle μ ν ζ := by
    rw [ksEDist_def, ksEDist_def, ksEDist_def,
      ← ENNReal.ofReal_add (kolmogorovSmirnovDist_nonneg _ _) (kolmogorovSmirnovDist_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (kolmogorovSmirnovDist_triangle _ _ _)

@[simp]
lemma ksMetric_apply (μ ν : ProbabilityMeasure ℝ) : ksMetric μ ν = ksEDist μ ν := by
  unfold ksMetric; rfl

/-- $\mathscr{P}_{\mathrm{ks}}(\mathbb{R}) = \mathscr{P}(\mathbb{R})$ (`\label{sec:metrics}`, p. 6):
every probability measure has finite KS distance to $\delta_0$. -/
theorem inMetricSpace_ksEDist (μ : ProbabilityMeasure ℝ) :
    inMetricSpace ksEDist μ :=
  (inMetricSpace_iff _ _).mpr (by rw [ksEDist_def]; exact ENNReal.ofReal_ne_top)

/-- $\mathrm{ks} = \ell_\infty$ is not $c$-homogeneous for any $c \in (0, \infty)$
(`\label{thm:hom}`, line 367: "$\mathrm{ks} = \ell_\infty$ is *not* covered by Theorem 5"). -/
theorem not_isCHomogeneous_ksEDist {c : ℝ} (hc : 0 < c) :
    ¬ IsCHomogeneous c ksEDist := by
  rw [isCHomogeneous_def]
  intro hhom
  have h := hhom (1 / 2) (by positivity) (by norm_num) (diracProb 0) (diracProb 1)
  have hs0 : scaleProb (1 / 2) (diracProb 0) = diracProb 0 :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  have hs1 : scaleProb (1 / 2) (diracProb 1) = diracProb (1 / 2) :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  have hks_half :
      kolmogorovSmirnovDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 / 2 : ℝ)) = 1 := by
    refine le_antisymm (kolmogorovSmirnovDist_le_one _ _) ?_
    have h0 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]; simp
    have h1 : cdf (Measure.dirac (1 / 2 : ℝ)) 0 = 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]; simp
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (Measure.dirac (0 : ℝ)) (Measure.dirac (1 / 2 : ℝ)) 0
    rwa [h0, h1, sub_zero, abs_one] at hle
  rw [hs0, hs1, ksEDist_def, ksEDist_def, coe_diracProb, coe_diracProb, coe_diracProb,
    hks_half, kolmogorovSmirnovDist_dirac_zero_dirac_one, ENNReal.ofReal_one, mul_one] at h
  have hlt : ((1 / 2 : ℝ) ^ c) < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hc
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) c)] at hreal
  linarith

end Papers.arxiv_2407_14175
