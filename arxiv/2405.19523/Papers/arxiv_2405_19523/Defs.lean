module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v1), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.UnitInterval

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions and Structural APIs for Point Process Learning

Core definitions, structures, and `@[simp]` / `_def` / `_iff` APIs for Section 2 of Jansson and
Cronie (`arXiv:2405.19523v1`), built directly on `ProbabilityTheory.PointConfig S`.

## Main declarations

- `Papers.«arxiv-2405.19523».configWindowSum`: finite-window configuration sum
  $\sum_{x \in \mathbf{z} \cap A} f(x)$.
- `Papers.«arxiv-2405.19523».IsPapangelouGNZ`, `Papers.«arxiv-2405.19523».IsAttractiveModel`,
  `Papers.«arxiv-2405.19523».IsRepulsiveModel`, `Papers.«arxiv-2405.19523».IsLocallyStableModel`,
  `Papers.«arxiv-2405.19523».intensityFun`, `Papers.«arxiv-2405.19523».condIntensityOfJanossy`,
  `Papers.«arxiv-2405.19523».gibbsBaseRate`, `Papers.«arxiv-2405.19523».gibbsCondIntensity`,
  `Papers.«arxiv-2405.19523».markovNeighborhood`, `Papers.«arxiv-2405.19523».IsMarkovCondIntensity`:
  GNZ identity, model monotonicity/stability, intensity, Janossy ratio, Gibbs form, and Markov
  neighborhoods.
- `Papers.«arxiv-2405.19523».thinValidation`, `Papers.«arxiv-2405.19523».thinTraining`,
  `Papers.«arxiv-2405.19523».trainSigma`, `Papers.«arxiv-2405.19523».thinnedTrainCondIntensity`,
  `Papers.«arxiv-2405.19523».CVSplit`, `Papers.«arxiv-2405.19523».IsCVSplit`,
  `Papers.«arxiv-2405.19523».cvSplitOfThinning`, `Papers.«arxiv-2405.19523».cvSplitOfMarking`,
  `Papers.«arxiv-2405.19523».blockCVSplit`, `Papers.«arxiv-2405.19523».IsGenMultinomialRetention`,
  `Papers.«arxiv-2405.19523».genMultinomialCVSplit`: thinning and cross-validation splits.
- `Papers.«arxiv-2405.19523».estimatorBias`, `Papers.«arxiv-2405.19523».estimatorMSE`,
  `Papers.«arxiv-2405.19523».predictionError`, `Papers.«arxiv-2405.19523».autoPredictionError`,
  `Papers.«arxiv-2405.19523».innovationError`, `Papers.«arxiv-2405.19523».logPseudolikelihood`,
  `Papers.«arxiv-2405.19523».normGradTestFun`, `Papers.«arxiv-2405.19523».powerTestFun`,
  `Papers.«arxiv-2405.19523».rawTestFun`, `Papers.«arxiv-2405.19523».pearsonTestFun`,
  `Papers.«arxiv-2405.19523».stoyanGrabarnikTestFun`,
  `Papers.«arxiv-2405.19523».markedPPLWeight`, `Papers.«arxiv-2405.19523».pplWeight`,
  `Papers.«arxiv-2405.19523».pplCompensator`, `Papers.«arxiv-2405.19523».nonEmptySplitIndices`,
  `Papers.«arxiv-2405.19523».pplLoss1`, `Papers.«arxiv-2405.19523».pplLoss2`,
  `Papers.«arxiv-2405.19523».pplLoss3`: estimation errors, test functions, PPL weights, and losses.

## Source correspondence

- `main.tex` (`arXiv:2405.19523v1`), Section 2
  (`\label{sec:Background}`, `\label{e:GNZ}`, `\label{e:GibbsPI}`, Definition 1
  `\label{def:thinning}`, `\label{e:ThinnedPap}`, Definition 2 `\label{def:PPCV}`, Definition 3
  `\label{e:PredError}`, `\label{e:Innovation}`, `\label{e:SGtest}`, `\label{eq:xi_Vlambda}`,
  `\label{e:PPLweights}`, `\label{e:L1_2}`, `\label{e:L3}`, `\label{e:IndexSet}`, Definition 4
  `\label{def:Kfold}`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 1. Finite-window sums on point configurations -/

section ConfigWindowSum

variable {S : Type*} [Bornology S]

/-- Sum $\sum_{x \in \mathbf{z} \cap A} f(x)$ of a real-valued function `f` over the points of a
configuration `z : PointConfig S` lying in a subset `A ⊆ S`. On any bounded window `A`, `z.pts ∩ A`
is finite and this coincides with the finite sum over `z.windowFinset hA`. -/
def configWindowSum (A : Set S) (z : PointConfig S) (f : S → ℝ) : ℝ :=
  ∑' x : ↑(z.pts ∩ A), f x.1

/-- Defining equation for `configWindowSum`. -/
theorem configWindowSum_def (A : Set S) (z : PointConfig S) (f : S → ℝ) :
    configWindowSum A z f = ∑' x : ↑(z.pts ∩ A), f x.1 := (rfl)

/-- `configWindowSum` over the empty window `∅` vanishes. -/
@[simp, grind =]
theorem configWindowSum_empty_set (z : PointConfig S) (f : S → ℝ) :
    configWindowSum (∅ : Set S) z f = 0 := by
  simp [configWindowSum_def]

/-- `configWindowSum` over the empty configuration `PointConfig.empty` vanishes. -/
@[simp, grind =]
theorem configWindowSum_empty_config (A : Set S) (f : S → ℝ) :
    configWindowSum A (PointConfig.empty : PointConfig S) f = 0 := by
  simp [configWindowSum_def]

/-- `configWindowSum` of the identically zero function vanishes. -/
@[simp, grind =]
theorem configWindowSum_zero (A : Set S) (z : PointConfig S) :
    configWindowSum A z (fun _ ↦ 0) = 0 := by
  simp [configWindowSum_def]

/-- On a bounded window `A`, `configWindowSum A z f` equals the finite `Finset.sum` over
`z.windowFinset hA`. -/
theorem configWindowSum_eq_sum_windowFinset {A : Set S} (hA : IsBounded A)
    (z : PointConfig S) (f : S → ℝ) :
    configWindowSum A z f = ∑ x ∈ z.windowFinset hA, f x := by
  rw [configWindowSum_def, PointConfig.windowFinset_def]
  have : Fintype ↑(z.pts ∩ A) := (z.finite_inter hA).fintype
  rw [tsum_fintype, ← Finset.sum_coe_sort (s := (z.finite_inter hA).toFinset)]
  let e : ↑(z.pts ∩ A) ≃ ↑(z.finite_inter hA).toFinset :=
    { toFun := fun x ↦ ⟨x.1, (z.finite_inter hA).mem_toFinset.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (z.finite_inter hA).mem_toFinset.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Equiv.sum_comp e (fun x ↦ f x.1)

/-- Congruence of `configWindowSum` for functions agreeing on `z.pts ∩ A`. -/
theorem configWindowSum_congr {A : Set S} {z : PointConfig S} {f g : S → ℝ}
    (hfg : ∀ x ∈ z.pts ∩ A, f x = g x) :
    configWindowSum A z f = configWindowSum A z g :=
  tsum_congr fun x ↦ hfg x.1 x.2

/-- Restricting the configuration to a window `B` inside `configWindowSum A` intersects the
summation window to `B ∩ A`. -/
@[simp]
theorem configWindowSum_window (A B : Set S) (z : PointConfig S) (f : S → ℝ) :
    configWindowSum A (z.window B) f = configWindowSum (B ∩ A) z f := by
  rw [configWindowSum_def, configWindowSum_def]
  have hset : (z.window B).pts ∩ A = z.pts ∩ (B ∩ A) := by
    rw [PointConfig.pts_window, inter_assoc]
  rw [hset]

/-- `configWindowSum` on a singleton configuration `PointConfig.singleton x`. -/
@[simp]
theorem configWindowSum_singleton (A : Set S) (x : S) (f : S → ℝ) :
    configWindowSum A (PointConfig.singleton x) f = A.indicator f x := by
  classical
  rw [configWindowSum_def, tsum_subtype ((PointConfig.singleton x).pts ∩ A) f,
    PointConfig.pts_singleton]
  by_cases hx : x ∈ A
  · have hset : ({x} : Set S) ∩ A = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr hx)
    rw [hset, indicator_of_mem hx, tsum_eq_single x]
    · simp
    · intro y hy; simp [hy]
  · have hset : ({x} : Set S) ∩ A = ∅ := by
      ext y; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hx
    rw [hset, indicator_of_notMem hx]
    simp

/-- Scalar homogeneity of `configWindowSum`. -/
theorem configWindowSum_const_mul (A : Set S) (z : PointConfig S) (c : ℝ) (f : S → ℝ) :
    configWindowSum A z (fun x ↦ c * f x) = c * configWindowSum A z f :=
  tsum_mul_left

/-- Additivity of `configWindowSum` in the integrand on a bounded window `A`. -/
theorem configWindowSum_add {A : Set S} (hA : IsBounded A) (z : PointConfig S) (f g : S → ℝ) :
    configWindowSum A z (fun x ↦ f x + g x) =
      configWindowSum A z f + configWindowSum A z g := by
  rw [configWindowSum_eq_sum_windowFinset hA, configWindowSum_eq_sum_windowFinset hA,
    configWindowSum_eq_sum_windowFinset hA, Finset.sum_add_distrib]

/-- Subtraction of integrands in `configWindowSum` on a bounded window `A`. -/
theorem configWindowSum_sub {A : Set S} (hA : IsBounded A) (z : PointConfig S) (f g : S → ℝ) :
    configWindowSum A z (fun x ↦ f x - g x) =
      configWindowSum A z f - configWindowSum A z g := by
  rw [configWindowSum_eq_sum_windowFinset hA, configWindowSum_eq_sum_windowFinset hA,
    configWindowSum_eq_sum_windowFinset hA, Finset.sum_sub_distrib]

/-- Monotonicity of `configWindowSum` on a bounded window `A`. -/
theorem configWindowSum_mono {A : Set S} (hA : IsBounded A) (z : PointConfig S) {f g : S → ℝ}
    (hfg : ∀ x ∈ z.pts ∩ A, f x ≤ g x) :
    configWindowSum A z f ≤ configWindowSum A z g := by
  rw [configWindowSum_eq_sum_windowFinset hA, configWindowSum_eq_sum_windowFinset hA]
  exact Finset.sum_le_sum fun x hx ↦ hfg x ((PointConfig.mem_windowFinset z hA).mp hx)

/-- Triangle inequality for `configWindowSum` on a bounded window `A`. -/
theorem abs_configWindowSum_le {A : Set S} (hA : IsBounded A) (z : PointConfig S) (f : S → ℝ) :
    |configWindowSum A z f| ≤ configWindowSum A z (fun x ↦ |f x|) := by
  rw [configWindowSum_eq_sum_windowFinset hA, configWindowSum_eq_sum_windowFinset hA]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Additivity of `configWindowSum` over a disjoint union of configurations on a bounded window. -/
theorem configWindowSum_union_disjoint {A : Set S} (hA : IsBounded A) {z₁ z₂ : PointConfig S}
    (hd : Disjoint z₁.pts z₂.pts) (f : S → ℝ) :
    configWindowSum A (z₁.union z₂) f = configWindowSum A z₁ f + configWindowSum A z₂ f := by
  classical
  rw [configWindowSum_eq_sum_windowFinset hA, configWindowSum_eq_sum_windowFinset hA,
    configWindowSum_eq_sum_windowFinset hA]
  have hfin : (z₁.union z₂).windowFinset hA = z₁.windowFinset hA ∪ z₂.windowFinset hA := by
    ext x
    simp only [PointConfig.mem_windowFinset, PointConfig.pts_union, Finset.mem_union,
      mem_union, or_and_right]
  have hdisj : Disjoint (z₁.windowFinset hA) (z₂.windowFinset hA) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hd.le_bot ⟨((PointConfig.mem_windowFinset z₁ hA).mp hx₁).1,
      ((PointConfig.mem_windowFinset z₂ hA).mp hx₂).1⟩
  rw [hfin, Finset.sum_union hdisj]

end ConfigWindowSum

/-! ### 2. Distributional characteristics, GNZ identity, and Gibbs models -/

section DistributionalCharacteristics

/-- **Georgii–Nguyen–Zessin (GNZ) equation** for a point process `X : Ω → PointConfig S` with
Papangelou conditional intensity `lam : S → PointConfig S → ℝ` on `(S, μ)`:
$\mathbb{E}[\sum_{u \in X \cap A} h(u, X \setminus \{u\})] =
\mathbb{E}[\int_A h(u, X) \lambda_X(u \mid X) \, \mathrm{d}\mu(u)]$
for every bounded measurable window `A ⊆ S` and measurable Campbell-integrable test function `h`. -/
def IsPapangelouGNZ {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] [MeasurableSpace S]
    (P : Measure Ω) (μ : Measure S) (X : Ω → PointConfig S)
    (lam : S → PointConfig S → ℝ) : Prop :=
  ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
    ∀ ⦃h : S → PointConfig S → ℝ⦄,
      Measurable (Function.uncurry h) →
      Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u))) P →
      Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ |h u ((X ω).erasePt u)|)) P →
      Integrable (fun ω ↦ ∫ u in A, h u (X ω) * lam u (X ω) ∂μ) P →
      Integrable (fun ω ↦ ∫ u in A, |h u (X ω) * lam u (X ω)| ∂μ) P →
      ∫ ω, configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u)) ∂P =
        ∫ ω, (∫ u in A, h u (X ω) * lam u (X ω) ∂μ) ∂P

/-- Defining equation for `IsPapangelouGNZ`. -/
theorem isPapangelouGNZ_def {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] (P : Measure Ω) (μ : Measure S) (X : Ω → PointConfig S)
    (lam : S → PointConfig S → ℝ) :
    IsPapangelouGNZ P μ X lam =
      ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
        ∀ ⦃h : S → PointConfig S → ℝ⦄,
          Measurable (Function.uncurry h) →
          Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u))) P →
          Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ |h u ((X ω).erasePt u)|)) P →
          Integrable (fun ω ↦ ∫ u in A, h u (X ω) * lam u (X ω) ∂μ) P →
          Integrable (fun ω ↦ ∫ u in A, |h u (X ω) * lam u (X ω)| ∂μ) P →
          ∫ ω, configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u)) ∂P =
            ∫ ω, (∫ u in A, h u (X ω) * lam u (X ω) ∂μ) ∂P := (rfl)

/-- Unfolding equivalence for `IsPapangelouGNZ`. -/
@[simp, grind =]
theorem isPapangelouGNZ_iff {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure S} {X : Ω → PointConfig S}
    {lam : S → PointConfig S → ℝ} :
    IsPapangelouGNZ P μ X lam ↔
      ∀ ⦃A : Set S⦄, IsBounded A → MeasurableSet A →
        ∀ ⦃h : S → PointConfig S → ℝ⦄,
          Measurable (Function.uncurry h) →
          Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u))) P →
          Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ |h u ((X ω).erasePt u)|)) P →
          Integrable (fun ω ↦ ∫ u in A, h u (X ω) * lam u (X ω) ∂μ) P →
          Integrable (fun ω ↦ ∫ u in A, |h u (X ω) * lam u (X ω)| ∂μ) P →
          ∫ ω, configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u)) ∂P =
            ∫ ω, (∫ u in A, h u (X ω) * lam u (X ω) ∂μ) ∂P := Iff.rfl

/-- A model `lam` is **attractive** if $\lambda(u \mid \mathbf{x}) \le \lambda(u \mid \mathbf{y})$
for $\mathbf{x} \subseteq \mathbf{y}$. -/
def IsAttractiveModel {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ) : Prop :=
  ∀ (u : S) ⦃x y : PointConfig S⦄, x.pts ⊆ y.pts → lam u x ≤ lam u y

/-- Defining equation for `IsAttractiveModel`. -/
theorem isAttractiveModel_def {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ) :
    IsAttractiveModel lam =
      ∀ (u : S) ⦃x y : PointConfig S⦄, x.pts ⊆ y.pts → lam u x ≤ lam u y := (rfl)

/-- Unfolding equivalence for `IsAttractiveModel`. -/
@[simp, grind =]
theorem isAttractiveModel_iff {S : Type*} [Bornology S] {lam : S → PointConfig S → ℝ} :
    IsAttractiveModel lam ↔
      ∀ (u : S) ⦃x y : PointConfig S⦄, x.pts ⊆ y.pts → lam u x ≤ lam u y := Iff.rfl

/-- A model `lam` is **repulsive** if $\lambda(u \mid \mathbf{x}) \ge \lambda(u \mid \mathbf{y})$
for $\mathbf{x} \subseteq \mathbf{y}$. -/
def IsRepulsiveModel {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ) : Prop :=
  ∀ (u : S) ⦃x y : PointConfig S⦄, x.pts ⊆ y.pts → lam u y ≤ lam u x

/-- Defining equation for `IsRepulsiveModel`. -/
theorem isRepulsiveModel_def {S : Type*} [Bornology S] (lam : S → PointConfig S → ℝ) :
    IsRepulsiveModel lam =
      ∀ (u : S) ⦃x y : PointConfig S⦄, x.pts ⊆ y.pts → lam u y ≤ lam u x := (rfl)

/-- Unfolding equivalence for `IsRepulsiveModel`. -/
@[simp, grind =]
theorem isRepulsiveModel_iff {S : Type*} [Bornology S] {lam : S → PointConfig S → ℝ} :
    IsRepulsiveModel lam ↔
      ∀ (u : S) ⦃x y : PointConfig S⦄, x.pts ⊆ y.pts → lam u y ≤ lam u x := Iff.rfl

/-- A conditional intensity `lam` is **locally stable** with dominating `μ`-integrable bound `φ`
if $\lambda(u \mid \mathbf{x}) \le \phi(u)$ for all $u \in S$ and $\mathbf{x}$. -/
def IsLocallyStableModel {S : Type*} [Bornology S] [MeasurableSpace S] (μ : Measure S)
    (lam : S → PointConfig S → ℝ) (φ : S → ℝ) : Prop :=
  Integrable φ μ ∧ ∀ (u : S) (x : PointConfig S), lam u x ≤ φ u

/-- Defining equation for `IsLocallyStableModel`. -/
theorem isLocallyStableModel_def {S : Type*} [Bornology S] [MeasurableSpace S] (μ : Measure S)
    (lam : S → PointConfig S → ℝ) (φ : S → ℝ) :
    IsLocallyStableModel μ lam φ =
      (Integrable φ μ ∧ ∀ (u : S) (x : PointConfig S), lam u x ≤ φ u) := (rfl)

/-- Unfolding equivalence for `IsLocallyStableModel`. -/
@[simp, grind =]
theorem isLocallyStableModel_iff {S : Type*} [Bornology S] [MeasurableSpace S] {μ : Measure S}
    {lam : S → PointConfig S → ℝ} {φ : S → ℝ} :
    IsLocallyStableModel μ lam φ ↔
      Integrable φ μ ∧ ∀ (u : S) (x : PointConfig S), lam u x ≤ φ u := Iff.rfl

/-- The **intensity function** $\rho_X(u) = \mathbb{E}[\lambda_X(u \mid X)]$. -/
def intensityFun {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] (P : Measure Ω)
    (X : Ω → PointConfig S) (lam : S → PointConfig S → ℝ) (u : S) : ℝ :=
  ∫ ω, lam u (X ω) ∂P

/-- Defining equation for `intensityFun`. -/
theorem intensityFun_def {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] (P : Measure Ω)
    (X : Ω → PointConfig S) (lam : S → PointConfig S → ℝ) (u : S) :
    intensityFun P X lam u = ∫ ω, lam u (X ω) ∂P := (rfl)

/-- For $\lambda(u \mid \mathbf{x}) = \rho(u)$, $\rho_X(u) = \rho(u)$. -/
@[simp]
theorem intensityFun_const {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → PointConfig S) (ρ : S → ℝ) (u : S) :
    intensityFun P X (fun v _ ↦ ρ v) u = ρ u := by
  simp [intensityFun_def]

/-- Papangelou conditional intensity $\lambda_X(u \mid \mathbf{x}) =
f_X((\mathbf{x} \setminus \{u\}) \cup \{u\}) / f_X(\mathbf{x} \setminus \{u\})$ induced by a
Janossy density $f_X : \mathrm{PointConfig}\ S \to \mathbb{R}$. -/
def condIntensityOfJanossy {S : Type*} [Bornology S] (f : PointConfig S → ℝ)
    (u : S) (x : PointConfig S) : ℝ :=
  f ((x.erasePt u).insertPt u) / f (x.erasePt u)

/-- Defining equation for `condIntensityOfJanossy`. -/
theorem condIntensityOfJanossy_def {S : Type*} [Bornology S] (f : PointConfig S → ℝ)
    (u : S) (x : PointConfig S) :
    condIntensityOfJanossy f u x = f ((x.erasePt u).insertPt u) / f (x.erasePt u) := (rfl)

/-- `condIntensityOfJanossy f u` is invariant under deleting `u` from `x`. -/
@[simp]
theorem condIntensityOfJanossy_erasePt {S : Type*} [Bornology S] (f : PointConfig S → ℝ)
    (u : S) (x : PointConfig S) :
    condIntensityOfJanossy f u (x.erasePt u) = condIntensityOfJanossy f u x := by
  simp [condIntensityOfJanossy_def]

/-- Baseline propensity function $\widetilde{\rho}_\theta(u) = \mathrm{e}^{\Phi_1(u; \theta)}$. -/
def gibbsBaseRate {Θ S : Type*} (Φ₁ : S → Θ → ℝ) (θ : Θ) (u : S) : ℝ :=
  Real.exp (Φ₁ u θ)

/-- Defining equation for `gibbsBaseRate`. -/
theorem gibbsBaseRate_def {Θ S : Type*} (Φ₁ : S → Θ → ℝ) (θ : Θ) (u : S) :
    gibbsBaseRate Φ₁ θ u = Real.exp (Φ₁ u θ) := (rfl)

/-- Strict positivity of `gibbsBaseRate`. -/
theorem gibbsBaseRate_pos {Θ S : Type*} (Φ₁ : S → Θ → ℝ) (θ : Θ) (u : S) :
    0 < gibbsBaseRate Φ₁ θ u := Real.exp_pos _

/-- Parameterized **Gibbs conditional intensity**
$\lambda_\theta(u \mid \mathbf{x}) =
\mathrm{e}^{\Phi_1(u; \theta) + \Phi_2(u, \mathbf{x}; \theta)}$. -/
def gibbsCondIntensity {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (u : S) (x : PointConfig S) : ℝ :=
  Real.exp (Φ₁ u θ + Φ₂ u x θ)

/-- Defining equation for `gibbsCondIntensity`. -/
theorem gibbsCondIntensity_def {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (u : S) (x : PointConfig S) :
    gibbsCondIntensity Φ₁ Φ₂ θ u x = Real.exp (Φ₁ u θ + Φ₂ u x θ) := (rfl)

/-- Strict positivity of `gibbsCondIntensity`. -/
theorem gibbsCondIntensity_pos {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (u : S) (x : PointConfig S) :
    0 < gibbsCondIntensity Φ₁ Φ₂ θ u x := Real.exp_pos _

/-- Non-vanishing of `gibbsCondIntensity`. -/
theorem gibbsCondIntensity_ne_zero {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (u : S) (x : PointConfig S) :
    gibbsCondIntensity Φ₁ Φ₂ θ u x ≠ 0 := (gibbsCondIntensity_pos Φ₁ Φ₂ θ u x).ne'

/-- When $\Phi_2 = 0$, the Gibbs conditional intensity reduces to $\widetilde{\rho}_\theta(u)$. -/
@[simp, grind =]
theorem gibbsCondIntensity_zero_interaction {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (θ : Θ) (u : S) (x : PointConfig S) :
    gibbsCondIntensity Φ₁ (fun _ _ _ ↦ 0) θ u x = gibbsBaseRate Φ₁ θ u := by
  simp [gibbsCondIntensity_def, gibbsBaseRate_def]

/-- The **Markov neighbourhood** $\partial_{\mathbf{x}}(u) = \{x \in \mathbf{x} : u \sim x\}$ of
`u` in `x` with respect to `rel : S → S → Prop`. -/
def markovNeighborhood {S : Type*} [Bornology S] (rel : S → S → Prop) (u : S)
    (x : PointConfig S) : PointConfig S :=
  x.window {v | rel u v}

/-- Defining equation for `markovNeighborhood`. -/
theorem markovNeighborhood_def {S : Type*} [Bornology S] (rel : S → S → Prop) (u : S)
    (x : PointConfig S) :
    markovNeighborhood rel u x = x.window {v | rel u v} := (rfl)

/-- Underlying point set of `markovNeighborhood rel u x`. -/
@[simp, grind =]
theorem pts_markovNeighborhood {S : Type*} [Bornology S] (rel : S → S → Prop) (u : S)
    (x : PointConfig S) :
    (markovNeighborhood rel u x).pts = x.pts ∩ {v | rel u v} := by
  rw [markovNeighborhood_def, PointConfig.pts_window]

/-- A conditional intensity `lam` is a **Markov point process conditional intensity** with respect
to `rel` if $\lambda(u \mid \mathbf{x}) = \lambda(u \mid \partial_{\mathbf{x}}(u))$. -/
def IsMarkovCondIntensity {S : Type*} [Bornology S] (rel : S → S → Prop)
    (lam : S → PointConfig S → ℝ) : Prop :=
  ∀ (u : S) (x : PointConfig S), lam u x = lam u (markovNeighborhood rel u x)

/-- Defining equation for `IsMarkovCondIntensity`. -/
theorem isMarkovCondIntensity_def {S : Type*} [Bornology S] (rel : S → S → Prop)
    (lam : S → PointConfig S → ℝ) :
    IsMarkovCondIntensity rel lam =
      ∀ (u : S) (x : PointConfig S), lam u x = lam u (markovNeighborhood rel u x) := (rfl)

/-- Unfolding equivalence for `IsMarkovCondIntensity`. -/
@[simp, grind =]
theorem isMarkovCondIntensity_iff {S : Type*} [Bornology S] {rel : S → S → Prop}
    {lam : S → PointConfig S → ℝ} :
    IsMarkovCondIntensity rel lam ↔
      ∀ (u : S) (x : PointConfig S), lam u x = lam u (markovNeighborhood rel u x) := Iff.rfl

end DistributionalCharacteristics

/-! ### 3. Thinning and cross-validation splittings -/

section ThinningAndCV

/-- A training–validation pair $(\mathbf{x}^T, \mathbf{x}^V) = (\mathrm{train}, \mathrm{val})$ of
point configurations in `PointConfig S`. -/
@[ext]
structure CVSplit (S : Type*) [Bornology S] where
  /-- Training point configuration $\mathbf{x}^T = \mathbf{x} \setminus \mathbf{x}^V$. -/
  train : PointConfig S
  /-- Validation point configuration $\mathbf{x}^V \subseteq \mathbf{x}$. -/
  val : PointConfig S

variable {S : Type*} [Bornology S]

/-- **Validation thinning** $\mathbf{x}^V = \{x \in \mathbf{x} : m(x) = 1\}$ of `x`. -/
def thinValidation (m : S → Bool) (x : PointConfig S) : PointConfig S :=
  x.window {u | m u = true}

/-- Defining equation for `thinValidation`. -/
theorem thinValidation_def (m : S → Bool) (x : PointConfig S) :
    thinValidation m x = x.window {u | m u = true} := (rfl)

/-- Underlying point set of `thinValidation m x`. -/
@[simp, grind =]
theorem pts_thinValidation (m : S → Bool) (x : PointConfig S) :
    (thinValidation m x).pts = x.pts ∩ {u | m u = true} := by
  rw [thinValidation_def, PointConfig.pts_window]

/-- **Training remainder** $\mathbf{x}^T = \{x \in \mathbf{x} : m(x) = 0\}$ of `x`. -/
def thinTraining (m : S → Bool) (x : PointConfig S) : PointConfig S :=
  x.window {u | m u = false}

/-- Defining equation for `thinTraining`. -/
theorem thinTraining_def (m : S → Bool) (x : PointConfig S) :
    thinTraining m x = x.window {u | m u = false} := (rfl)

/-- Underlying point set of `thinTraining m x`. -/
@[simp, grind =]
theorem pts_thinTraining (m : S → Bool) (x : PointConfig S) :
    (thinTraining m x).pts = x.pts ∩ {u | m u = false} := by
  rw [thinTraining_def, PointConfig.pts_window]

/-- The sub-$\sigma$-algebra $\sigma(X^T)$ on $\Omega$ generated by `X_T : Ω → PointConfig S`. -/
@[instance_reducible]
def trainSigma {Ω : Type*} [MeasurableSpace S] (X_T : Ω → PointConfig S) : MeasurableSpace Ω :=
  MeasurableSpace.comap X_T inferInstance

/-- Defining equation for `trainSigma`. -/
theorem trainSigma_def {Ω : Type*} [MeasurableSpace S] (X_T : Ω → PointConfig S) :
    trainSigma X_T = MeasurableSpace.comap X_T inferInstance := (rfl)

/-- If `X_T : Ω → PointConfig S` is measurable, then `trainSigma X_T ≤ mΩ`. -/
theorem trainSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    {X_T : Ω → PointConfig S} (hXT : Measurable X_T) :
    trainSigma X_T ≤ mΩ := hXT.comap_le

/-- Conditional intensity
$\lambda_{X^T}(u \mid X^T) = (1 - p(u)) \mathbb{E}[\lambda_X(u \mid X) \mid X^T]$
of an independently thinned training process $X^T$ with retention probability $p(u)$. -/
def thinnedTrainCondIntensity {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (lam : S → PointConfig S → ℝ) (p : S → ℝ)
    (X X_T : Ω → PointConfig S) (u : S) (ω : Ω) : ℝ :=
  (1 - p u) * P[fun ω' ↦ lam u (X ω') | trainSigma X_T] ω

/-- Defining equation for `thinnedTrainCondIntensity`. -/
theorem thinnedTrainCondIntensity_def {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (lam : S → PointConfig S → ℝ) (p : S → ℝ)
    (X X_T : Ω → PointConfig S) (u : S) (ω : Ω) :
    thinnedTrainCondIntensity P lam p X X_T u ω =
      (1 - p u) * P[fun ω' ↦ lam u (X ω') | trainSigma X_T] ω := (rfl)

/-- Predicate asserting that `s` is a cross-validation splitting of `x`:
$\mathbf{x}^V \subseteq \mathbf{x}$ and $\mathbf{x}^T = \mathbf{x} \setminus \mathbf{x}^V$. -/
def IsCVSplit (x : PointConfig S) (s : CVSplit S) : Prop :=
  s.val.pts ⊆ x.pts ∧ s.train = x.eraseSet s.val.pts

/-- Defining equation for `IsCVSplit`. -/
theorem isCVSplit_def (x : PointConfig S) (s : CVSplit S) :
    IsCVSplit x s = (s.val.pts ⊆ x.pts ∧ s.train = x.eraseSet s.val.pts) := (rfl)

/-- Unfolding equivalence for `IsCVSplit`. -/
@[simp, grind =]
theorem isCVSplit_iff {x : PointConfig S} {s : CVSplit S} :
    IsCVSplit x s ↔ s.val.pts ⊆ x.pts ∧ s.train = x.eraseSet s.val.pts := Iff.rfl

/-- Cross-validation pair $(X \setminus Z, Z \cap X)$ generated by a thinning `z` of `x`. -/
def cvSplitOfThinning (x z : PointConfig S) : CVSplit S where
  train := x.eraseSet z.pts
  val := z.window x.pts

/-- Defining equation for `cvSplitOfThinning`. -/
theorem cvSplitOfThinning_def (x z : PointConfig S) :
    cvSplitOfThinning x z = ⟨x.eraseSet z.pts, z.window x.pts⟩ := (rfl)

/-- Cross-validation pair $(\mathbf{x}^T, \mathbf{x}^V)$ generated by `m : S → Bool`. -/
def cvSplitOfMarking (m : S → Bool) (x : PointConfig S) : CVSplit S where
  train := thinTraining m x
  val := thinValidation m x

/-- Defining equation for `cvSplitOfMarking`. -/
theorem cvSplitOfMarking_def (m : S → Bool) (x : PointConfig S) :
    cvSplitOfMarking m x = ⟨thinTraining m x, thinValidation m x⟩ := (rfl)

/-- **Block cross-validation splitting** associated to a cell $S_i \subseteq S$:
$\mathbf{x}_i^V = \mathbf{x} \cap S_i$ and $\mathbf{x}_i^T = \mathbf{x} \cap (S \setminus S_i)$. -/
def blockCVSplit (Si : Set S) (x : PointConfig S) : CVSplit S where
  train := x.window Siᶜ
  val := x.window Si

/-- Defining equation for `blockCVSplit`. -/
theorem blockCVSplit_def (Si : Set S) (x : PointConfig S) :
    blockCVSplit Si x = ⟨x.window Siᶜ, x.window Si⟩ := (rfl)

/-- Training configuration of `blockCVSplit Si x`. -/
@[simp, grind =]
theorem train_blockCVSplit (Si : Set S) (x : PointConfig S) :
    (blockCVSplit Si x).train = x.window Siᶜ := (rfl)

/-- Validation configuration of `blockCVSplit Si x`. -/
@[simp, grind =]
theorem val_blockCVSplit (Si : Set S) (x : PointConfig S) :
    (blockCVSplit Si x).val = x.window Si := (rfl)

/-- **Generalized multinomial ($k$-fold) cross-validation retention family**: a family of $k$
measurable functions $p_i : S \to [0, 1]$ ($i \in \mathrm{Fin}\ k$) satisfying
$\sum_{i=1}^k p_i(u) = 1$ for every $u \in S$. -/
def IsGenMultinomialRetention [MeasurableSpace S] (k : ℕ) (p : Fin k → S → ℝ) : Prop :=
  (∀ i, Measurable (p i)) ∧ (∀ i u, 0 ≤ p i u ∧ p i u ≤ 1) ∧ ∀ u, ∑ i : Fin k, p i u = 1

omit [Bornology S] in
/-- Defining equation for `IsGenMultinomialRetention`. -/
theorem isGenMultinomialRetention_def [MeasurableSpace S] (k : ℕ) (p : Fin k → S → ℝ) :
    IsGenMultinomialRetention k p =
      ((∀ i, Measurable (p i)) ∧ (∀ i u, 0 ≤ p i u ∧ p i u ≤ 1) ∧
        ∀ u, ∑ i : Fin k, p i u = 1) := (rfl)

omit [Bornology S] in
/-- Unfolding equivalence for `IsGenMultinomialRetention`. -/
@[simp, grind =]
theorem isGenMultinomialRetention_iff [MeasurableSpace S] {k : ℕ} {p : Fin k → S → ℝ} :
    IsGenMultinomialRetention k p ↔
      (∀ i, Measurable (p i)) ∧ (∀ i u, 0 ≤ p i u ∧ p i u ≤ 1) ∧
        ∀ u, ∑ i : Fin k, p i u = 1 := Iff.rfl

/-- **Generalized multinomial ($k$-fold) cross-validation splitting** induced by a fold-assignment
marking `m : S → Fin k`: $\mathbf{x}_i^V = \{x \in \mathbf{x} : m(x) = i\}$ and
$\mathbf{x}_i^T = \{x \in \mathbf{x} : m(x) \ne i\}$. -/
def genMultinomialCVSplit {k : ℕ} (m : S → Fin k) (x : PointConfig S) (i : Fin k) : CVSplit S where
  train := x.window {u | m u ≠ i}
  val := x.window {u | m u = i}

/-- Defining equation for `genMultinomialCVSplit`. -/
theorem genMultinomialCVSplit_def {k : ℕ} (m : S → Fin k) (x : PointConfig S) (i : Fin k) :
    genMultinomialCVSplit m x i = ⟨x.window {u | m u ≠ i}, x.window {u | m u = i}⟩ := (rfl)

end ThinningAndCV

/-! ### 4. Prediction errors, test functions, PPL weights, and losses -/

section EstimationAndPPL

/-- **Bias** $\mathrm{Bias}(\widehat{\theta}(X)) = \mathbb{E}[\widehat{\theta}(X)] - \theta_0$ of a
real-valued parameter estimator $\widehat{\theta}$. -/
def estimatorBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θHat : Ω → ℝ) (θ₀ : ℝ) : ℝ :=
  (∫ ω, θHat ω ∂P) - θ₀

/-- Defining equation for `estimatorBias`. -/
theorem estimatorBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θHat : Ω → ℝ)
    (θ₀ : ℝ) :
    estimatorBias P θHat θ₀ = (∫ ω, θHat ω ∂P) - θ₀ := (rfl)

/-- **Mean square error** $\mathrm{MSE}(\widehat{\theta}(X)) =
\mathbb{E}[(\widehat{\theta}(X) - \theta_0)^2]$ of $\widehat{\theta}$. -/
def estimatorMSE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θHat : Ω → ℝ) (θ₀ : ℝ) : ℝ :=
  ∫ ω, (θHat ω - θ₀) ^ 2 ∂P

/-- Defining equation for `estimatorMSE`. -/
theorem estimatorMSE_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θHat : Ω → ℝ)
    (θ₀ : ℝ) :
    estimatorMSE P θHat θ₀ = ∫ ω, (θHat ω - θ₀) ^ 2 ∂P := (rfl)

/-- Nonnegativity of `estimatorMSE`. -/
theorem estimatorMSE_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θHat : Ω → ℝ)
    (θ₀ : ℝ) :
    0 ≤ estimatorMSE P θHat θ₀ :=
  integral_nonneg fun _ ↦ sq_nonneg _

variable {S : Type*} [Bornology S] [MeasurableSpace S]

/-- **$\mathcal{H}$-weighted point process prediction error**
$\mathcal{I}_{\xi}^{h}(A; \mathbf{z}, \mathbf{y}) =
\sum_{x \in \mathbf{z} \cap A} h(x; \mathbf{y} \setminus \{x\}) -
\int_A h(u; \mathbf{y}) \xi(u; \mathbf{y}) \, \mathrm{d}\mu(u)$
predicting validation configuration $\mathbf{z}$ from training configuration $\mathbf{y}$ on
window $A \subseteq S$. -/
def predictionError (μ : Measure S) (ξ h : S → PointConfig S → ℝ) (A : Set S)
    (z y : PointConfig S) : ℝ :=
  configWindowSum A z (fun x ↦ h x (y.erasePt x)) - ∫ u in A, h u y * ξ u y ∂μ

/-- Defining equation for `predictionError`. -/
theorem predictionError_def (μ : Measure S) (ξ h : S → PointConfig S → ℝ) (A : Set S)
    (z y : PointConfig S) :
    predictionError μ ξ h A z y =
      configWindowSum A z (fun x ↦ h x (y.erasePt x)) - ∫ u in A, h u y * ξ u y ∂μ := (rfl)

/-- Prediction error on the empty window `∅` vanishes. -/
@[simp, grind =]
theorem predictionError_empty_set (μ : Measure S) (ξ h : S → PointConfig S → ℝ)
    (z y : PointConfig S) :
    predictionError μ ξ h ∅ z y = 0 := by
  simp [predictionError_def]

/-- Prediction error with the identically zero test function vanishes. -/
@[simp, grind =]
theorem predictionError_zero_testFun (μ : Measure S) (ξ : S → PointConfig S → ℝ) (A : Set S)
    (z y : PointConfig S) :
    predictionError μ ξ (fun _ _ ↦ 0) A z y = 0 := by
  simp [predictionError_def]

/-- **Auto-prediction error** $\mathcal{I}_\xi^h(A; \mathbf{x}, \mathbf{x})$ obtained by setting
$\mathbf{y} = \mathbf{z} = \mathbf{x}$ in `predictionError`. -/
def autoPredictionError (μ : Measure S) (ξ h : S → PointConfig S → ℝ) (A : Set S)
    (x : PointConfig S) : ℝ :=
  predictionError μ ξ h A x x

/-- Defining equation for `autoPredictionError`. -/
theorem autoPredictionError_def (μ : Measure S) (ξ h : S → PointConfig S → ℝ) (A : Set S)
    (x : PointConfig S) :
    autoPredictionError μ ξ h A x = predictionError μ ξ h A x x := (rfl)

/-- **Baddeley–Turner–Møller–Hazelton innovation**
$\mathcal{I}_{\lambda_\theta}^{h_\theta}(A; \mathbf{x}, \mathbf{x}) =
\sum_{x \in \mathbf{x} \cap A} h_\theta(x; \mathbf{x} \setminus \{x\}) -
\int_A h_\theta(u; \mathbf{x}) \lambda_\theta(u \mid \mathbf{x}) \, \mathrm{d}\mu(u)$
forming the estimating function of Takacs–Fiksel estimation. -/
def innovationError (μ : Measure S) (lam h : S → PointConfig S → ℝ) (A : Set S)
    (x : PointConfig S) : ℝ :=
  predictionError μ lam h A x x

/-- Defining equation for `innovationError`. -/
theorem innovationError_def (μ : Measure S) (lam h : S → PointConfig S → ℝ) (A : Set S)
    (x : PointConfig S) :
    innovationError μ lam h A x = predictionError μ lam h A x x := (rfl)

/-- **Log-pseudolikelihood function**
$\ell_{\mathrm{PL}}(\lambda_\theta; A, \mathbf{x}) =
\sum_{x \in \mathbf{x} \cap A} \log \lambda_\theta(x \mid \mathbf{x} \setminus \{x\}) -
\int_A \lambda_\theta(u \mid \mathbf{x}) \, \mathrm{d}\mu(u)$. -/
def logPseudolikelihood (μ : Measure S) (lam : S → PointConfig S → ℝ) (A : Set S)
    (x : PointConfig S) : ℝ :=
  configWindowSum A x (fun u ↦ Real.log (lam u (x.erasePt u))) - ∫ u in A, lam u x ∂μ

/-- Defining equation for `logPseudolikelihood`. -/
theorem logPseudolikelihood_def (μ : Measure S) (lam : S → PointConfig S → ℝ) (A : Set S)
    (x : PointConfig S) :
    logPseudolikelihood μ lam A x =
      configWindowSum A x (fun u ↦ Real.log (lam u (x.erasePt u))) - ∫ u in A, lam u x ∂μ := (rfl)

/-- **Normalized gradient test function**
$h_\theta(u; \mathbf{x}) = \partial_\theta \lambda_\theta(u \mid \mathbf{x}) /
\lambda_\theta(u \mid \mathbf{x})$ generating the pseudolikelihood score equations inside
Takacs–Fiksel estimation. -/
def normGradTestFun (lam dlam : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) : ℝ :=
  dlam u x / lam u x

omit [MeasurableSpace S] in
/-- Defining equation for `normGradTestFun`. -/
theorem normGradTestFun_def (lam dlam : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) :
    normGradTestFun lam dlam u x = dlam u x / lam u x := (rfl)

/-- **Power test function family** $h_\theta(u; \mathbf{x}) = 1 / \xi_\theta(u; \mathbf{x})^\alpha$
($\alpha \ge 0$). -/
def powerTestFun (α : ℝ) (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) : ℝ :=
  1 / (ξ u x) ^ α

omit [MeasurableSpace S] in
/-- Defining equation for `powerTestFun`. -/
theorem powerTestFun_def (α : ℝ) (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) :
    powerTestFun α ξ u x = 1 / (ξ u x) ^ α := (rfl)

/-- **Raw test function** ($\alpha = 0$ in `powerTestFun`), identically equal to $1$. -/
def rawTestFun (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) : ℝ :=
  powerTestFun 0 ξ u x

omit [MeasurableSpace S] in
/-- The raw test function ($\alpha = 0$) evaluates identically to $1$. -/
@[simp, grind =]
theorem rawTestFun_apply (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) :
    rawTestFun ξ u x = 1 := by
  simp [rawTestFun, powerTestFun_def]

/-- **Pearson test function** ($\alpha = 1/2$ in `powerTestFun`). -/
def pearsonTestFun (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) : ℝ :=
  powerTestFun (1 / 2) ξ u x

omit [MeasurableSpace S] in
/-- Defining equation for `pearsonTestFun`. -/
theorem pearsonTestFun_def (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) :
    pearsonTestFun ξ u x = 1 / (ξ u x) ^ (1 / 2 : ℝ) := (rfl)

/-- **Stoyan–Grabarnik (inverse) test function**
$h_\theta(u; \mathbf{x}) = 1 / \xi_\theta(u; \mathbf{x})$ ($\alpha = 1$ in `powerTestFun`). -/
def stoyanGrabarnikTestFun (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) : ℝ :=
  1 / ξ u x

omit [MeasurableSpace S] in
/-- Defining equation for `stoyanGrabarnikTestFun`. -/
theorem stoyanGrabarnikTestFun_def (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) :
    stoyanGrabarnikTestFun ξ u x = 1 / ξ u x := (rfl)

omit [MeasurableSpace S] in
/-- `powerTestFun 1 ξ` coincides with `stoyanGrabarnikTestFun ξ`. -/
@[simp, grind =]
theorem powerTestFun_one (ξ : S → PointConfig S → ℝ) (u : S) (x : PointConfig S) :
    powerTestFun 1 ξ u x = stoyanGrabarnikTestFun ξ u x := by
  simp [powerTestFun_def, stoyanGrabarnikTestFun_def]

/-- **General marked PPL-weight function**
$V_\theta(u, X^T, X^V) =
\mathbb{E}[\breve{\lambda}_\theta((u, 1) \mid \breve{X}) / \lambda_\theta(u \mid X^T) \mid X^T]$
associated to a marked conditional intensity `lamMarked : S → Ω → ℝ` and training process `X_T`
(under the convention $0 / 0 = 0$). -/
def markedPPLWeight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lamMarked : S → Ω → ℝ)
    (lam : S → PointConfig S → ℝ) (X_T : Ω → PointConfig S) (u : S) (ω : Ω) : ℝ :=
  P[fun ω' ↦ lamMarked u ω' / lam u (X_T ω') | trainSigma X_T] ω

/-- Defining equation for `markedPPLWeight`. -/
theorem markedPPLWeight_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lamMarked : S → Ω → ℝ) (lam : S → PointConfig S → ℝ) (X_T : Ω → PointConfig S)
    (u : S) (ω : Ω) :
    markedPPLWeight P lamMarked lam X_T u ω =
      P[fun ω' ↦ lamMarked u ω' / lam u (X_T ω') | trainSigma X_T] ω := (rfl)

/-- **Independent-thinning PPL-weight function**
$V_\theta(u, X^T, X^V) =
p(u) \, \mathbb{E}[\lambda_\theta(u \mid X^T \cup X^V) / \lambda_\theta(u \mid X^T) \mid X^T]$
for an independent thinning with retention probability function `p : S → ℝ`. -/
def pplWeight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : S → PointConfig S → ℝ)
    (p : S → ℝ) (X_T X_V : Ω → PointConfig S) (u : S) (ω : Ω) : ℝ :=
  p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) / lam u (X_T ω') | trainSigma X_T] ω

/-- Defining equation for `pplWeight`. -/
theorem pplWeight_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam : S → PointConfig S → ℝ) (p : S → ℝ) (X_T X_V : Ω → PointConfig S)
    (u : S) (ω : Ω) :
    pplWeight P lam p X_T X_V u ω =
      p u * P[fun ω' ↦ lam u ((X_T ω').union (X_V ω')) / lam u (X_T ω') | trainSigma X_T] ω :=
  (rfl)

/-- **PPL compensator density**
$\xi_\theta(u; X^T) = V_\theta(u, X^T, X^V) \lambda_\theta(u \mid X^T)$
for an independent-thinning cross-validation split $(X^T, X^V)$. -/
def pplCompensator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam : S → PointConfig S → ℝ)
    (p : S → ℝ) (X_T X_V : Ω → PointConfig S) (u : S) (ω : Ω) : ℝ :=
  pplWeight P lam p X_T X_V u ω * lam u (X_T ω)

/-- Defining equation for `pplCompensator`. -/
theorem pplCompensator_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam : S → PointConfig S → ℝ) (p : S → ℝ) (X_T X_V : Ω → PointConfig S)
    (u : S) (ω : Ω) :
    pplCompensator P lam p X_T X_V u ω =
      pplWeight P lam p X_T X_V u ω * lam u (X_T ω) := (rfl)

/-- Active index set
$\mathcal{T}_k =
\{i \in \{1, \dots, k\} : \mathbf{x}_i^T \ne \emptyset, \mathbf{x}_i^V \ne \emptyset\}$
excluding cross-validation splits with an empty training or validation configuration. -/
def nonEmptySplitIndices {k : ℕ} (splits : Fin k → CVSplit S) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦ (splits i).train.pts.Nonempty ∧ (splits i).val.pts.Nonempty

omit [MeasurableSpace S] in
/-- Membership characterization for `nonEmptySplitIndices`. -/
@[simp, grind =]
theorem mem_nonEmptySplitIndices {k : ℕ} {splits : Fin k → CVSplit S} {i : Fin k} :
    i ∈ nonEmptySplitIndices splits ↔
      (splits i).train.pts.Nonempty ∧ (splits i).val.pts.Nonempty := by
  classical
  simp [nonEmptySplitIndices]

/-- **PPL $\mathcal{L}_1$ loss function**
$\mathcal{L}_1(\theta) = (\#\mathcal{T}_k)^{-1} \sum_{i \in \mathcal{T}_k}
|\mathcal{I}_{\xi_\theta}^{h_\theta}(A; \mathbf{x}_i^V, \mathbf{x}_i^T)|$. -/
def pplLoss1 (μ : Measure S) {k : ℕ} (T : Finset (Fin k)) (splits : Fin k → CVSplit S)
    (ξ h : S → PointConfig S → ℝ) (A : Set S) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ i ∈ T, |predictionError μ ξ h A (splits i).val (splits i).train|

/-- Defining equation for `pplLoss1`. -/
theorem pplLoss1_def (μ : Measure S) {k : ℕ} (T : Finset (Fin k)) (splits : Fin k → CVSplit S)
    (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    pplLoss1 μ T splits ξ h A =
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, |predictionError μ ξ h A (splits i).val (splits i).train| := (rfl)

/-- Nonnegativity of `pplLoss1`. -/
theorem pplLoss1_nonneg (μ : Measure S) {k : ℕ} (T : Finset (Fin k))
    (splits : Fin k → CVSplit S) (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    0 ≤ pplLoss1 μ T splits ξ h A :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T.card))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **PPL $\mathcal{L}_2$ loss function**
$\mathcal{L}_2(\theta) = (\#\mathcal{T}_k)^{-1} \sum_{i \in \mathcal{T}_k}
|\mathcal{I}_{\xi_\theta}^{h_\theta}(A; \mathbf{x}_i^V, \mathbf{x}_i^T)|^2$. -/
def pplLoss2 (μ : Measure S) {k : ℕ} (T : Finset (Fin k)) (splits : Fin k → CVSplit S)
    (ξ h : S → PointConfig S → ℝ) (A : Set S) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ i ∈ T, (predictionError μ ξ h A (splits i).val (splits i).train) ^ 2

/-- Defining equation for `pplLoss2`. -/
theorem pplLoss2_def (μ : Measure S) {k : ℕ} (T : Finset (Fin k)) (splits : Fin k → CVSplit S)
    (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    pplLoss2 μ T splits ξ h A =
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, (predictionError μ ξ h A (splits i).val (splits i).train) ^ 2 :=
  (rfl)

/-- Nonnegativity of `pplLoss2`. -/
theorem pplLoss2_nonneg (μ : Measure S) {k : ℕ} (T : Finset (Fin k))
    (splits : Fin k → CVSplit S) (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    0 ≤ pplLoss2 μ T splits ξ h A :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T.card))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **PPL $\mathcal{L}_3$ loss function**
$\mathcal{L}_3(\theta) = ((\#\mathcal{T}_k)^{-1} \sum_{i \in \mathcal{T}_k}
\mathcal{I}_{\xi_\theta}^{h_\theta}(A; \mathbf{x}_i^V, \mathbf{x}_i^T))^2$. -/
def pplLoss3 (μ : Measure S) {k : ℕ} (T : Finset (Fin k)) (splits : Fin k → CVSplit S)
    (ξ h : S → PointConfig S → ℝ) (A : Set S) : ℝ :=
  ((T.card : ℝ)⁻¹ * ∑ i ∈ T, predictionError μ ξ h A (splits i).val (splits i).train) ^ 2

/-- Defining equation for `pplLoss3`. -/
theorem pplLoss3_def (μ : Measure S) {k : ℕ} (T : Finset (Fin k)) (splits : Fin k → CVSplit S)
    (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    pplLoss3 μ T splits ξ h A =
      ((T.card : ℝ)⁻¹ * ∑ i ∈ T, predictionError μ ξ h A (splits i).val (splits i).train) ^ 2 :=
  (rfl)

/-- Nonnegativity of `pplLoss3`. -/
theorem pplLoss3_nonneg (μ : Measure S) {k : ℕ} (T : Finset (Fin k))
    (splits : Fin k → CVSplit S) (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    0 ≤ pplLoss3 μ T splits ξ h A :=
  sq_nonneg _

/-- Retention probability $p_k = \min(1, 1 / \sqrt{k}) \in [0, 1]$ used in Monte-Carlo
cross-validation (`\label{thm:TF}`, `main.tex:719`). -/
def mcRetentionProb (k : ℕ) : unitInterval :=
  ⟨min 1 (1 / Real.sqrt k),
    le_min zero_le_one (div_nonneg zero_le_one (Real.sqrt_nonneg k)), min_le_left _ _⟩

/-- Defining equation for `mcRetentionProb`. -/
theorem mcRetentionProb_def (k : ℕ) :
    (mcRetentionProb k : ℝ) = min 1 (1 / Real.sqrt k) := (rfl)

/-- For $k \ge 1$, `(mcRetentionProb k : ℝ) = 1 / Real.sqrt k`. -/
@[simp]
theorem mcRetentionProb_coe (k : ℕ) (hk : 1 ≤ k) : (mcRetentionProb k : ℝ) = 1 / Real.sqrt k := by
  rw [mcRetentionProb_def, min_eq_right]
  exact div_le_one_of_le₀ (Real.sqrt_one ▸ Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk))
    (Real.sqrt_nonneg k)

/-- For $k \ge 1$, `(mcRetentionProb k : ℝ) > 0`. -/
theorem mcRetentionProb_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (mcRetentionProb k : ℝ) :=
  (mcRetentionProb_coe k hk).symm ▸ div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))

/-- For $k \ge 2$, `(mcRetentionProb k : ℝ) < 1`. -/
theorem mcRetentionProb_lt_one (k : ℕ) (hk : 2 ≤ k) : (mcRetentionProb k : ℝ) < 1 := by
  rw [mcRetentionProb_coe k (by omega), div_lt_one (Real.sqrt_pos.mpr (by positivity))]
  simpa using Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < k) : (1 : ℝ) < k)

/-- Identity $k \cdot p_k^2 = 1$ for $k \ge 1$. -/
theorem mul_sq_mcRetentionProb (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (mcRetentionProb k : ℝ) ^ 2 = 1 := by
  rw [mcRetentionProb_coe k hk, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- **Monte-Carlo averaged cross-validation prediction error** (`\label{thm:TF}`, `main.tex:726`):
$p_k \sum_{i=1}^k \mathcal{I}_{\xi_{k,i}}^h(A; X_i^V, X_i^T)$. -/
def mcAvgPredError {Ω : Type*} (μ : Measure S) (h : S → PointConfig S → ℝ)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S) (p : ℕ → unitInterval)
    (A : Set S) (k : ℕ) (ω : Ω) : ℝ :=
  (p k : ℝ) * ∑ i : Fin k, predictionError μ (ξ k i) h A (X_V k i ω) (X_T k i ω)

/-- Defining equation for `mcAvgPredError`. -/
theorem mcAvgPredError_def {Ω : Type*} (μ : Measure S) (h : S → PointConfig S → ℝ)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S) (p : ℕ → unitInterval)
    (A : Set S) (k : ℕ) (ω : Ω) : mcAvgPredError μ h ξ X_T X_V p A k ω =
      (p k : ℝ) * ∑ i : Fin k, predictionError μ (ξ k i) h A (X_V k i ω) (X_T k i ω) := (rfl)

end EstimationAndPPL

end Papers.arxiv_2405_19523
