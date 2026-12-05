module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Analysis.Variational.MoreauDecomposition

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Problem Setup, Assumptions, Stochastic Reformulation, and Mini-batch SSP Algorithm

Core mathematical definitions and API lemmas for *Mini-batch stochastic subgradient for functional
constrained optimization* (`arXiv:2401.10616v1`):
- Finite-sum composite objective `F(x) = (1 / N) ∑ i, (f_i(x) + g_i(x))` over `Y ⊆ ℝ^n` subject to
  functional constraints `h_j(x) ≤ 0` (`j = 1 : m`), feasible set `X`, and optimal set `X^*`.
- Standing Assumptions 2.1–2.4: bounded gradient growth `(B, L)`, `(μ)`-strong convexity, bounded
  constraint subgradients `B_j`, and Hölderian constraint error bound `(c̄, q)`.
- Stochastic reformulation (`f(x, ζ)`, `g(x, ζ)`, `h(x, ξ)`), proper subset sampling vectors,
  partition sampling (`Finpartition`), and `τ`-nice sampling (`Finset.powersetCard`).
- Algorithm 1 (`Mini-batch SSP`) trajectory on the infinite product probability space
  `∏_{k : ℕ} (ℙ₁ × ℙ₂)`, Polyak hyperplane projection, and weighted iterate averages.

## Main declarations

- `Vec`, `compObj`, `objFun`, `feasibleSet`, `IsOptimalSol`, `optimalSet`, `maxConstr`.
- `HasBoundedObjGrad`, `HasStrongConvexSubgradOn`, `HasBoundedConstrSubgrad`, `HasHolderianGrowth`.
- `stochComponent`, `stochObj`, `stochConstr`, `IsUnbiasedObjSample`, `IsPositiveConstrSample`.
- `subsetInclusionProb`, `objSamplingVec`, `constrSamplingVec`, `partitionSamplingMeasure`,
  `niceSamplingMeasure`.
- `canonicalSubgrad`, `realProx`, `sspStep`, `sspIter`, `sspU`, `sspV`, `sspZ`, `trajMeasure`.
- `convStepWeight`, `convStepWeightSum`, `convErgodicAvg`, `strongErgodicWeightSum`,
  `strongErgodicAvg`, `strongFeasAvg`, `constrStepsizeConst`, `strongSwitchIndex`, `strongTheta`.

## Source correspondence

- `minibatch_subgradient2022.tex`, Sections 1–4 (`\eqref{eq:prob}`,
  `\label{assumption1}`–`\label{assumption4}`,
  `\eqref{eq:reformulation_f}`–`\eqref{samplingVector2}`, Algorithm 1
  `\eqref{eq:algstep1}`–`\eqref{eq:algstep2}`, `\eqref{C}`, `\eqref{eq:alk}`, and Section 4.2).

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes` for statement
discrepancies in Sections 3–4 proved in `Papers/arxiv_2401_10616/Counterexamples.lean`.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

@[expose] public section

/-! ### 1. Deterministic Problem Setup (`\eqref{eq:prob}`) -/

/-- Ambient `n`-dimensional Euclidean space `ℝ^n` equipped with the standard Euclidean inner
product and norm. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Component function `F_i(x) = f_i(x) + g_i(x)` of the finite-sum composite objective. -/
noncomputable def compObj {n N : ℕ} (f g : Fin N → Vec n → ℝ) (i : Fin N) (x : Vec n) : ℝ :=
  f i x + g i x

/-- Definitional unfolding of `compObj`. -/
theorem compObj_def {n N : ℕ} (f g : Fin N → Vec n → ℝ) (i : Fin N) (x : Vec n) :
    compObj f g i x = f i x + g i x := rfl

/-- Evaluation of `compObj` at `x`. -/
@[simp, grind =] theorem compObj_apply {n N : ℕ} (f g : Fin N → Vec n → ℝ) (i : Fin N)
    (x : Vec n) : compObj f g i x = f i x + g i x := rfl

/-- Finite-sum composite objective `F(x) = (1 / N) ∑_{i=1}^N (f_i(x) + g_i(x))`. -/
noncomputable def objFun {n N : ℕ} (f g : Fin N → Vec n → ℝ) (x : Vec n) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, compObj f g i x

/-- Definitional unfolding of `objFun`. -/
theorem objFun_def {n N : ℕ} (f g : Fin N → Vec n → ℝ) (x : Vec n) :
    objFun f g x = (1 / (N : ℝ)) * ∑ i : Fin N, compObj f g i x := rfl

/-- Evaluation of `objFun` at `x`. -/
@[simp, grind =] theorem objFun_apply {n N : ℕ} (f g : Fin N → Vec n → ℝ) (x : Vec n) :
    objFun f g x = (1 / (N : ℝ)) * ∑ i : Fin N, (f i x + g i x) := rfl

/-- Feasible set `X = {x ∈ Y | ∀ j, h_j(x) ≤ 0}` of the constrained optimization domain. -/
def feasibleSet {n m : ℕ} (Y : Set (Vec n)) (h : Fin m → Vec n → ℝ) : Set (Vec n) :=
  {x ∈ Y | ∀ j : Fin m, h j x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {n m : ℕ} (Y : Set (Vec n)) (h : Fin m → Vec n → ℝ) :
    feasibleSet Y h = {x ∈ Y | ∀ j : Fin m, h j x ≤ 0} := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =] theorem mem_feasibleSet_iff {n m : ℕ} {Y : Set (Vec n)}
    {h : Fin m → Vec n → ℝ} {x : Vec n} :
    x ∈ feasibleSet Y h ↔ x ∈ Y ∧ ∀ j : Fin m, h j x ≤ 0 := Iff.rfl

/-- `feasibleSet Y h` is a subset of the base constraint set `Y`. -/
theorem feasibleSet_subset_domain {n m : ℕ} (Y : Set (Vec n)) (h : Fin m → Vec n → ℝ) :
    feasibleSet Y h ⊆ Y := fun _ hx ↦ hx.1

/-- Optimality predicate: `xStar ∈ X`, `F(xStar) = Fstar`, and `Fstar ≤ F(x)` for all `x ∈ X`. -/
def IsOptimalSol {n N m : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (h : Fin m → Vec n → ℝ) (Fstar : ℝ) (xStar : Vec n) : Prop :=
  xStar ∈ feasibleSet Y h ∧ objFun f g xStar = Fstar ∧ ∀ x ∈ feasibleSet Y h, Fstar ≤ objFun f g x

/-- Definitional unfolding of `IsOptimalSol`. -/
theorem isOptimalSol_def {n N m : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (h : Fin m → Vec n → ℝ) (Fstar : ℝ) (xStar : Vec n) :
    IsOptimalSol Y f g h Fstar xStar =
      (xStar ∈ feasibleSet Y h ∧ objFun f g xStar = Fstar ∧
        ∀ x ∈ feasibleSet Y h, Fstar ≤ objFun f g x) := rfl

/-- Equivalence characterization for `IsOptimalSol`. -/
@[simp, grind =] theorem isOptimalSol_iff {n N m : ℕ} {Y : Set (Vec n)}
    {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ} {Fstar : ℝ} {xStar : Vec n} :
    IsOptimalSol Y f g h Fstar xStar ↔
      xStar ∈ feasibleSet Y h ∧ objFun f g xStar = Fstar ∧
        ∀ x ∈ feasibleSet Y h, Fstar ≤ objFun f g x := Iff.rfl

/-- Optimal solution set `X^* = {x ∈ X | F(x) = F^*}`. -/
def optimalSet {n N m : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (h : Fin m → Vec n → ℝ) (Fstar : ℝ) : Set (Vec n) :=
  {xStar | IsOptimalSol Y f g h Fstar xStar}

/-- Definitional unfolding of `optimalSet`. -/
theorem optimalSet_def {n N m : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (h : Fin m → Vec n → ℝ) (Fstar : ℝ) :
    optimalSet Y f g h Fstar = {xStar | IsOptimalSol Y f g h Fstar xStar} := rfl

/-- Membership characterization for `optimalSet`. -/
@[simp, grind =] theorem mem_optimalSet_iff {n N m : ℕ} {Y : Set (Vec n)}
    {f g : Fin N → Vec n → ℝ} {h : Fin m → Vec n → ℝ} {Fstar : ℝ} {xStar : Vec n} :
    xStar ∈ optimalSet Y f g h Fstar ↔ IsOptimalSol Y f g h Fstar xStar := Iff.rfl

/-- `optimalSet` is a subset of `feasibleSet`. -/
theorem optimalSet_subset_feasibleSet {n N m : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (h : Fin m → Vec n → ℝ) (Fstar : ℝ) :
    optimalSet Y f g h Fstar ⊆ feasibleSet Y h := fun _ hx ↦ hx.1

/-- Pointwise maximum constraint violation `max_{j = 1 : m} h_j(y)`. -/
noncomputable def maxConstr {n m : ℕ} (h : Fin m → Vec n → ℝ) (y : Vec n) : ℝ :=
  ⨆ j : Fin m, h j y

/-- Definitional unfolding of `maxConstr`. -/
theorem maxConstr_def {n m : ℕ} (h : Fin m → Vec n → ℝ) (y : Vec n) :
    maxConstr h y = ⨆ j : Fin m, h j y := rfl

/-- For nonempty constraint families `[NeZero m]`, `maxConstr h y ≤ r` iff every `h j y ≤ r`. -/
@[simp, grind =] theorem maxConstr_le_iff {n m : ℕ} [NeZero m] {h : Fin m → Vec n → ℝ}
    {y : Vec n} {r : ℝ} : maxConstr h y ≤ r ↔ ∀ j : Fin m, h j y ≤ r :=
  ciSup_le_iff (Finite.bddAbove_range _)

/-- Each constraint `h j y` is bounded above by `maxConstr h y`. -/
theorem le_maxConstr {n m : ℕ} (h : Fin m → Vec n → ℝ) (y : Vec n) (j : Fin m) :
    h j y ≤ maxConstr h y :=
  le_ciSup (Finite.bddAbove_range (fun j : Fin m ↦ h j y)) j

/-! ### 2. Standing Assumptions (Assumptions 2.1–2.4) -/

/-- Bounded objective gradient growth condition on `Y` with constants `B ≥ 0` and `L ≥ 0`. -/
def HasBoundedObjGrad {n N : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (Fstar B L : ℝ) : Prop :=
  0 ≤ B ∧ 0 ≤ L ∧
    ∀ x ∈ Y, ∀ (df dg : Fin N → Vec n),
      (∀ i, df i ∈ Optimization.hilbertSubdiff (f i) x) →
      (∀ i, dg i ∈ Optimization.hilbertSubdiff (g i) x) →
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖df i + dg i‖ ^ 2 ≤ B ^ 2 + L * (objFun f g x - Fstar)

/-- Definitional unfolding of `HasBoundedObjGrad`. -/
theorem hasBoundedObjGrad_def {n N : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (Fstar B L : ℝ) :
    HasBoundedObjGrad Y f g Fstar B L =
      (0 ≤ B ∧ 0 ≤ L ∧
        ∀ x ∈ Y, ∀ (df dg : Fin N → Vec n),
          (∀ i, df i ∈ Optimization.hilbertSubdiff (f i) x) →
          (∀ i, dg i ∈ Optimization.hilbertSubdiff (g i) x) →
          (1 / (N : ℝ)) * ∑ i : Fin N, ‖df i + dg i‖ ^ 2 ≤
            B ^ 2 + L * (objFun f g x - Fstar)) := rfl

/-- Subgradient `μ`-strong convexity condition of `F` on `Y` with modulus `μ ≥ 0`. -/
def HasStrongConvexSubgradOn {n : ℕ} (Y : Set (Vec n)) (μ : ℝ) (F : Vec n → ℝ) : Prop :=
  0 ≤ μ ∧ ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff F x,
    F x + ⟪s, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ F y

/-- Definitional unfolding of `HasStrongConvexSubgradOn`. -/
theorem hasStrongConvexSubgradOn_def {n : ℕ} (Y : Set (Vec n)) (μ : ℝ) (F : Vec n → ℝ) :
    HasStrongConvexSubgradOn Y μ F =
      (0 ≤ μ ∧ ∀ x ∈ Y, ∀ y ∈ Y, ∀ s ∈ Optimization.hilbertSubdiff F x,
        F x + ⟪s, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ F y) := rfl

/-- Mathlib's `StrongConvexOn Set.univ μ F` implies `HasStrongConvexSubgradOn Y μ F` for any
set `Y` when `0 ≤ μ`. -/
theorem HasStrongConvexSubgradOn.of_strongConvexOn {n : ℕ} {Y : Set (Vec n)} {μ : ℝ}
    {F : Vec n → ℝ} (hμ : 0 ≤ μ) (hstrong : StrongConvexOn Set.univ μ F) :
    HasStrongConvexSubgradOn Y μ F := by
  refine ⟨hμ, fun x _ y _ s hs ↦ ?_⟩
  rw [strongConvexOn_iff_convex] at hstrong
  rw [Optimization.mem_hilbertSubdiff_iff] at hs
  set φ : Vec n → ℝ := fun z ↦ F z - μ / 2 * ‖z‖ ^ 2
  have hsq : ‖y‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have h := norm_add_sq_real x (y - x)
    rw [add_sub_cancel] at h
    linarith
  suffices hφ : φ x + (⟪s, y - x⟫_ℝ - μ * ⟪x, y - x⟫_ℝ) ≤ φ y by
    dsimp only [φ] at hφ
    have hmul : μ / 2 * (‖y‖ ^ 2 - ‖x‖ ^ 2) = μ * ⟪x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 := by
      linear_combination (μ / 2) * hsq
    linarith
  have hsec : ∀ ε > 0, φ x + (⟪s, y - x⟫_ℝ - μ * ⟪x, y - x⟫_ℝ) ≤ φ y + ε := by
    intro ε hε
    by_cases hxy : y = x
    · subst hxy; simp; linarith
    have hdy : 0 < ‖y - x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    set t : ℝ := min (1 / 2) (ε / (μ / 2 * ‖y - x‖ ^ 2 + 1))
    have ht0 : 0 < t := by
      refine lt_min (by norm_num) ?_
      positivity
    have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hconv := hstrong.2 (Set.mem_univ x) (Set.mem_univ y) h1mt ht0.le (sub_add_cancel 1 t)
    set z : Vec n := (1 - t) • x + t • y
    have hzx : z - x = t • (y - x) := by
      dsimp only [z]; module
    have hsub := hs z
    rw [hzx, inner_smul_right] at hsub
    have hzsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫_ℝ + t ^ 2 * ‖y - x‖ ^ 2 := by
      have h := norm_add_sq_real x (z - x)
      rw [add_sub_cancel, hzx, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le] at h
      linarith [mul_pow t ‖y - x‖]
    have hconv' : φ z ≤ (1 - t) * φ x + t * φ y := by
      simpa [z, smul_eq_mul] using hconv
    have hbound : t * (φ x + (⟪s, y - x⟫_ℝ - μ * ⟪x, y - x⟫_ℝ)) ≤
        t * φ y + t ^ 2 * (μ / 2 * ‖y - x‖ ^ 2) := by
      dsimp only [φ] at hconv' ⊢
      nlinarith
    have htε : t * (μ / 2 * ‖y - x‖ ^ 2) ≤ ε := by
      have hle : t ≤ ε / (μ / 2 * ‖y - x‖ ^ 2 + 1) := min_le_right _ _
      have hpos : 0 < μ / 2 * ‖y - x‖ ^ 2 + 1 := by positivity
      have hmul : t * (μ / 2 * ‖y - x‖ ^ 2 + 1) ≤ ε := (le_div_iff₀ hpos).mp hle
      nlinarith
    have hdiv : φ x + (⟪s, y - x⟫_ℝ - μ * ⟪x, y - x⟫_ℝ) ≤
        φ y + t * (μ / 2 * ‖y - x‖ ^ 2) := by
      nlinarith
    linarith
  exact le_of_forall_pos_le_add hsec

/-- Bounded constraint subgradients predicate for `h_j` on `Y` with constants `B_j > 0`. -/
def HasBoundedConstrSubgrad {n m : ℕ} (Y : Set (Vec n)) (h : Fin m → Vec n → ℝ)
    (B_h : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, 0 < B_h j ∧ Optimization.HasBoundedSubgradOn Y (h j) (B_h j)

/-- Definitional unfolding of `HasBoundedConstrSubgrad`. -/
theorem hasBoundedConstrSubgrad_def {n m : ℕ} (Y : Set (Vec n)) (h : Fin m → Vec n → ℝ)
    (B_h : Fin m → ℝ) :
    HasBoundedConstrSubgrad Y h B_h =
      ∀ j : Fin m, 0 < B_h j ∧ Optimization.HasBoundedSubgradOn Y (h j) (B_h j) := rfl

/-- Hölderian constraint growth condition on `Y` with constants `c̄ > 0` and `q ≥ 1`. -/
def HasHolderianGrowth {n m : ℕ} (Y : Set (Vec n)) (h : Fin m → Vec n → ℝ)
    (cbar q : ℝ) : Prop :=
  0 < cbar ∧ 1 ≤ q ∧ ∀ y ∈ Y,
    (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤ cbar * (max 0 (maxConstr h y)) ^ 2

/-- Definitional unfolding of `HasHolderianGrowth`. -/
theorem hasHolderianGrowth_def {n m : ℕ} (Y : Set (Vec n)) (h : Fin m → Vec n → ℝ)
    (cbar q : ℝ) :
    HasHolderianGrowth Y h cbar q =
      (0 < cbar ∧ 1 ≤ q ∧ ∀ y ∈ Y,
        (Metric.infDist y (feasibleSet Y h)) ^ (2 * q) ≤
          cbar * (max 0 (maxConstr h y)) ^ 2) := rfl

/-! ### 3. Stochastic Reformulation & Sampling Distributions
    (`\eqref{eq:reformulation_f}`–`\eqref{samplingVector2}`) -/

/-- Stochastic component average `(1 / N) ∑_{i=1}^N ζ_i φ_i(x)`. -/
noncomputable def stochComponent {n N : ℕ} (φ : Fin N → Vec n → ℝ) (zeta : Fin N → ℝ)
    (x : Vec n) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, zeta i * φ i x

/-- Definitional unfolding of `stochComponent`. -/
theorem stochComponent_def {n N : ℕ} (φ : Fin N → Vec n → ℝ) (zeta : Fin N → ℝ) (x : Vec n) :
    stochComponent φ zeta x = (1 / (N : ℝ)) * ∑ i : Fin N, zeta i * φ i x := rfl

/-- Evaluation of `stochComponent` at `x`. -/
@[simp, grind =] theorem stochComponent_apply {n N : ℕ} (φ : Fin N → Vec n → ℝ)
    (zeta : Fin N → ℝ) (x : Vec n) :
    stochComponent φ zeta x = (1 / (N : ℝ)) * ∑ i : Fin N, zeta i * φ i x := rfl

/-- Stochastic composite objective `F(x, ζ) = f(x, ζ) + g(x, ζ)`. -/
noncomputable def stochObj {n N : ℕ} (f g : Fin N → Vec n → ℝ) (zeta : Fin N → ℝ)
    (x : Vec n) : ℝ :=
  stochComponent f zeta x + stochComponent g zeta x

/-- Definitional unfolding of `stochObj`. -/
theorem stochObj_def {n N : ℕ} (f g : Fin N → Vec n → ℝ) (zeta : Fin N → ℝ) (x : Vec n) :
    stochObj f g zeta x = stochComponent f zeta x + stochComponent g zeta x := rfl

/-- Evaluation of `stochObj` at `x`. -/
@[simp, grind =] theorem stochObj_apply {n N : ℕ} (f g : Fin N → Vec n → ℝ) (zeta : Fin N → ℝ)
    (x : Vec n) : stochObj f g zeta x = stochComponent f zeta x + stochComponent g zeta x := rfl

/-- Stochastic functional constraint `h(x, ξ) = max_{j = 1 : m} (ξ_j h_j(x))`. -/
noncomputable def stochConstr {n m : ℕ} (h : Fin m → Vec n → ℝ) (xi : Fin m → ℝ)
    (x : Vec n) : ℝ :=
  ⨆ j : Fin m, xi j * h j x

/-- Definitional unfolding of `stochConstr`. -/
theorem stochConstr_def {n m : ℕ} (h : Fin m → Vec n → ℝ) (xi : Fin m → ℝ) (x : Vec n) :
    stochConstr h xi x = ⨆ j : Fin m, xi j * h j x := rfl

/-- Evaluation of `stochConstr` at `x`. -/
@[simp, grind =] theorem stochConstr_apply {n m : ℕ} (h : Fin m → Vec n → ℝ) (xi : Fin m → ℝ)
    (x : Vec n) : stochConstr h xi x = ⨆ j : Fin m, xi j * h j x := rfl

/-- For `[NeZero m]`, `stochConstr h xi x ≤ r` iff every `xi j * h j x ≤ r`. -/
theorem stochConstr_le_iff {n m : ℕ} [NeZero m] {h : Fin m → Vec n → ℝ}
    {xi : Fin m → ℝ} {x : Vec n} {r : ℝ} :
    stochConstr h xi x ≤ r ↔ ∀ j : Fin m, xi j * h j x ≤ r :=
  ciSup_le_iff (Finite.bddAbove_range _)

/-- Each weighted constraint `xi j * h j x` is bounded above by `stochConstr h xi x`. -/
theorem le_stochConstr {n m : ℕ} (h : Fin m → Vec n → ℝ) (xi : Fin m → ℝ) (x : Vec n)
    (j : Fin m) : xi j * h j x ≤ stochConstr h xi x :=
  le_ciSup (Finite.bddAbove_range (fun j : Fin m ↦ xi j * h j x)) j

/-- Unbiased nonnegative objective sampling distribution: `ζ_i(ω) ≥ 0` and `𝔼[ζ_i] = 1` for all
`i`. -/
def IsUnbiasedObjSample {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) : Prop :=
  (∀ ω i, 0 ≤ zeta ω i) ∧ ∀ i : Fin N, ∫ ω, zeta ω i ∂P₁ = 1

/-- Definitional unfolding of `IsUnbiasedObjSample`. -/
theorem isUnbiasedObjSample_def {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) :
    IsUnbiasedObjSample P₁ zeta =
      ((∀ ω i, 0 ≤ zeta ω i) ∧ ∀ i : Fin N, ∫ ω, zeta ω i ∂P₁ = 1) := rfl

/-- Equivalence characterization for `IsUnbiasedObjSample`. -/
@[grind =] theorem isUnbiasedObjSample_iff {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} {zeta : Ω₁ → Fin N → ℝ} :
    IsUnbiasedObjSample P₁ zeta ↔
      (∀ ω i, 0 ≤ zeta ω i) ∧ ∀ i : Fin N, ∫ ω, zeta ω i ∂P₁ = 1 := Iff.rfl

/-- Bounded positive-mean constraint sampling distribution: `0 ≤ ξ_j(ω) ≤ ξ̄` and `𝔼[ξ_j] > 0`
for all `j`. -/
def IsPositiveConstrSample {m : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (P₂ : Measure Ω₂) (xi : Ω₂ → Fin m → ℝ) (xiBar : ℝ) : Prop :=
  (∀ ω j, 0 ≤ xi ω j ∧ xi ω j ≤ xiBar) ∧ ∀ j : Fin m, 0 < ∫ ω, xi ω j ∂P₂

/-- Definitional unfolding of `IsPositiveConstrSample`. -/
theorem isPositiveConstrSample_def {m : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (P₂ : Measure Ω₂) (xi : Ω₂ → Fin m → ℝ) (xiBar : ℝ) :
    IsPositiveConstrSample P₂ xi xiBar =
      ((∀ ω j, 0 ≤ xi ω j ∧ xi ω j ≤ xiBar) ∧ ∀ j : Fin m, 0 < ∫ ω, xi ω j ∂P₂) := rfl

/-- Equivalence characterization for `IsPositiveConstrSample`. -/
@[grind =] theorem isPositiveConstrSample_iff {m : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    {P₂ : Measure Ω₂} {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ} :
    IsPositiveConstrSample P₂ xi xiBar ↔
      (∀ ω j, 0 ≤ xi ω j ∧ xi ω j ≤ xiBar) ∧ ∀ j : Fin m, 0 < ∫ ω, xi ω j ∂P₂ := Iff.rfl

/-- Inclusion probability `p_i = ℙ[i ∈ S]` for a subset-valued random variable under `P`. -/
noncomputable def subsetInclusionProb {d : ℕ} (P : Measure (Finset (Fin d))) (i : Fin d) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ i ∈ I), P.real {I}

/-- Definitional unfolding of `subsetInclusionProb`. -/
theorem subsetInclusionProb_def {d : ℕ} (P : Measure (Finset (Fin d))) (i : Fin d) :
    subsetInclusionProb P i =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ i ∈ I), P.real {I} := rfl

/-- Proper objective sampling vector `ζ_i(I) = 1_{i ∈ I} / p_i`. -/
noncomputable def objSamplingVec {N : ℕ} (P : Measure (Finset (Fin N)))
    (I : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ I then (subsetInclusionProb P i)⁻¹ else 0

/-- Definitional unfolding of `objSamplingVec`. -/
theorem objSamplingVec_def {N : ℕ} (P : Measure (Finset (Fin N)))
    (I : Finset (Fin N)) (i : Fin N) :
    objSamplingVec P I i = if i ∈ I then (subsetInclusionProb P i)⁻¹ else 0 := rfl

/-- Proper constraint sampling vector `ξ_j(I) = 1_{j ∈ I}`. -/
noncomputable def constrSamplingVec {m : ℕ} (I : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ I then 1 else 0

/-- Definitional unfolding of `constrSamplingVec`. -/
theorem constrSamplingVec_def {m : ℕ} (I : Finset (Fin m)) (j : Fin m) :
    constrSamplingVec I j = if j ∈ I then 1 else 0 := rfl

/-- Uniform partition sampling measure on the parts of a `Finpartition` of `Finset.univ`. -/
noncomputable def partitionSamplingMeasure {d : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin d))) : Measure (Finset (Fin d)) :=
  Measure.uniformOfFinset P.parts

/-- Definitional unfolding of `partitionSamplingMeasure`. -/
theorem partitionSamplingMeasure_def {d : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin d))) :
    partitionSamplingMeasure P = Measure.uniformOfFinset P.parts := rfl

/-- Uniform `τ`-nice sampling measure on `τ`-element subsets of `Finset.univ : Finset (Fin d)`. -/
noncomputable def niceSamplingMeasure (d τ : ℕ) : Measure (Finset (Fin d)) :=
  Measure.uniformOfFinset ((Finset.univ : Finset (Fin d)).powersetCard τ)

/-- Definitional unfolding of `niceSamplingMeasure`. -/
theorem niceSamplingMeasure_def (d τ : ℕ) :
    niceSamplingMeasure d τ =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin d)).powersetCard τ) := rfl

/-! ### 4. Algorithm 1 (`Mini-batch SSP`) & Product Trajectory Law -/

/-- Canonical minimum-norm subgradient selector `Π_{∂φ(x)}(0)`. -/
noncomputable def canonicalSubgrad {n : ℕ} (φ : Vec n → ℝ) (x : Vec n) : Vec n :=
  Optimization.metricProj (Optimization.hilbertSubdiff φ x) 0

/-- Definitional unfolding of `canonicalSubgrad`. -/
theorem canonicalSubgrad_def {n : ℕ} (φ : Vec n → ℝ) (x : Vec n) :
    canonicalSubgrad φ x = Optimization.metricProj (Optimization.hilbertSubdiff φ x) 0 := rfl

/-- For any globally convex `φ : Vec n → ℝ`, `canonicalSubgrad φ x` belongs to `∂φ(x)`. -/
theorem canonicalSubgrad_mem_hilbertSubdiff {n : ℕ} {φ : Vec n → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x : Vec n) :
    canonicalSubgrad φ x ∈ Optimization.hilbertSubdiff φ x := by
  have hne : (Optimization.hilbertSubdiff φ x).Nonempty :=
    TauCeti.nonempty_subdifferential_innerₗ_coe hφ
      (ConvexOn.locallyLipschitz hφ).continuous.continuousAt
  exact Optimization.metricProj_mem hne (Optimization.isClosed_hilbertSubdiff φ x)
    (Optimization.convex_hilbertSubdiff φ x) 0

/-- Real-valued proximal operator `prox_{α ψ}(x)` for `α > 0`. -/
noncomputable def realProx {n : ℕ} (ψ : Vec n → ℝ) (α : ℝ) (x : Vec n) : Vec n :=
  TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) ⟨max α 0, le_max_right α 0⟩ x

/-- Definitional unfolding of `realProx`. -/
theorem realProx_def {n : ℕ} (ψ : Vec n → ℝ) (α : ℝ) (x : Vec n) :
    realProx ψ α x =
      TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) ⟨max α 0, le_max_right α 0⟩ x := rfl

/-- First-order optimality of `realProx`: for `0 < α` and globally convex `ψ : Vec n → ℝ`,
`(1 / α) • (x - realProx ψ α x) ∈ ∂ψ(realProx ψ α x)`. -/
theorem smul_sub_realProx_mem_hilbertSubdiff {n : ℕ} {ψ : Vec n → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {α : ℝ} (hα : 0 < α) (x : Vec n) :
    (1 / α) • (x - realProx ψ α x) ∈ Optimization.hilbertSubdiff ψ (realProx ψ α x) := by
  have hτ : (0 : NNReal) < ⟨max α 0, le_max_right α 0⟩ := by
    change (0 : ℝ) < max α 0
    exact lt_of_lt_of_le hα (le_max_left α 0)
  have hmax : max α 0 = α := max_eq_left hα.le
  have hepi : Convex ℝ {p : Vec n × ℝ | ((ψ p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using convexOn_iff_convex_epigraph.mp hψ
  have hlsc : LowerSemicontinuous (fun z : Vec n ↦ (ψ z : EReal)) :=
    (continuous_coe_real_ereal.comp (ConvexOn.locallyLipschitz hψ).continuous).lowerSemicontinuous
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (TauCeti.isProper_coe ψ) hepi hlsc hτ x
  rw [Optimization.hilbertSubdiff_def, realProx_def]
  convert hsub using 2
  simp [hmax, one_div]
  rfl

/-- One iteration of `Mini-batch SSP`: returns `(u_k, v_k, z_k, x_{k+1})`. -/
noncomputable def sspStep {n N m : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (h : Fin m → Vec n → ℝ) (zeta_k : Fin N → ℝ) (xi_k : Fin m → ℝ)
    (α_k β : ℝ) (x_k : Vec n) : Vec n × Vec n × Vec n × Vec n :=
  let u_k := realProx (stochComponent g zeta_k) α_k
    (x_k - α_k • canonicalSubgrad (stochComponent f zeta_k) x_k)
  let v_k := Optimization.metricProj Y u_k
  let hval := stochConstr h xi_k v_k
  let dh := canonicalSubgrad (stochConstr h xi_k) v_k
  let z_k := if hval ≤ 0 then v_k else v_k - (β * hval / ‖dh‖ ^ 2) • dh
  let x_next := Optimization.metricProj Y z_k
  (u_k, v_k, z_k, x_next)

/-- Definitional unfolding of `sspStep`. -/
theorem sspStep_def {n N m : ℕ} (Y : Set (Vec n)) (f g : Fin N → Vec n → ℝ)
    (h : Fin m → Vec n → ℝ) (zeta_k : Fin N → ℝ) (xi_k : Fin m → ℝ)
    (α_k β : ℝ) (x_k : Vec n) :
    sspStep Y f g h zeta_k xi_k α_k β x_k =
      let u_k := realProx (stochComponent g zeta_k) α_k
        (x_k - α_k • canonicalSubgrad (stochComponent f zeta_k) x_k)
      let v_k := Optimization.metricProj Y u_k
      let hval := stochConstr h xi_k v_k
      let dh := canonicalSubgrad (stochConstr h xi_k) v_k
      let z_k := if hval ≤ 0 then v_k else v_k - (β * hval / ‖dh‖ ^ 2) • dh
      let x_next := Optimization.metricProj Y z_k
      (u_k, v_k, z_k, x_next) := rfl

/-- Primal iterate sequence `x_k` of `Mini-batch SSP` along a sample path `ω : ℕ → Ω₁ × Ω₂`. -/
noncomputable def sspIter {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) : ℕ → Vec n
  | 0 => x₀
  | k + 1 => (sspStep Y f g h (zeta (ω k).1) (xi (ω k).2) (α k) β
      (sspIter Y f g h zeta xi α β x₀ ω k)).2.2.2

/-- Proximal iterate `u_k` of `Mini-batch SSP`. -/
noncomputable def sspU {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) : Vec n :=
  (sspStep Y f g h (zeta (ω k).1) (xi (ω k).2) (α k) β
    (sspIter Y f g h zeta xi α β x₀ ω k)).1

/-- Domain-projected iterate `v_k = Π_Y(u_k)` of `Mini-batch SSP`. -/
noncomputable def sspV {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) : Vec n :=
  (sspStep Y f g h (zeta (ω k).1) (xi (ω k).2) (α k) β
    (sspIter Y f g h zeta xi α β x₀ ω k)).2.1

/-- Polyak subgradient step `z_k` of `Mini-batch SSP`. -/
noncomputable def sspZ {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) : Vec n :=
  (sspStep Y f g h (zeta (ω k).1) (xi (ω k).2) (α k) β
    (sspIter Y f g h zeta xi α β x₀ ω k)).2.2.1

/-- Definitional unfolding of `sspU`. -/
theorem sspU_def {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspU Y f g h zeta xi α β x₀ ω k =
      (sspStep Y f g h (zeta (ω k).1) (xi (ω k).2) (α k) β
        (sspIter Y f g h zeta xi α β x₀ ω k)).1 := rfl

/-- Definitional unfolding of `sspV`. -/
theorem sspV_def {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspV Y f g h zeta xi α β x₀ ω k =
      (sspStep Y f g h (zeta (ω k).1) (xi (ω k).2) (α k) β
        (sspIter Y f g h zeta xi α β x₀ ω k)).2.1 := rfl

/-- Definitional unfolding of `sspZ`. -/
theorem sspZ_def {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspZ Y f g h zeta xi α β x₀ ω k =
      (sspStep Y f g h (zeta (ω k).1) (xi (ω k).2) (α k) β
        (sspIter Y f g h zeta xi α β x₀ ω k)).2.2.1 := rfl

/-- `sspIter` at `0` is `x₀`. -/
@[simp, grind =] theorem sspIter_zero {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) :
    sspIter Y f g h zeta xi α β x₀ ω 0 = x₀ := rfl

/-- `sspIter` at `k + 1` is `Π_Y(z_k)`. -/
@[simp, grind =] theorem sspIter_succ {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspIter Y f g h zeta xi α β x₀ ω (k + 1) =
      Optimization.metricProj Y (sspZ Y f g h zeta xi α β x₀ ω k) := rfl

/-- `sspV k` equals `Π_Y(u_k)`. -/
@[simp, grind =] theorem sspV_eq_metricProj {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspV Y f g h zeta xi α β x₀ ω k =
      Optimization.metricProj Y (sspU Y f g h zeta xi α β x₀ ω k) := rfl

/-- Every `sspV k` lies in `Y` when `Y` is nonempty, closed, and convex. -/
theorem sspV_mem {n N m : ℕ} {Ω₁ Ω₂ : Type*} {Y : Set (Vec n)}
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspV Y f g h zeta xi α β x₀ ω k ∈ Y :=
  Optimization.metricProj_mem hne hclosed hconv _

/-- Every `sspIter k` lies in `Y` when `x₀ ∈ Y` and `Y` is closed and convex. -/
theorem sspIter_mem {n N m : ℕ} {Ω₁ Ω₂ : Type*} {Y : Set (Vec n)}
    (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {x₀ : Vec n} (hx₀ : x₀ ∈ Y) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspIter Y f g h zeta xi α β x₀ ω k ∈ Y := by
  cases k with
  | zero => exact hx₀
  | succ k => exact Optimization.metricProj_mem ⟨x₀, hx₀⟩ hclosed hconv _

/-- Infinite product probability measure `∏_{k : ℕ} (P₁ × P₂)` governing i.i.d. mini-batch draws
`(ζ_k, ξ_k)` in `Mini-batch SSP`. -/
noncomputable def trajMeasure {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) : Measure (ℕ → Ω₁ × Ω₂) :=
  Measure.infinitePi (fun _ : ℕ ↦ P₁.prod P₂)

/-- Definitional unfolding of `trajMeasure`. -/
theorem trajMeasure_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) :
    trajMeasure P₁ P₂ = Measure.infinitePi (fun _ : ℕ ↦ P₁.prod P₂) := rfl

/-- `trajMeasure P₁ P₂` is a probability measure whenever `P₁` and `P₂` are. -/
noncomputable instance instIsProbabilityMeasureTrajMeasure {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IsProbabilityMeasure (trajMeasure P₁ P₂) := by
  rw [trajMeasure_def]
  infer_instance

/-- Distance `Metric.infDist x X` to a nonempty closed convex set `X ⊆ ℝ^n` equals
`‖x - Optimization.metricProj X x‖`. -/
theorem infDist_eq_norm_sub_metricProj {n : ℕ} {X : Set (Vec n)}
    (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X) (x : Vec n) :
    Metric.infDist x X = ‖x - Optimization.metricProj X x‖ := by
  rw [Metric.infDist_eq_iInf, Optimization.metricProj_eq_hilbertProjection hne hclosed hconv,
    GameTheory.norm_sub_hilbertProjection_eq_iInf]
  rfl

/-- `sspIter` at time `k` depends only on the first `k` noise draws `ω 0, …, ω (k - 1)`. -/
theorem sspIter_congr_prefix {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) {ω ω' : ℕ → Ω₁ × Ω₂} (k : ℕ)
    (hω : ∀ t < k, ω t = ω' t) :
    sspIter Y f g h zeta xi α β x₀ ω k = sspIter Y f g h zeta xi α β x₀ ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sspIter_succ, sspZ, sspStep]
    rw [ih (fun t ht ↦ hω t (Nat.lt_succ_of_lt ht)), hω k (Nat.lt_succ_self k)]

/-- `sspV` at time `k` depends only on the first `k + 1` noise draws `ω 0, …, ω k`. -/
theorem sspV_congr_prefix {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) {ω ω' : ℕ → Ω₁ × Ω₂} (k : ℕ)
    (hω : ∀ t ≤ k, ω t = ω' t) :
    sspV Y f g h zeta xi α β x₀ ω k = sspV Y f g h zeta xi α β x₀ ω' k := by
  simp only [sspV, sspStep]
  rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ k (fun t ht ↦ hω t ht.le),
    hω k le_rfl]

/-- Expectation of a function of the first `k + 1` draws `(ω 0, …, ω k)` under `trajMeasure`
splits into the product integral over the first `k` draws and the independent `(k)`-th draw. -/
theorem integral_trajMeasure_step {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (k : ℕ) (Ψ : (Fin (k + 1) → Ω₁ × Ω₂) → ℝ) :
    ∫ ω, Ψ (fun t : Fin (k + 1) ↦ ω t.1) ∂(trajMeasure P₁ P₂) =
      ∫ ω_prev : Fin k → Ω₁ × Ω₂, ∫ z : Ω₁ × Ω₂, Ψ (Fin.snoc ω_prev z)
        ∂(P₁.prod P₂) ∂(Measure.pi fun _ : Fin k ↦ P₁.prod P₂) := by
  let I : Finset ℕ := Finset.range (k + 1)
  have hmap : Measure.map I.restrict (Measure.infinitePi (fun _ : ℕ ↦ P₁.prod P₂)) =
      Measure.pi fun _ : I ↦ P₁.prod P₂ :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ P₁.prod P₂) (I := I)
  let idxEquiv : I ≃ Fin (k + 1) :=
    ⟨fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩,
     fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : (I → Ω₁ × Ω₂) ≃ (Fin (k + 1) → Ω₁ × Ω₂) :=
    Equiv.piCongrLeft' (fun _ ↦ Ω₁ × Ω₂) idxEquiv
  have h1 : ∫ ω, Ψ (fun t : Fin (k + 1) ↦ ω t.1) ∂(trajMeasure P₁ P₂) =
      ∫ y : Fin (k + 1) → Ω₁ × Ω₂, Ψ y ∂(Measure.pi fun _ : Fin (k + 1) ↦ P₁.prod P₂) := by
    have hmeas : AEMeasurable I.restrict (Measure.infinitePi (fun _ : ℕ ↦ P₁.prod P₂)) :=
      (Measurable.of_eval fun i : I ↦ measurable_pi_apply i.1).aemeasurable
    have hint : Integrable (fun y : I → Ω₁ × Ω₂ ↦ Ψ (e y))
        (Measure.map I.restrict (Measure.infinitePi (fun _ : ℕ ↦ P₁.prod P₂))) :=
      Integrable.of_finite
    have hcomp := integral_map hmeas hint.aestronglyMeasurable
    have hleft : (fun ω : ℕ → Ω₁ × Ω₂ ↦ Ψ (e (I.restrict ω))) =
        fun ω ↦ Ψ (fun t : Fin (k + 1) ↦ ω t.1) := by
      ext ω; congr 1
    rw [trajMeasure_def, ← hleft, ← hcomp, hmap]
    let mp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (k + 1) ↦ P₁.prod P₂) idxEquiv
    exact mp.integral_comp' Ψ
  rw [h1]
  let mpSnoc := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ P₁.prod P₂) (Fin.last k)
  symm
  rw [MeasureTheory.integral_integral_swap Integrable.of_finite,
    ← MeasureTheory.integral_prod
      (f := fun p : (Ω₁ × Ω₂) × (Fin k → Ω₁ × Ω₂) ↦ Ψ (Fin.snoc p.2 p.1)) Integrable.of_finite]
  have hcomp2 : (fun p : (Ω₁ × Ω₂) × (Fin k → Ω₁ × Ω₂) ↦ Ψ (Fin.snoc p.2 p.1)) =
      (fun p ↦ Ψ ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ Ω₁ × Ω₂) (Fin.last k)).symm p)) := by
    ext p
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [Fin.insertNthEquiv]
  rw [hcomp2]
  exact mpSnoc.symm.integral_comp' Ψ

/-! ### 5. Averaging Sequences and Rate Constants (`\eqref{C}`, `\eqref{eq:alk}`, Section 4.2) -/

/-- Feasibility contraction constant `C_{β, c, B_h} = β(2 - β) / (c B_h^2)`. -/
noncomputable def constrStepsizeConst (β c B_h : ℝ) : ℝ :=
  β * (2 - β) / (c * B_h ^ 2)

/-- Definitional unfolding of `constrStepsizeConst`. -/
theorem constrStepsizeConst_def (β c B_h : ℝ) :
    constrStepsizeConst β c B_h = β * (2 - β) / (c * B_h ^ 2) := rfl

/-- Positivity of `constrStepsizeConst` when `0 < β < 2`, `0 < c`, and `0 < B_h`. -/
theorem constrStepsizeConst_pos {β c B_h : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hc : 0 < c) (hBh : 0 < B_h) : 0 < constrStepsizeConst β c B_h := by
  rw [constrStepsizeConst_def]
  have h1 : 0 < 2 - β := sub_pos.mpr hβ₂
  positivity

/-- Convex-case averaging weight `w_j = α_j (2 - α_j L)`. -/
def convStepWeight (L : ℝ) (α : ℕ → ℝ) (j : ℕ) : ℝ :=
  α j * (2 - α j * L)

/-- Definitional unfolding of `convStepWeight`. -/
theorem convStepWeight_def (L : ℝ) (α : ℕ → ℝ) (j : ℕ) :
    convStepWeight L α j = α j * (2 - α j * L) := rfl

/-- Convex-case cumulative weight `S_k = ∑_{j=1}^k α_j (2 - α_j L)`. -/
def convStepWeightSum (L : ℝ) (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, convStepWeight L α j

/-- Definitional unfolding of `convStepWeightSum`. -/
theorem convStepWeightSum_def (L : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    convStepWeightSum L α k = ∑ j ∈ Finset.Icc 1 k, convStepWeight L α j := rfl

/-- Convex-case weighted ergodic average `x̂_k = S_k⁻¹ ∑_{j=1}^k α_j (2 - α_j L) x_j`. -/
noncomputable def convErgodicAvg {n : ℕ} (L : ℝ) (α : ℕ → ℝ) (x : ℕ → Vec n) (k : ℕ) : Vec n :=
  (convStepWeightSum L α k)⁻¹ • ∑ j ∈ Finset.Icc 1 k, convStepWeight L α j • x j

/-- Definitional unfolding of `convErgodicAvg`. -/
theorem convErgodicAvg_def {n : ℕ} (L : ℝ) (α : ℕ → ℝ) (x : ℕ → Vec n) (k : ℕ) :
    convErgodicAvg L α x k =
      (convStepWeightSum L α k)⁻¹ • ∑ j ∈ Finset.Icc 1 k, convStepWeight L α j • x j := rfl

/-- Strong-convexity switching iteration `k_0 = ⌊8 L / μ - 1⌋`. -/
noncomputable def strongSwitchIndex (L μ : ℝ) : ℤ :=
  ⌊8 * L / μ - 1⌋

/-- Definitional unfolding of `strongSwitchIndex`. -/
theorem strongSwitchIndex_def (L μ : ℝ) :
    strongSwitchIndex L μ = ⌊8 * L / μ - 1⌋ := rfl

/-- Contraction ratio `θ_{L, μ} = 1 - μ / (4 L)` during the initial strong-convexity phase. -/
noncomputable def strongTheta (L μ : ℝ) : ℝ :=
  1 - μ / (4 * L)

/-- Definitional unfolding of `strongTheta`. -/
theorem strongTheta_def (L μ : ℝ) :
    strongTheta L μ = 1 - μ / (4 * L) := rfl

/-- Strong-convexity cumulative weight `S_k = ∑_{t = k_0 + 1}^k (t + 1)^2`. -/
def strongErgodicWeightSum (k₀ k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2

/-- Definitional unfolding of `strongErgodicWeightSum`. -/
theorem strongErgodicWeightSum_def (k₀ k : ℕ) :
    strongErgodicWeightSum k₀ k = ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 := rfl

/-- Strong-convexity weighted ergodic average `x̂_k = S_k⁻¹ ∑_{t = k_0 + 1}^k (t + 1)^2 x_t`. -/
noncomputable def strongErgodicAvg {n : ℕ} (k₀ : ℕ) (x : ℕ → Vec n) (k : ℕ) : Vec n :=
  (strongErgodicWeightSum k₀ k)⁻¹ • ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 • x t

/-- Definitional unfolding of `strongErgodicAvg`. -/
theorem strongErgodicAvg_def {n : ℕ} (k₀ : ℕ) (x : ℕ → Vec n) (k : ℕ) :
    strongErgodicAvg k₀ x k =
      (strongErgodicWeightSum k₀ k)⁻¹ •
        ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 • x t := rfl

/-- Feasible projection average `ŵ_k = S_k⁻¹ ∑_{t = k_0 + 1}^k (t + 1)^2 Π_X(x_t)`. -/
noncomputable def strongFeasAvg {n : ℕ} (X : Set (Vec n)) (k₀ : ℕ) (x : ℕ → Vec n) (k : ℕ) :
    Vec n :=
  (strongErgodicWeightSum k₀ k)⁻¹ •
    ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 • Optimization.metricProj X (x t)

/-- Definitional unfolding of `strongFeasAvg`. -/
theorem strongFeasAvg_def {n : ℕ} (X : Set (Vec n)) (k₀ : ℕ) (x : ℕ → Vec n) (k : ℕ) :
    strongFeasAvg X k₀ x k =
      (strongErgodicWeightSum k₀ k)⁻¹ •
        ∑ t ∈ Finset.Icc (k₀ + 1) k, ((t : ℝ) + 1) ^ 2 • Optimization.metricProj X (x t) := rfl

end

end Papers.arxiv_2401_10616
