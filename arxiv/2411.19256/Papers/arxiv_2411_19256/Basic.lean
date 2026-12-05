module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Basic Variational Analysis and Convergence Definitions

This module formalizes the basic Euclidean-space notions from Sections 1–2 of
`NMG.tex`: extended point-to-set distances, Q-linear and R-linear
sequence convergence (including the exact Cauchy root-test equivalence), composite objectives,
effective domains, sublevel sets, primal Fréchet and limiting subdifferentials, Fermat's rule,
the smooth sum rule, and M-stationarity, proved under standard Lean axioms.

## Main declarations

- **Extended point-to-set distance**:
  - `Papers.«arxiv-2411.19256».extInfDist`, `extInfDist_empty`, `extInfDist_nonneg`,
    `extInfDist_eq_coe_infDist_of_nonempty`, `extInfDist_le_coe_norm_sub_of_mem`,
    `nonempty_and_infDist_le_of_extInfDist_le_coe`, `mem_closedBall_iff_norm_sub_le`.
- **Q-linear and R-linear sequence convergence**:
  - `Papers.«arxiv-2411.19256».ConvergesQLinearly`, `ConvergesQLinearly.tendsto`,
    `ConvergesQLinearly.convergesRLinearlyTo`,
  - `Papers.«arxiv-2411.19256».ConvergesRLinearlyRoot`,
    `convergesRLinearlyRoot_iff_convergesRLinearlyTo`.
- **Composite objective, subdifferentials, Fermat & smooth sum rules, and M-stationarity**:
  - `Papers.«arxiv-2411.19256».effDom`, `Papers.«arxiv-2411.19256».compositeObj`,
    `Papers.«arxiv-2411.19256».sublevelSet`, `isClosed_sublevelSet_of_lsc`,
    `lowerSemicontinuous_add_coe_left`,
  - `innerFrechetSubdiff_subset_innerLimitingSubdiff`,
    `ne_bot_of_mem_innerLimitingSubdiff`,
    `innerFrechetSubdiff_eq_innerLimitingSubdiff_of_convex`,
    `innerLimitingSubdiff_eq_convexSubdiff_of_convex`,
  - `zero_mem_innerFrechetSubdiff_of_isLocalMin`, `zero_mem_innerLimitingSubdiff_of_isLocalMin`,
  - `mem_innerFrechetSubdiff_compositeObj_iff`, `mem_innerLimitingSubdiff_compositeObj_iff`,
    `innerLimitingSubdiff_compositeObj_eq_image`,
  - `Papers.«arxiv-2411.19256».IsMStationaryPoint`,
    `isMStationaryPoint_iff_zero_mem_innerLimitingSubdiff`, `isMStationaryPoint_of_isLocalMin`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Section 1 (`\label{Eq:P}`, lines 224–234): `compositeObj`, `effDom`, `sublevelSet`.
- Section 2 (`\label{Sec: Pre}`, lines 252–354):
  - Point-to-set distance and closed balls (lines 260–266): `extInfDist`,
    `mem_closedBall_iff_norm_sub_le`.
  - Q-linear and R-linear convergence (lines 274–290): `ConvergesQLinearly`,
    `ConvergesRLinearlyRoot`, `convergesRLinearlyRoot_iff_convergesRLinearlyTo`.
  - Regular and limiting subdifferentials, convex coincidence, Fermat's rule, smooth sum rule
    (`\label{eq:sum_rule}`), and M-stationarity (lines 292–353):
    `innerFrechetSubdiff_eq_innerLimitingSubdiff_of_convex`,
    `innerLimitingSubdiff_eq_convexSubdiff_of_convex`,
    `zero_mem_innerFrechetSubdiff_of_isLocalMin`, `mem_innerLimitingSubdiff_compositeObj_iff`,
    `IsMStationaryPoint`, `isMStationaryPoint_of_isLocalMin`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Extended Point-to-Set Distance and Closed Balls -/

section ExtendedDistance

variable {X : Type*} [NormedAddCommGroup X]

/-- Extended-real distance from a point `x : X` to a subset `A : Set X`, defined as the infimum of
`‖y - x‖` in `EReal` over `y ∈ A`, taking the value `⊤` when `A = ∅`. -/
noncomputable def extInfDist (x : X) (A : Set X) : EReal :=
  sInf ((fun y ↦ ((‖y - x‖ : ℝ) : EReal)) '' A)

/-- Definitional unfolding of `extInfDist`. -/
theorem extInfDist_def (x : X) (A : Set X) :
    extInfDist x A = sInf ((fun y ↦ ((‖y - x‖ : ℝ) : EReal)) '' A) := by rfl

/-- The extended distance from `x` to the empty set is `⊤`. -/
@[simp, grind =]
theorem extInfDist_empty (x : X) : extInfDist x (∅ : Set X) = ⊤ := by
  simp [extInfDist]

/-- The extended distance `extInfDist x A` is nonnegative for every `x` and `A`. -/
theorem extInfDist_nonneg (x : X) (A : Set X) : (0 : EReal) ≤ extInfDist x A := by
  refine le_sInf ?_
  rintro _ ⟨y, _, rfl⟩
  exact EReal.coe_nonneg.2 (norm_nonneg _)

/-- The extended distance `extInfDist x A` is never `⊥`. -/
theorem extInfDist_ne_bot (x : X) (A : Set X) : extInfDist x A ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (extInfDist_nonneg x A))

/-- For any member `y ∈ A`, `extInfDist x A` is bounded above by `‖y - x‖`. -/
theorem extInfDist_le_coe_norm_sub_of_mem {x y : X} {A : Set X} (hy : y ∈ A) :
    extInfDist x A ≤ ((‖y - x‖ : ℝ) : EReal) := by
  exact sInf_le ⟨y, hy, rfl⟩

/-- On any nonempty set `A`, `extInfDist x A` agrees with the coerced metric infimal distance
`Metric.infDist x A`. -/
theorem extInfDist_eq_coe_infDist_of_nonempty {x : X} {A : Set X} (hA : A.Nonempty) :
    extInfDist x A = ((Metric.infDist x A : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have htop : extInfDist x A ≠ ⊤ := by
      rcases hA with ⟨y₀, hy₀⟩
      exact ne_of_lt ((extInfDist_le_coe_norm_sub_of_mem hy₀).trans_lt (EReal.coe_lt_top _))
    have hbot : extInfDist x A ≠ ⊥ := extInfDist_ne_bot x A
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine (Metric.le_infDist hA).2 fun y hy ↦ ?_
    rw [dist_comm, dist_eq_norm]
    have hle := extInfDist_le_coe_norm_sub_of_mem (x := x) hy
    rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
  · refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [EReal.coe_le_coe_iff, ← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem hy

/-- `extInfDist x A` is strictly less than `⊤` if and only if `A` is nonempty. -/
theorem extInfDist_lt_top_iff_nonempty {x : X} {A : Set X} :
    extInfDist x A < ⊤ ↔ A.Nonempty := by
  constructor
  · intro hlt
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.1 hne, extInfDist_empty] at hlt
    exact lt_irrefl _ hlt
  · intro hA
    rw [extInfDist_eq_coe_infDist_of_nonempty hA]
    exact EReal.coe_lt_top _

/-- Any finite upper bound `extInfDist x A ≤ (r : EReal)` implies that `A` is nonempty and
`Metric.infDist x A ≤ r`. -/
theorem nonempty_and_infDist_le_of_extInfDist_le_coe {x : X} {A : Set X} {r : ℝ}
    (h : extInfDist x A ≤ (r : EReal)) :
    A.Nonempty ∧ Metric.infDist x A ≤ r := by
  have hA : A.Nonempty :=
    extInfDist_lt_top_iff_nonempty.1 (h.trans_lt (EReal.coe_lt_top r))
  rw [extInfDist_eq_coe_infDist_of_nonempty hA, EReal.coe_le_coe_iff] at h
  exact ⟨hA, h⟩

/-- Norm characterization of membership in the closed ball `Metric.closedBall x ε`. -/
theorem mem_closedBall_iff_norm_sub_le {x y : X} {ε : ℝ} :
    y ∈ Metric.closedBall x ε ↔ ‖y - x‖ ≤ ε := by
  rw [Metric.mem_closedBall, dist_eq_norm]

end ExtendedDistance

/-! ### 2. Q-Linear and R-Linear Sequence Convergence -/

section LinearConvergence

variable {X : Type*} [NormedAddCommGroup X]

/-- Existential Q-linear convergence of `x : ℕ → X` to `xStar : X`: there exists `c ∈ (0, 1)` such
that `‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖` eventually. -/
def ConvergesQLinearly (x : ℕ → X) (xStar : X) : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, Optimization.ConvergesQLinearlyTo x xStar c

/-- Definitional unfolding of `ConvergesQLinearly`. -/
theorem convergesQLinearly_def (x : ℕ → X) (xStar : X) :
    ConvergesQLinearly x xStar =
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, Optimization.ConvergesQLinearlyTo x xStar c) := by rfl

/-- Simplification characterization of `ConvergesQLinearly`. -/
@[simp, grind =]
theorem convergesQLinearly_iff {x : ℕ → X} {xStar : X} :
    ConvergesQLinearly x xStar ↔
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, Optimization.ConvergesQLinearlyTo x xStar c := by rfl

/-- Norm characterization of `ConvergesQLinearly`. -/
theorem convergesQLinearly_iff_exists_norm_le {x : ℕ → X} {xStar : X} :
    ConvergesQLinearly x xStar ↔
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖ := by
  simp only [convergesQLinearly_iff, Optimization.convergesQLinearlyTo_iff, Set.mem_Ioo,
    dist_eq_norm]
  exact exists_congr fun c ↦
    ⟨fun ⟨hc, _, _, h⟩ ↦ ⟨hc, h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, hc.1, hc.2, h⟩⟩

/-- Every Q-linearly convergent sequence converges to `xStar`. -/
theorem ConvergesQLinearly.tendsto {x : ℕ → X} {xStar : X} (h : ConvergesQLinearly x xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  rcases h with ⟨_, _, hc⟩
  exact hc.tendsto

/-- Every Q-linearly convergent sequence converges R-linearly to `xStar`. -/
theorem ConvergesQLinearly.convergesRLinearlyTo {x : ℕ → X} {xStar : X}
    (h : ConvergesQLinearly x xStar) :
    Optimization.ConvergesRLinearlyTo x xStar := by
  rcases h with ⟨_, _, hc⟩
  exact hc.convergesRLinearlyTo

/-- Root-test definition of R-linear convergence of `x : ℕ → X` to `xStar : X`: the root sequence
`k ↦ ‖x (k + 1) - xStar‖ ^ (1 / (k + 1))` is bounded above and has `limsup < 1`. Indexing at
`k + 1 ≥ 1` avoids totalized division `1 / 0`, and `BddAbove` guards `Filter.limsup` on `ℝ`. -/
def ConvergesRLinearlyRoot (x : ℕ → X) (xStar : X) : Prop :=
  BddAbove (Set.range fun k : ℕ ↦ ‖x (k + 1) - xStar‖ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ∧
    Filter.limsup (fun k : ℕ ↦ ‖x (k + 1) - xStar‖ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
      Filter.atTop < 1

/-- Definitional unfolding of `ConvergesRLinearlyRoot`. -/
theorem convergesRLinearlyRoot_def (x : ℕ → X) (xStar : X) :
    ConvergesRLinearlyRoot x xStar =
      (BddAbove (Set.range fun k : ℕ ↦ ‖x (k + 1) - xStar‖ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x (k + 1) - xStar‖ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
          Filter.atTop < 1) := by rfl

/-- Simplification characterization of `ConvergesRLinearlyRoot`. -/
@[simp, grind =]
theorem convergesRLinearlyRoot_iff {x : ℕ → X} {xStar : X} :
    ConvergesRLinearlyRoot x xStar ↔
      BddAbove (Set.range fun k : ℕ ↦ ‖x (k + 1) - xStar‖ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x (k + 1) - xStar‖ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
          Filter.atTop < 1 := by rfl

private lemma bddAbove_range_of_forall_ge_le {u : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (h : ∀ k ≥ N, u k ≤ B) : BddAbove (Set.range u) := by
  obtain ⟨M, hM⟩ := ((Set.finite_lt_nat N).image u).bddAbove
  refine ⟨max M B, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < N
  · exact (hM ⟨k, hk, rfl⟩).trans (le_max_left M B)
  · exact (h k (not_lt.1 hk)).trans (le_max_right M B)

/-- Exact Cauchy root-test equivalence: `ConvergesRLinearlyRoot x xStar` holds if and only if
`Optimization.ConvergesRLinearlyTo x xStar` holds (eventual domination by `C * μ ^ k` with
`C > 0` and `μ ∈ (0, 1)`). -/
theorem convergesRLinearlyRoot_iff_convergesRLinearlyTo {x : ℕ → X} {xStar : X} :
    ConvergesRLinearlyRoot x xStar ↔ Optimization.ConvergesRLinearlyTo x xStar := by
  let u : ℕ → ℝ := fun k ↦ ‖x (k + 1) - xStar‖ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ Real.rpow_nonneg (norm_nonneg _) _
  constructor
  · rintro ⟨⟨B, hB⟩, hlim⟩
    let L : ℝ := Filter.limsup u atTop
    let μ : ℝ := (max L 0 + 1) / 2
    have hmax_lt : max L 0 < 1 := max_lt hlim zero_lt_one
    have hμ_pos : 0 < μ := by dsimp [μ]; linarith [le_max_right L 0]
    have hμ_lt : μ < 1 := by dsimp [μ]; linarith
    have hL_lt : L < μ := by dsimp [μ]; linarith [le_max_left L 0]
    have hbu : IsBoundedUnder (· ≤ ·) atTop u :=
      Filter.isBoundedUnder_of ⟨B, fun k ↦ hB ⟨k, rfl⟩⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hL_lt hbu)
    refine Optimization.convergesRLinearlyTo_iff_exists_norm_le.2
      ⟨μ, ⟨hμ_pos, hμ_lt⟩, 1, zero_lt_one, N + 1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_add_of_le (Nat.succ_le_iff.1 (lt_of_lt_of_le (Nat.zero_lt_succ N) hm))
    rw [Nat.add_comm 1 k] at hm ⊢
    have hkN : N ≤ k := Nat.le_of_succ_le_succ hm
    have huk : u k ≤ μ := (hN k hkN).le
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrpow := Real.rpow_le_rpow (hu_nn k) huk hpos.le
    have hlhs : u k ^ ((k + 1 : ℕ) : ℝ) = ‖x (k + 1) - xStar‖ := by
      dsimp [u]
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hpos.ne', Real.rpow_one]
    rw [hlhs, Real.rpow_natCast, ← one_mul (μ ^ (k + 1))] at hrpow
    exact hrpow
  · rw [Optimization.convergesRLinearlyTo_iff_exists_norm_le]
    rintro ⟨μ, ⟨hμ0, hμ1⟩, C, hC, k₀, hk₀⟩
    have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hClim : Tendsto (fun k : ℕ ↦ C ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * μ) atTop (𝓝 μ) := by
      have h1 := ((Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv_lim).mul_const μ
      simpa [Real.rpow_zero] using h1
    let q : ℝ := (μ + 1) / 2
    have hμq : μ < q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hClim (Iio_mem_nhds hμq))
    let N : ℕ := max k₀ N₁
    have htail : ∀ k ≥ N, u k ≤ q := by
      intro k hk
      have hk_k₀ : k₀ ≤ k + 1 := ((le_max_left k₀ N₁).trans hk).trans (Nat.le_succ k)
      have hk_N₁ : N₁ ≤ k := (le_max_right k₀ N₁).trans hk
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hstep := hk₀ (k + 1) hk_k₀
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hstep hpos.le
      have hrhs : (C * μ ^ (k + 1)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          C ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * μ := by
        rw [Real.mul_rpow hC.le (pow_nonneg hμ0.le _), ← Real.rpow_natCast μ (k + 1),
          ← Real.rpow_mul hμ0.le, mul_one_div_cancel hkp1, Real.rpow_one]
      rw [hrhs] at hrpow
      exact hrpow.trans (hN₁ k hk_N₁).le
    have hbdd : BddAbove (Set.range u) := bddAbove_range_of_forall_ge_le htail
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
      ⟨0, fun b hb ↦ by
        obtain ⟨k, hk⟩ := (eventually_map.1 hb).exists
        exact (hu_nn k).trans hk⟩
    have hls_le : Filter.limsup u atTop ≤ q :=
      Filter.limsup_le_of_le hcobdd (eventually_atTop.2 ⟨N, htail⟩)
    exact ⟨hbdd, hls_le.trans_lt hq1⟩

end LinearConvergence

/-! ### 3. Composite Objective, Effective Domain, Subdifferentials, and M-Stationarity -/

section CompositeBasic

/-- The effective domain `{x | q x < ⊤}` of an extended-real functional `q : X → EReal`. -/
def effDom {X : Type*} (q : X → EReal) : Set X := {x | q x < ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def {X : Type*} (q : X → EReal) : effDom q = {x | q x < ⊤} := by rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {X : Type*} {q : X → EReal} {x : X} :
    x ∈ effDom q ↔ q x < ⊤ := by rfl

/-- Equivalent `≠ ⊤` characterization of membership in `effDom`. -/
theorem mem_effDom_iff_ne_top {X : Type*} {q : X → EReal} {x : X} :
    x ∈ effDom q ↔ q x ≠ ⊤ := by
  rw [mem_effDom_iff, lt_top_iff_ne_top]

/-- Composite objective functional `q(x) = f(x) + g(x)` combining a real-valued part `f : X → ℝ`
and an extended-real part `g : X → EReal`. -/
noncomputable def compositeObj {X : Type*} (f : X → ℝ) (g : X → EReal) (x : X) : EReal :=
  (f x : EReal) + g x

/-- Definitional unfolding of `compositeObj`. -/
theorem compositeObj_def {X : Type*} (f : X → ℝ) (g : X → EReal) :
    compositeObj f g = fun x ↦ (f x : EReal) + g x := by rfl

/-- Pointwise evaluation of `compositeObj`. -/
@[simp, grind =]
theorem compositeObj_apply {X : Type*} (f : X → ℝ) (g : X → EReal) (x : X) :
    compositeObj f g x = (f x : EReal) + g x := by rfl

/-- Adding a finite real function `f` preserves the effective domain: `x ∈ effDom (f + g)` iff
`x ∈ effDom g`. -/
@[grind =]
theorem mem_effDom_compositeObj_iff {X : Type*} {f : X → ℝ} {g : X → EReal} {x : X} :
    x ∈ effDom (compositeObj f g) ↔ x ∈ effDom g := by
  simp only [mem_effDom_iff, compositeObj_apply]
  generalize g x = z
  induction z with
  | bot => simp
  | top => simp
  | coe s =>
    rw [← EReal.coe_add]
    exact ⟨fun _ ↦ EReal.coe_lt_top s, fun _ ↦ EReal.coe_lt_top (f x + s)⟩

/-- Set equality `effDom (compositeObj f g) = effDom g`. -/
theorem effDom_compositeObj {X : Type*} (f : X → ℝ) (g : X → EReal) :
    effDom (compositeObj f g) = effDom g :=
  Set.ext fun _ ↦ mem_effDom_compositeObj_iff

/-- Whenever `g x ≠ ⊥`, `compositeObj f g x ≠ ⊥`. -/
theorem compositeObj_ne_bot_of_ne_bot {X : Type*} {f : X → ℝ} {g : X → EReal} {x : X}
    (hg : g x ≠ ⊥) : compositeObj f g x ≠ ⊥ := by
  rw [compositeObj_apply]
  generalize g x = z at hg ⊢
  induction z with
  | bot => exact absurd rfl hg
  | top => simp
  | coe s => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

/-- Where `g x` is finite (`g x ≠ ⊥` and `g x ≠ ⊤`), `(compositeObj f g x).toReal` splits as
`f x + (g x).toReal`. -/
theorem toReal_compositeObj {X : Type*} {f : X → ℝ} {g : X → EReal} {x : X}
    (hbot : g x ≠ ⊥) (htop : g x ≠ ⊤) :
    (compositeObj f g x).toReal = f x + (g x).toReal := by
  conv_lhs => rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
    EReal.toReal_coe]

/-- Where `g x` is finite, `compositeObj f g x` equals `((f x + (g x).toReal : ℝ) : EReal)`. -/
theorem compositeObj_eq_coe_toReal {X : Type*} {f : X → ℝ} {g : X → EReal} {x : X}
    (hbot : g x ≠ ⊥) (htop : g x ≠ ⊤) :
    compositeObj f g x = ((f x + (g x).toReal : ℝ) : EReal) := by
  conv_lhs => rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add]

/-- Sublevel set `L_q(x₀) = {x ∈ effDom q | q x ≤ q x₀}` of an extended-real functional `q`. -/
def sublevelSet {X : Type*} (q : X → EReal) (x₀ : X) : Set X :=
  {x ∈ effDom q | q x ≤ q x₀}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {X : Type*} (q : X → EReal) (x₀ : X) :
    sublevelSet q x₀ = {x ∈ effDom q | q x ≤ q x₀} := by rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {X : Type*} {q : X → EReal} {x₀ x : X} :
    x ∈ sublevelSet q x₀ ↔ x ∈ effDom q ∧ q x ≤ q x₀ := by rfl

/-- Every sublevel set of `q` is contained in `effDom q`. -/
theorem sublevelSet_subset_effDom {X : Type*} (q : X → EReal) (x₀ : X) :
    sublevelSet q x₀ ⊆ effDom q := by
  intro _ hx; exact hx.1

/-- Any point `x₀ ∈ effDom q` belongs to its own sublevel set `sublevelSet q x₀`. -/
theorem self_mem_sublevelSet {X : Type*} {q : X → EReal} {x₀ : X} (hx₀ : x₀ ∈ effDom q) :
    x₀ ∈ sublevelSet q x₀ := by
  exact ⟨hx₀, le_rfl⟩

/-- Every sublevel set of `compositeObj f g` is contained in `effDom g`. -/
theorem sublevelSet_compositeObj_subset_effDom {X : Type*} (f : X → ℝ) (g : X → EReal) (x₀ : X) :
    sublevelSet (compositeObj f g) x₀ ⊆ effDom g := by
  intro _ hx
  exact mem_effDom_compositeObj_iff.1 hx.1

/-- When `x₀ ∈ effDom q` and `q` is lower semicontinuous, `sublevelSet q x₀` is closed. -/
theorem isClosed_sublevelSet_of_lsc {X : Type*} [TopologicalSpace X] {q : X → EReal} {x₀ : X}
    (hx₀ : x₀ ∈ effDom q) (hq : LowerSemicontinuous q) :
    IsClosed (sublevelSet q x₀) := by
  have heq : sublevelSet q x₀ = q ⁻¹' Set.Iic (q x₀) := by
    ext x
    simp only [mem_sublevelSet_iff, mem_effDom_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h hx₀, h⟩⟩
  rw [heq]
  exact hq.isClosed_preimage (q x₀)

/-- Adding a continuous real-valued function to a lower semicontinuous extended-real function
preserves lower semicontinuity. -/
theorem lowerSemicontinuous_add_coe_left {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → EReal} (hf : Continuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ (f x : EReal) + g x) := by
  intro x y hy
  obtain ⟨r, hyr, hrlt⟩ := EReal.exists_between_coe_real hy
  dsimp only at hrlt
  have hsub_lt : ((r - f x : ℝ) : EReal) < g x := by
    generalize g x = z at hrlt ⊢
    induction z with
    | bot => simp at hrlt
    | top => exact EReal.coe_lt_top _
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hrlt
      rw [EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨s, hrs, hslt⟩ := EReal.exists_between_coe_real hsub_lt
  rw [EReal.coe_lt_coe_iff] at hrs
  let δ : ℝ := (f x + s - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hf_ev : ∀ᶠ z in 𝓝 x, f x - δ < f z :=
    hf.continuousAt (Ioi_mem_nhds (by linarith))
  have hg_ev : ∀ᶠ z in 𝓝 x, ((s - δ : ℝ) : EReal) < g z :=
    hg x _ ((EReal.coe_lt_coe_iff.2 (by linarith)).trans hslt)
  filter_upwards [hf_ev, hg_ev] with z hfz hgz
  have hlt_r : r < f z + (s - δ) := by dsimp [δ] at hfz ⊢; linarith
  refine hyr.trans ((EReal.coe_lt_coe_iff.2 hlt_r).trans_le ?_)
  rw [EReal.coe_add]
  exact add_le_add le_rfl hgz.le

end CompositeBasic

section PrimalSubdifferentials

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Every primal Fréchet subgradient of `q` at `x` belongs to the primal limiting subdifferential
`VariationalAnalysis.innerLimitingSubdiff q x`. -/
theorem innerFrechetSubdiff_subset_innerLimitingSubdiff (q : X → EReal) (x : X) :
    VariationalAnalysis.innerFrechetSubdiff q x ⊆
      VariationalAnalysis.innerLimitingSubdiff q x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff q x

/-- Any point admitting a primal limiting subgradient lies in `effDom q`. -/
theorem mem_effDom_of_mem_innerLimitingSubdiff {q : X → EReal} {x η : X}
    (hη : η ∈ VariationalAnalysis.innerLimitingSubdiff q x) :
    x ∈ effDom q :=
  mem_effDom_iff_ne_top.2 (VariationalAnalysis.ne_top_of_mem_limitingSubdiff hη)

/-- Any point admitting a primal limiting subgradient satisfies `q x ≠ ⊥`. -/
theorem ne_bot_of_mem_innerLimitingSubdiff {q : X → EReal} {x η : X}
    (hη : η ∈ VariationalAnalysis.innerLimitingSubdiff q x) :
    q x ≠ ⊥ :=
  VariationalAnalysis.ne_bot_of_mem_limitingSubdiff hη

/-- For an extended-real functional `q` with convex epigraph, the primal Fréchet and limiting
subdifferentials coincide everywhere. -/
theorem innerFrechetSubdiff_eq_innerLimitingSubdiff_of_convex {q : X → EReal}
    (hconv : Convex ℝ (VariationalAnalysis.epigraph q)) (x : X) :
    VariationalAnalysis.innerFrechetSubdiff q x =
      VariationalAnalysis.innerLimitingSubdiff q x := by
  ext η
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv]

/-- For an extended-real functional `q` with convex epigraph satisfying `∀ y, q y ≠ ⊥`, at any
`x ∈ effDom q` the primal limiting subdifferential equals the global convex subgradient set
`{η : X | ∀ y ∈ effDom q, (q x).toReal + ⟪η, y - x⟫ ≤ (q y).toReal}`. -/
theorem innerLimitingSubdiff_eq_convexSubdiff_of_convex {q : X → EReal} {x : X}
    (hconv : Convex ℝ (VariationalAnalysis.epigraph q))
    (hbot : ∀ y, q y ≠ ⊥) (hx : x ∈ effDom q) :
    VariationalAnalysis.innerLimitingSubdiff q x =
      {η : X | ∀ y ∈ effDom q, (q x).toReal + ⟪η, y - x⟫ ≤ (q y).toReal} := by
  have hxtop : q x ≠ ⊤ := mem_effDom_iff_ne_top.1 hx
  ext η
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    TauCeti.mem_subdifferential_iff]
  simp only [Set.mem_ofPred_eq, VariationalAnalysis.evalPairing_apply, innerSL_apply_apply]
  refine ⟨fun ⟨_, _, h⟩ y hy ↦ ?_, fun h ↦ ⟨hbot x, hxtop, fun y ↦ ?_⟩⟩
  · have hytop : q y ≠ ⊤ := mem_effDom_iff_ne_top.1 hy
    have hineq := h y
    rw [← EReal.coe_toReal hxtop (hbot x), ← EReal.coe_toReal hytop (hbot y),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    exact hineq
  · by_cases hy : y ∈ effDom q
    · have hytop : q y ≠ ⊤ := mem_effDom_iff_ne_top.1 hy
      rw [← EReal.coe_toReal hxtop (hbot x), ← EReal.coe_toReal hytop (hbot y),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact h y hy
    · have hytop : q y = ⊤ := not_lt_top_iff.1 hy
      rw [hytop]
      exact le_top

/-- Fermat's rule for the primal Fréchet subdifferential: if `x ∈ effDom q` with `q x ≠ ⊥` is a
local minimizer of `q`, then `0 ∈ innerFrechetSubdiff q x`. -/
theorem zero_mem_innerFrechetSubdiff_of_isLocalMin {q : X → EReal} {x : X}
    (hbot : q x ≠ ⊥) (hx : x ∈ effDom q) (hmin : IsLocalMin q x) :
    (0 : X) ∈ VariationalAnalysis.innerFrechetSubdiff q x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hbot (mem_effDom_iff_ne_top.1 hx)
    hmin

/-- Fermat's rule for the primal limiting subdifferential: if `x ∈ effDom q` with `q x ≠ ⊥` is a
local minimizer of `q`, then `0 ∈ innerLimitingSubdiff q x`. -/
theorem zero_mem_innerLimitingSubdiff_of_isLocalMin {q : X → EReal} {x : X}
    (hbot : q x ≠ ⊥) (hx : x ∈ effDom q) (hmin : IsLocalMin q x) :
    (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff q x :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff q x
    (zero_mem_innerFrechetSubdiff_of_isLocalMin hbot hx hmin)

section HilbertCalculus

variable [CompleteSpace X]

private lemma innerSL_eq_toDual (v : X) : innerSL ℝ v = InnerProductSpace.toDual ℝ X v := by
  ext w; rfl

private lemma innerSL_gradient (f : X → ℝ) (x : X) :
    innerSL ℝ (gradient f x) = fderiv ℝ f x := by
  rw [innerSL_eq_toDual, toDual_gradient]

/-- Primal Fréchet smooth perturbation rule for `compositeObj f g` when `f` is differentiable at
`x`. -/
theorem mem_innerFrechetSubdiff_compositeObj_iff {f : X → ℝ} {g : X → EReal} {x η : X}
    (hf : DifferentiableAt ℝ f x) :
    η ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f g) x ↔
      η - gradient f x ∈ VariationalAnalysis.innerFrechetSubdiff g x := by
  have hcomm : compositeObj f g = fun y ↦ g y + (f y : EReal) := by
    ext y; rw [compositeObj_apply]; exact add_comm _ _
  have hdf : HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
    rw [innerSL_gradient]; exact hf.hasFDerivAt
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff, hcomm, map_sub,
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hdf]

/-- Primal limiting smooth sum rule for `compositeObj f g` at `x` under local `C¹` regularity
`ContDiffAt ℝ 1 f x`. -/
theorem mem_innerLimitingSubdiff_compositeObj_iff_of_contDiffAt {f : X → ℝ} {g : X → EReal}
    {x η : X} (hf : ContDiffAt ℝ 1 f x) :
    η ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) x ↔
      η - gradient f x ∈ VariationalAnalysis.innerLimitingSubdiff g x := by
  have hcomm : compositeObj f g = fun y ↦ g y + (f y : EReal) := by
    ext y; rw [compositeObj_apply]; exact add_comm _ _
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff, hcomm, map_sub, innerSL_gradient,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf]

/-- Primal limiting smooth sum rule for `compositeObj f g` under `ContDiff ℝ 1 f`:
`η ∈ ∂(f + g)(x) ↔ η - ∇f(x) ∈ ∂g(x)`. -/
theorem mem_innerLimitingSubdiff_compositeObj_iff {f : X → ℝ} {g : X → EReal} {x η : X}
    (hf : ContDiff ℝ 1 f) :
    η ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) x ↔
      η - gradient f x ∈ VariationalAnalysis.innerLimitingSubdiff g x :=
  mem_innerLimitingSubdiff_compositeObj_iff_of_contDiffAt hf.contDiffAt

/-- Set-level smooth sum rule `∂(f + g)(x) = ∇f(x) + ∂g(x)` under `ContDiff ℝ 1 f`. -/
theorem innerLimitingSubdiff_compositeObj_eq_image {f : X → ℝ} {g : X → EReal}
    (hf : ContDiff ℝ 1 f) (x : X) :
    VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) x =
      (fun ξ ↦ gradient f x + ξ) '' VariationalAnalysis.innerLimitingSubdiff g x := by
  ext η
  rw [mem_innerLimitingSubdiff_compositeObj_iff hf, Set.mem_image]
  exact ⟨fun h ↦ ⟨η - gradient f x, h, by abel⟩,
    by rintro ⟨ξ, hξ, rfl⟩; rwa [add_sub_cancel_left]⟩

/-- A point `xStar : X` is an *M-stationary point* of the composite problem `min_x f(x) + g(x)` if
`xStar ∈ effDom g`, `g xStar ≠ ⊥`, and `-gradient f xStar ∈ innerLimitingSubdiff g xStar`
(i.e. `0 ∈ ∇f(xStar) + ∂g(xStar)`). -/
def IsMStationaryPoint (f : X → ℝ) (g : X → EReal) (xStar : X) : Prop :=
  xStar ∈ effDom g ∧ g xStar ≠ ⊥ ∧
    -gradient f xStar ∈ VariationalAnalysis.innerLimitingSubdiff g xStar

/-- Definitional unfolding of `IsMStationaryPoint`. -/
theorem isMStationaryPoint_def (f : X → ℝ) (g : X → EReal) (xStar : X) :
    IsMStationaryPoint f g xStar =
      (xStar ∈ effDom g ∧ g xStar ≠ ⊥ ∧
        -gradient f xStar ∈ VariationalAnalysis.innerLimitingSubdiff g xStar) := by rfl

/-- Simplification characterization of `IsMStationaryPoint`. -/
@[simp, grind =]
theorem isMStationaryPoint_iff {f : X → ℝ} {g : X → EReal} {xStar : X} :
    IsMStationaryPoint f g xStar ↔
      xStar ∈ effDom g ∧ g xStar ≠ ⊥ ∧
        -gradient f xStar ∈ VariationalAnalysis.innerLimitingSubdiff g xStar := by rfl

/-- Constructor for `IsMStationaryPoint` from `-gradient f xStar ∈ innerLimitingSubdiff g xStar`
(automatically extracting finiteness of `g xStar`). -/
theorem isMStationaryPoint_of_neg_gradient_mem {f : X → ℝ} {g : X → EReal} {xStar : X}
    (h : -gradient f xStar ∈ VariationalAnalysis.innerLimitingSubdiff g xStar) :
    IsMStationaryPoint f g xStar := by
  exact ⟨mem_effDom_of_mem_innerLimitingSubdiff h, ne_bot_of_mem_innerLimitingSubdiff h, h⟩

/-- Under `ContDiff ℝ 1 f`, `IsMStationaryPoint f g xStar` is equivalent to
`0 ∈ innerLimitingSubdiff (compositeObj f g) xStar`. -/
theorem isMStationaryPoint_iff_zero_mem_innerLimitingSubdiff {f : X → ℝ} {g : X → EReal}
    {xStar : X} (hf : ContDiff ℝ 1 f) :
    IsMStationaryPoint f g xStar ↔
      (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) xStar := by
  rw [isMStationaryPoint_iff, mem_innerLimitingSubdiff_compositeObj_iff hf, zero_sub]
  exact ⟨fun h ↦ h.2.2, fun h ↦
    ⟨mem_effDom_of_mem_innerLimitingSubdiff h, ne_bot_of_mem_innerLimitingSubdiff h, h⟩⟩

/-- First-order necessary optimality condition: under `ContDiff ℝ 1 f`, every local minimizer
`xStar ∈ effDom g` with `g xStar ≠ ⊥` of `compositeObj f g` is an M-stationary point. -/
theorem isMStationaryPoint_of_isLocalMin {f : X → ℝ} {g : X → EReal} {xStar : X}
    (hf : ContDiff ℝ 1 f) (hx : xStar ∈ effDom g) (hbot : g xStar ≠ ⊥)
    (hmin : IsLocalMin (compositeObj f g) xStar) :
    IsMStationaryPoint f g xStar := by
  rw [isMStationaryPoint_iff_zero_mem_innerLimitingSubdiff hf]
  exact zero_mem_innerLimitingSubdiff_of_isLocalMin
    (compositeObj_ne_bot_of_ne_bot hbot) (mem_effDom_compositeObj_iff.2 hx) hmin

end HilbertCalculus

end PrimalSubdifferentials

end Papers.arxiv_2411_19256
