/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Leo Lehmann, "Convergence
   of Nonmonotone Proximal Gradient Methods under the Kurdyka-Lojasiewicz Property without a
   Global Lipschitz Assumption", arXiv:2411.12376, https://arxiv.org/abs/2411.12376. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Background Definitions, Standing Assumptions, and Algorithm Specification

Formalizes the background material, composite optimization assumptions, and mean-type nonmonotone
proximal gradient algorithm from Sections 1–3 of Kanzow and Lehmann (`arXiv:2411.12376`):

1. **Q-linear and R-linear convergence**: norm-form Q-linear convergence, equivalence of
   `Optimization.ConvergesRLinearlyTo` with the guarded root-test criterion
   `limsup_{k → ∞} ‖x k - x^*‖ ^ (1 / k) < 1`, and geometric domination criterion.
2. **Variational analysis & composite sum rule**: `IsMStationary`, local-minimum Fermat rule,
   sequential robustness of `VariationalAnalysis.innerLimitingSubdiff`, and the
   smooth-plus-nonsmooth sum rule `∂(f + φ)(x) = ∇f(x) + ∂φ(x)`.
3. **Kurdyka–Łojasiewicz (KL) property**: `IsKLDesingularizer`, `HasKLDesingularizerAt`,
   `HasKLPropertyAt` on `[0, η]`, equivalence with `Metric.infDist` and with
   `VariationalAnalysis.HasLocalSubdiffKLAt`, and power-law desingularizers `t ↦ c * t ^ κ`.
4. **Aragón Artacho et al. (2018) recursion lemma**: counterexample when `β ≤ 1` in part (a),
   sharp repaired part (a) splitting `1 < β` (linear rate `1 - 1 / β`) and `0 < β ≤ 1`
   (finite termination), and part (b) polynomial rate for `α > 1`.
5. **Composite problem, standing assumptions, and nonmonotone proximal gradient method**:
   `compositeObj`, `IsCompositeProblem`, `IsStandingAssumption`, `ProxGradParams`,
   `ProxGradTrace`, `IsNonmonotoneProxGradParams`, and `IsNonmonotoneProxGradSeq`.

## Main declarations

- `Papers.arxiv_2411_12376.IsRootTestRLin`,
  `Papers.arxiv_2411_12376.convergesRLinearlyTo_iff_isRootTestRLin`,
  `Papers.arxiv_2411_12376.IsMStationary`,
  `Papers.arxiv_2411_12376.mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt`.
- `Papers.arxiv_2411_12376.IsKLDesingularizer`,
  `Papers.arxiv_2411_12376.HasKLDesingularizerAt`,
  `Papers.arxiv_2411_12376.HasKLPropertyAt`,
  `Papers.arxiv_2411_12376.hasKLPropertyAt_iff_hasLocalSubdiffKLAt`,
  `Papers.arxiv_2411_12376.isKLDesingularizer_mul_rpow`.
- `Papers.arxiv_2411_12376.not_lemma_aragon_part_a_unrestricted`,
  `Papers.arxiv_2411_12376.lemma_aragon_part_a_of_one_lt`,
  `Papers.arxiv_2411_12376.lemma_aragon_part_a_of_le_one`,
  `Papers.arxiv_2411_12376.lemma_aragon_part_b`.
- `Papers.arxiv_2411_12376.compositeObj`,
  `Papers.arxiv_2411_12376.IsCompositeProblem`,
  `Papers.arxiv_2411_12376.IsStandingAssumption`,
  `Papers.arxiv_2411_12376.ProxGradParams`, `Papers.arxiv_2411_12376.ProxGradTrace`,
  `Papers.arxiv_2411_12376.IsNonmonotoneProxGradParams`,
  `Papers.arxiv_2411_12376.IsNonmonotoneProxGradSeq`.

## Source correspondence

- `convergence_theory_nonmonotone_prox_gradient2.tex` (`arXiv:2411.12376`):
  - `\eqref{Eq:ComOpt}`: `compositeObj`, `IsCompositeProblem`.
  - Section 2: Q-linear / R-linear convergence, `IsMStationary`,
    `\eqref{eq:sumrule}` (`mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt`),
    `\label{def:klproperty}` (`IsKLDesingularizer`, `HasKLDesingularizerAt`, `HasKLPropertyAt`),
    `\label{Lem:Aragon}` (`lemma_aragon_part_a_*`, `lemma_aragon_part_b`).
  - Section 3: `\label{genas}` (`IsStandingAssumption`),
    `\label{Alg:NonmonotoneProxPoint}` (`ProxGradParams`, `ProxGradTrace`,
    `IsNonmonotoneProxGradParams`, `IsNonmonotoneProxGradSeq`).

## Formalization Notes

- Lemma 2.2 (`Lem:Aragon` (a)) states linear convergence with rate `1 - 1 / β` for arbitrary
  `β > 0`, which leaves `(0, 1]` unexcluded (`1 - 1 / β ≤ 0 ∉ (0, 1)`). When `0 < β ≤ 1`,
  `{s_k}` instead terminates finitely at `0` (`lemma_aragon_part_a_of_le_one`), whereas rate
  `1 - 1 / β ∈ (0, 1)` requires `1 < β` (`lemma_aragon_part_a_of_one_lt`; see
  `not_lemma_aragon_part_a_unrestricted`).
- Algorithm 3.2 (`Alg:NonmonotoneProxPoint`) requires `ε > 0` in line 1 while assuming the line-5
  stopping criterion never triggers. Because any run with an accumulation point drives the line-5
  residual to `0`, `0 < prm.eps` precludes infinite non-terminating sequences with accumulation
  points; `IsNonmonotoneProxGradParams` uses `0 ≤ prm.eps` (allowing `ε = 0` for the
  infinite-sequence theory).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_12376

/-! ### Convergence Rate Definitions and Root-Test Equivalence -/

section ConvergenceRates

variable {H : Type*} [NormedAddCommGroup H]

/-- Norm characterization of `Optimization.ConvergesQLinearlyTo` on a normed additive group. -/
theorem convergesQLinearlyTo_iff_norm {x : ℕ → H} {xStar : H} {c : ℝ} :
    Optimization.ConvergesQLinearlyTo x xStar c ↔
      0 < c ∧ c < 1 ∧ ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖ := by
  simp only [Optimization.convergesQLinearlyTo_iff, dist_eq_norm]

/-- Guarded root-test R-linear convergence criterion `limsup_{k → ∞} ‖x k - x^*‖ ^ (1 / k) < 1`.
The `IsBoundedUnder` guard rules out `Filter.limsup`'s unbounded default `0`. -/
def IsRootTestRLin (x : ℕ → H) (xStar : H) : Prop :=
  Filter.IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) ∧
    Filter.limsup (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) atTop < 1

/-- Definitional unfolding of `IsRootTestRLin`. -/
theorem isRootTestRLin_def (x : ℕ → H) (xStar : H) :
    IsRootTestRLin x xStar =
      (Filter.IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) atTop < 1) :=
  rfl

/-- Simplification characterization of `IsRootTestRLin`. -/
@[simp, grind =]
theorem isRootTestRLin_iff {x : ℕ → H} {xStar : H} :
    IsRootTestRLin x xStar ↔
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) ∧
        Filter.limsup (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) atTop < 1 :=
  Iff.rfl

private lemma tendsto_const_rpow_inv_nat {C : ℝ} (hC : 0 < C) :
    Tendsto (fun k : ℕ ↦ C ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun k : ℕ ↦ C ^ (1 / (k : ℝ))) atTop (𝓝 (C ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv
  simpa [Real.rpow_zero] using hc

/-- Equivalence between geometric-envelope R-linear convergence
(`Optimization.ConvergesRLinearlyTo`) and the guarded root-test criterion `IsRootTestRLin`. -/
theorem convergesRLinearlyTo_iff_isRootTestRLin {x : ℕ → H} {xStar : H} :
    Optimization.ConvergesRLinearlyTo x xStar ↔ IsRootTestRLin x xStar := by
  constructor
  · rintro ⟨μ, hμ, C, hC, k₀, hk₀⟩
    let μ₁ : ℝ := (μ + 1) / 2
    have hμμ₁ : μ < μ₁ := by dsimp [μ₁]; linarith [hμ.2]
    have hμ₁_lt : μ₁ < 1 := by dsimp [μ₁]; linarith [hμ.2]
    have hpow_lim : Tendsto (fun k : ℕ ↦ C ^ (1 / (k : ℝ)) * μ) atTop (𝓝 (1 * μ)) :=
      (tendsto_const_rpow_inv_nat hC).mul_const μ
    rw [one_mul] at hpow_lim
    have hev_lt : ∀ᶠ k : ℕ in atTop, C ^ (1 / (k : ℝ)) * μ ≤ μ₁ :=
      (hpow_lim.eventually (Iio_mem_nhds hμμ₁)).mono fun _ h ↦ h.le
    have hev_bound : ∀ᶠ k : ℕ in atTop, ‖x k - xStar‖ ^ (1 / (k : ℝ)) ≤ μ₁ := by
      filter_upwards [eventually_ge_atTop (max k₀ 1), hev_lt] with k hk hCμ
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_right k₀ 1).trans hk))
      have hxk := hk₀ k ((le_max_left k₀ 1).trans hk)
      rw [dist_eq_norm] at hxk
      have hrpow1 : ‖x k - xStar‖ ^ (1 / (k : ℝ)) ≤ (C * μ ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (norm_nonneg _) hxk (one_div_nonneg.2 hk_pos.le)
      have hrpow2 : (C * μ ^ k) ^ (1 / (k : ℝ)) = C ^ (1 / (k : ℝ)) * μ := by
        rw [Real.mul_rpow hC.le (pow_nonneg hμ.1.le k), ← Real.rpow_natCast μ k,
          ← Real.rpow_mul hμ.1.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      linarith
    have hbdd_up : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) :=
      ⟨μ₁, eventually_map.2 hev_bound⟩
    have hbdd_dn : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) :=
      Filter.isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun k ↦
        Real.rpow_nonneg (norm_nonneg _) _) |>.isCoboundedUnder_le
    refine ⟨hbdd_up, (Filter.limsup_le_of_le hbdd_dn hev_bound).trans_lt hμ₁_lt⟩
  · rintro ⟨hbdd_up, hlim_lt⟩
    let L : ℝ := Filter.limsup (fun k : ℕ ↦ ‖x k - xStar‖ ^ (1 / (k : ℝ))) atTop
    let μ : ℝ := max (1 / 2) ((L + 1) / 2)
    have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hμ_lt : μ < 1 := max_lt (by norm_num) (by dsimp [L]; linarith)
    have hL_lt : L < μ := lt_of_lt_of_le (by dsimp [L]; linarith) (le_max_right _ _)
    have hev_lt : ∀ᶠ k : ℕ in atTop, ‖x k - xStar‖ ^ (1 / (k : ℝ)) < μ :=
      Filter.eventually_lt_of_limsup_lt hL_lt hbdd_up
    refine Optimization.convergesRLinearlyTo_of_eventually_le hμ_pos hμ_lt (C := 1) ?_
    filter_upwards [hev_lt, eventually_ge_atTop 1] with k hlt hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le hk_pos.le
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    simpa [dist_eq_norm] using hpow

/-- Domination by a Q-linearly convergent null sequence implies R-linear convergence. -/
theorem convergesRLinearlyTo_of_norm_le_mul_pow {x : ℕ → H} {xStar : H} {ω μ : ℝ}
    (hω : 0 < ω) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ᶠ k in atTop, ‖x k - xStar‖ ≤ ω * μ ^ k) :
    Optimization.ConvergesRLinearlyTo x xStar := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hle
  exact ⟨μ, hμ, ω, hω, k₀, fun k hk ↦ by simpa [dist_eq_norm] using hk₀ k hk⟩

end ConvergenceRates

/-! ### M-Stationarity, Robustness, and Composite Sum Rule -/

section SubdifferentialCalculus

/-- An element `x` is an *M-stationary point* (Mordukhovich stationary point) of `θ : X → EReal`
when `0 ∈ VariationalAnalysis.innerLimitingSubdiff θ x`. -/
def IsMStationary {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (θ : X → EReal) (x : X) : Prop :=
  (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff θ x

/-- Definitional unfolding of `IsMStationary`. -/
theorem isMStationary_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (θ : X → EReal) (x : X) :
    IsMStationary θ x = ((0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff θ x) :=
  rfl

/-- Simplification characterization of `IsMStationary`. -/
@[simp, grind =]
theorem isMStationary_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {θ : X → EReal} {x : X} :
    IsMStationary θ x ↔ (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff θ x :=
  Iff.rfl

/-- Every local minimizer of `θ` at which `θ x` is finite is M-stationary. -/
theorem isMStationary_of_isLocalMin {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {θ : X → EReal} {x : X} (hbot : θ x ≠ ⊥) (htop : θ x ≠ ⊤) (hmin : IsLocalMin θ x) :
    IsMStationary θ x := by
  rw [isMStationary_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

/-- Sequential graph closure (robustness) of `VariationalAnalysis.innerLimitingSubdiff`. -/
theorem mem_innerLimitingSubdiff_of_tendsto {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {θ : X → EReal} {x g : X} {u d : ℕ → X}
    (hbot : θ x ≠ ⊥) (htop : θ x ≠ ⊤)
    (hmem : ∀ n, d n ∈ VariationalAnalysis.innerLimitingSubdiff θ (u n))
    (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun n ↦ (θ (u n)).toReal) atTop (𝓝 (θ x).toReal))
    (hd : Tendsto d atTop (𝓝 g)) :
    g ∈ VariationalAnalysis.innerLimitingSubdiff θ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto hbot htop hmem hu hval
    (((innerSL ℝ : X →L[ℝ] (X →L[ℝ] ℝ)).continuous.tendsto g).comp hd)

private lemma toDual_eq_innerSL {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (v : X) :
    InnerProductSpace.toDual ℝ X v = innerSL ℝ v := by
  ext w; simp

/-- **Composite limiting-subdifferential sum rule**: for a real function `f` that is `C¹` at `x`
and an arbitrary `φ : X → EReal`, `v ∈ ∂(f + φ)(x)` if and only if `v - ∇f(x) ∈ ∂φ(x)`. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {φ : X → EReal} {x v : X}
    (hf : ContDiffAt ℝ 1 f x) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal) + φ y) x ↔
      v - gradient f x ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  have hfun : (fun y ↦ (f y : EReal) + φ y) = fun y ↦ φ y + (f y : EReal) :=
    funext fun y ↦ add_comm _ _
  have hgrad : fderiv ℝ f x = innerSL ℝ (gradient f x) := by
    rw [← toDual_eq_innerSL, toDual_gradient]
  rw [hfun, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf, hgrad,
    ← map_sub, VariationalAnalysis.mem_innerLimitingSubdiff_iff]

/-- Set-equality form of the composite limiting-subdifferential sum rule for `f + φ`. -/
theorem innerLimitingSubdiff_add_coe_eq_of_contDiffAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {φ : X → EReal} {x : X}
    (hf : ContDiffAt ℝ 1 f x) :
    VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal) + φ y) x =
      (fun w ↦ gradient f x + w) '' VariationalAnalysis.innerLimitingSubdiff φ x := by
  ext v
  simp only [Set.mem_image]
  rw [mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf]
  constructor
  · intro hv
    exact ⟨v - gradient f x, hv, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [add_sub_cancel_left] using hw

/-- M-stationarity equivalence for a composite objective `f + φ` with `f` `C¹` at `x`:
`0 ∈ ∂(f + φ)(x)` iff `-∇f(x) ∈ ∂φ(x)`. -/
theorem isMStationary_composite_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {f : X → ℝ} {φ : X → EReal} {x : X} (hf : ContDiffAt ℝ 1 f x) :
    IsMStationary (fun y ↦ (f y : EReal) + φ y) x ↔
      -(gradient f x) ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  simpa [isMStationary_iff, zero_sub] using
    (mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt (φ := φ) (v := 0) hf)

end SubdifferentialCalculus

/-! ### Kurdyka–Łojasiewicz Property -/

section KLProperty

/-- A *desingularization function* `χ : [0, η] → [0, ∞)` (`η > 0`): continuous and concave on
`[0, η]`, `C¹` on `(0, η)`, with `χ 0 = 0`, `0 ≤ χ t` on `[0, η]`, and `0 < deriv χ t` on
`(0, η)`. -/
def IsKLDesingularizer (η : ℝ) (χ : ℝ → ℝ) : Prop :=
  0 < η ∧ χ 0 = 0 ∧ ContinuousOn χ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) χ ∧
    ContDiffOn ℝ 1 χ (Set.Ioo 0 η) ∧ (∀ t ∈ Set.Icc 0 η, 0 ≤ χ t) ∧
    (∀ t ∈ Set.Ioo 0 η, 0 < deriv χ t)

/-- Definitional unfolding of `IsKLDesingularizer`. -/
theorem isKLDesingularizer_def (η : ℝ) (χ : ℝ → ℝ) :
    IsKLDesingularizer η χ =
      (0 < η ∧ χ 0 = 0 ∧ ContinuousOn χ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) χ ∧
        ContDiffOn ℝ 1 χ (Set.Ioo 0 η) ∧ (∀ t ∈ Set.Icc 0 η, 0 ≤ χ t) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < deriv χ t)) :=
  rfl

/-- Simplification characterization of `IsKLDesingularizer`. -/
@[simp, grind =]
theorem isKLDesingularizer_iff {η : ℝ} {χ : ℝ → ℝ} :
    IsKLDesingularizer η χ ↔
      0 < η ∧ χ 0 = 0 ∧ ContinuousOn χ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) χ ∧
        ContDiffOn ℝ 1 χ (Set.Ioo 0 η) ∧ (∀ t ∈ Set.Icc 0 η, 0 ≤ χ t) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < deriv χ t) :=
  Iff.rfl

namespace IsKLDesingularizer

/-- The horizon `η` of a desingularizer is strictly positive. -/
theorem eta_pos {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) : 0 < η := h.1

/-- A desingularizer vanishes at `0`. -/
theorem map_zero {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) : χ 0 = 0 := h.2.1

/-- A desingularizer is continuous on `[0, η]`. -/
theorem continuousOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    ContinuousOn χ (Set.Icc 0 η) := h.2.2.1

/-- A desingularizer is concave on `[0, η]`. -/
theorem concaveOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    ConcaveOn ℝ (Set.Icc 0 η) χ := h.2.2.2.1

/-- A desingularizer is `C¹` on `(0, η)`. -/
theorem contDiffOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    ContDiffOn ℝ 1 χ (Set.Ioo 0 η) := h.2.2.2.2.1

/-- A desingularizer is nonnegative on `[0, η]`. -/
theorem nonneg {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {t : ℝ} (ht : t ∈ Set.Icc 0 η) :
    0 ≤ χ t := h.2.2.2.2.2.1 t ht

/-- A desingularizer has strictly positive derivative on `(0, η)`. -/
theorem deriv_pos {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) : 0 < deriv χ t := h.2.2.2.2.2.2 t ht

/-- A desingularizer is differentiable at every point of `(0, η)`. -/
theorem differentiableAt {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) : DifferentiableAt ℝ χ t :=
  (h.contDiffOn.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)

/-- A desingularizer induces `TauCeti.IsDesingularizingOn η χ`. -/
theorem isDesingularizingOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    TauCeti.IsDesingularizingOn η χ :=
  ⟨h.eta_pos, h.map_zero, h.continuousOn.mono Ico_subset_Icc_self,
    h.concaveOn.subset Ico_subset_Icc_self (convex_Ico 0 η),
    fun _ hr ↦ ⟨h.differentiableAt hr, h.deriv_pos hr⟩⟩

/-- Every desingularizer is strictly increasing on `[0, η]`. -/
theorem strictMonoOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    StrictMonoOn χ (Set.Icc 0 η) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 η) h.continuousOn ?_
  rw [interior_Icc]
  exact fun _ ht ↦ h.deriv_pos ht

/-- Every desingularizer is monotone on `[0, η]`. -/
theorem monotoneOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    MonotoneOn χ (Set.Icc 0 η) :=
  h.strictMonoOn.monotoneOn

/-- Concave tangent inequality for a desingularizer on `[0, η]`. -/
theorem mul_sub_le_sub {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < η) (hb0 : 0 < b) :
    deriv χ b * (b - a) ≤ χ b - χ a :=
  h.isDesingularizingOn.mul_sub_le_sub ha hab hb hb0

end IsKLDesingularizer

/-- The power function `t ↦ c * t ^ κ` (`c > 0`, `κ ∈ (0, 1)`) is a KL desingularizer on `[0, η]`
for any `η > 0`. -/
theorem isKLDesingularizer_mul_rpow {η c κ : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    IsKLDesingularizer η (fun t ↦ c * t ^ κ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ c * t ^ κ) (Set.Icc 0 η) :=
    continuousOn_const.mul (Real.continuous_rpow_const hκ.1.le).continuousOn
  have hconc : ConcaveOn ℝ (Set.Icc 0 η) (fun t : ℝ ↦ c * t ^ κ) :=
    ((Real.concaveOn_rpow hκ.1.le hκ.2.le).smul hc.le).subset
      Icc_subset_Ici_self (convex_Icc 0 η)
  have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ c * t ^ κ) (Set.Ioo 0 η) := by
    refine contDiffOn_const.mul fun t ht ↦ ?_
    exact (Real.contDiffAt_rpow_const_of_ne ht.1.ne').contDiffWithinAt
  have hnn : ∀ t ∈ Set.Icc 0 η, 0 ≤ c * t ^ κ := fun t ht ↦
    mul_nonneg hc.le (Real.rpow_nonneg ht.1 κ)
  have hdp : ∀ t ∈ Set.Ioo 0 η, 0 < deriv (fun s : ℝ ↦ c * s ^ κ) t := fun t ht ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ κ) (c * (κ * t ^ (κ - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul c
    rw [hd.deriv]
    exact mul_pos hc (mul_pos hκ.1 (Real.rpow_pos_of_pos ht.1 _))
  exact ⟨hη, by simp [Real.zero_rpow hκ.1.ne'], hcont, hconc, hcd, hnn, hdp⟩

/-- The Kurdyka–Łojasiewicz property of `g : X → EReal` at `xStar` witnessed by horizon `η > 0`
and desingularizer `χ`. The inequality is expressed directly on every subgradient
`v ∈ innerLimitingSubdiff g x`, guarding against Mathlib's totalized `Metric.infDist 0 ∅ = 0`. -/
def HasKLDesingularizerAt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (g : X → EReal) (xStar : X) (η : ℝ) (χ : ℝ → ℝ) : Prop :=
  (VariationalAnalysis.innerLimitingSubdiff g xStar).Nonempty ∧
    IsKLDesingularizer η χ ∧
    ∃ U : Set X, IsOpen U ∧ xStar ∈ U ∧
      ∀ x ∈ U, g xStar < g x → g x < g xStar + (η : EReal) →
        ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff g x,
          1 ≤ deriv χ ((g x).toReal - (g xStar).toReal) * ‖v‖

/-- Definitional unfolding of `HasKLDesingularizerAt`. -/
theorem hasKLDesingularizerAt_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (g : X → EReal) (xStar : X) (η : ℝ) (χ : ℝ → ℝ) :
    HasKLDesingularizerAt g xStar η χ =
      ((VariationalAnalysis.innerLimitingSubdiff g xStar).Nonempty ∧
        IsKLDesingularizer η χ ∧
        ∃ U : Set X, IsOpen U ∧ xStar ∈ U ∧
          ∀ x ∈ U, g xStar < g x → g x < g xStar + (η : EReal) →
            ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff g x,
              1 ≤ deriv χ ((g x).toReal - (g xStar).toReal) * ‖v‖) :=
  rfl

/-- Simplification characterization of `HasKLDesingularizerAt`. -/
@[simp, grind =]
theorem hasKLDesingularizerAt_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {g : X → EReal} {xStar : X} {η : ℝ} {χ : ℝ → ℝ} :
    HasKLDesingularizerAt g xStar η χ ↔
      (VariationalAnalysis.innerLimitingSubdiff g xStar).Nonempty ∧
        IsKLDesingularizer η χ ∧
        ∃ U : Set X, IsOpen U ∧ xStar ∈ U ∧
          ∀ x ∈ U, g xStar < g x → g x < g xStar + (η : EReal) →
            ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff g x,
              1 ≤ deriv χ ((g x).toReal - (g xStar).toReal) * ‖v‖ :=
  Iff.rfl

/-- Guarded `Metric.infDist` equivalence for the KL inequality on `innerLimitingSubdiff`. -/
theorem forall_innerLimitingSubdiff_kl_iff_infDist {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {g : X → EReal} {x : X} {c : ℝ}
    (hc : 0 ≤ c) :
    (∀ v ∈ VariationalAnalysis.innerLimitingSubdiff g x, 1 ≤ c * ‖v‖) ↔
      ((VariationalAnalysis.innerLimitingSubdiff g x).Nonempty →
        1 ≤ c * Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff g x)) := by
  have hne_iff : (VariationalAnalysis.innerLimitingSubdiff g x).Nonempty →
      ((∀ v ∈ VariationalAnalysis.innerLimitingSubdiff g x, 1 ≤ c * ‖v‖) ↔
        1 ≤ c * Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff g x)) := by
    intro hne
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rcases hne with ⟨v, hv⟩
      exact ⟨fun h ↦ by have := h v hv; norm_num at this, fun h ↦ by norm_num at h⟩
    · constructor
      · intro h
        have hinv : c⁻¹ ≤ Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff g x) :=
          (Metric.le_infDist hne).2 fun v hv ↦ by
            rw [dist_zero_left]
            exact (inv_le_iff_one_le_mul₀' hc_pos).2 (h v hv)
        exact (inv_le_iff_one_le_mul₀' hc_pos).1 hinv
      · intro h v hv
        have hle : Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff g x) ≤ ‖v‖ := by
          simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : X)) hv
        exact h.trans (mul_le_mul_of_nonneg_left hle hc_pos.le)
  exact ⟨fun h hne ↦ (hne_iff hne).1 h, fun h v hv ↦ (hne_iff ⟨v, hv⟩).2 (h ⟨v, hv⟩) v hv⟩

/-- `g : X → EReal` satisfies the *Kurdyka–Łojasiewicz (KL) property* at `xStar`:
`∂g(xStar) ≠ ∅` and there exist `η > 0` and a desingularizer `χ` on `[0, η]` satisfying the KL
inequality on a neighborhood of `xStar`. -/
def HasKLPropertyAt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (g : X → EReal) (xStar : X) : Prop :=
  ∃ (η : ℝ) (χ : ℝ → ℝ), HasKLDesingularizerAt g xStar η χ

/-- Definitional unfolding of `HasKLPropertyAt`. -/
theorem hasKLPropertyAt_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (g : X → EReal) (xStar : X) :
    HasKLPropertyAt g xStar = (∃ (η : ℝ) (χ : ℝ → ℝ), HasKLDesingularizerAt g xStar η χ) :=
  rfl

/-- Simplification characterization of `HasKLPropertyAt`. -/
@[simp, grind =]
theorem hasKLPropertyAt_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {g : X → EReal} {xStar : X} :
    HasKLPropertyAt g xStar ↔ ∃ (η : ℝ) (χ : ℝ → ℝ), HasKLDesingularizerAt g xStar η χ :=
  Iff.rfl

private lemma ereal_lt_and_lt_add_coe_iff {a η : ℝ} (x y : EReal)
    (hx_eq : x = (a : EReal)) :
    (x < y ∧ y < x + (η : EReal)) ↔ (y ≠ ⊥ ∧ y ≠ ⊤ ∧ y.toReal ∈ Set.Ioo a (a + η)) := by
  subst hx_eq
  constructor
  · rintro ⟨h1, h2⟩
    have hbot : y ≠ ⊥ := fun hy ↦ by simp [hy] at h1
    have htop : y ≠ ⊤ := fun hy ↦ by
      rw [hy, ← EReal.coe_add] at h2
      exact (not_le.2 h2) le_top
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at h1
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
    exact ⟨hbot, htop, h1, h2⟩
  · rintro ⟨hbot, htop, h1, h2⟩
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
    refine ⟨h1, ?_⟩
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    exact h2

/-- Equivalence between `HasKLPropertyAt` and `VariationalAnalysis.HasLocalSubdiffKLAt` whenever
`VariationalAnalysis.innerLimitingSubdiff g xStar` is nonempty. -/
theorem hasKLPropertyAt_iff_hasLocalSubdiffKLAt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {g : X → EReal} {xStar : X}
    (hne : (VariationalAnalysis.innerLimitingSubdiff g xStar).Nonempty) :
    HasKLPropertyAt g xStar ↔ VariationalAnalysis.HasLocalSubdiffKLAt g xStar := by
  rcases hne with ⟨v₀, hv₀⟩
  have hbot_s : g xStar ≠ ⊥ := hv₀.1
  have htop_s : g xStar ≠ ⊤ := hv₀.2.1
  have hx_eq : g xStar = ((g xStar).toReal : EReal) := (EReal.coe_toReal htop_s hbot_s).symm
  constructor
  · rintro ⟨η, χ, _, hdes, U, hU_open, hxU, hkl⟩
    refine ⟨hbot_s, htop_s, U, hU_open.mem_nhds hxU, η, χ, hdes.isDesingularizingOn,
      fun x hx hbot htop hxval ξ hξ ↦ ?_⟩
    have hlt := (ereal_lt_and_lt_add_coe_iff (η := η) (g xStar) (g x) hx_eq).2
      ⟨hbot, htop, hxval⟩
    set w : X := (InnerProductSpace.toDual ℝ X).symm ξ
    have hw_eq : innerSL ℝ w = ξ := by
      rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]
    have hw_mem : w ∈ VariationalAnalysis.innerLimitingSubdiff g x := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hw_eq]; exact hξ
    have hnorm : ‖w‖ = ‖ξ‖ := by
      rw [← hw_eq, innerSL_apply_norm]
    simpa [hnorm] using hkl x hx hlt.1 hlt.2 w hw_mem
  · rintro ⟨_, _, U, hU, η, χ, hsat⟩
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.1 hU
    let η' : ℝ := η / 2
    have hη' : 0 < η' := half_pos hsat.1.eta_pos
    have hIcc : Set.Icc 0 η' ⊆ Set.Ico 0 η := fun t ht ↦
      ⟨ht.1, ht.2.trans_lt (half_lt_self hsat.1.eta_pos)⟩
    have hcd : ContDiffOn ℝ 1 χ (Set.Ioo 0 η') :=
      (VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hsat.1).mono
        (Ioo_subset_Ioo_right (half_lt_self hsat.1.eta_pos).le)
    have hdes' : IsKLDesingularizer η' χ :=
      ⟨hη', hsat.1.map_zero, hsat.1.continuousOn.mono hIcc,
        hsat.1.concaveOn.subset hIcc (convex_Icc 0 η'), hcd,
        fun t ht ↦ hsat.1.nonneg (hIcc ht),
        fun t ht ↦ hsat.1.deriv_pos ⟨ht.1, ht.2.trans (half_lt_self hsat.1.eta_pos)⟩⟩
    refine ⟨η', χ, ⟨v₀, hv₀⟩, hdes', V, hV_open, hxV, fun x hxV h1 h2 v hv ↦ ?_⟩
    obtain ⟨hbot, htop, hxval⟩ :=
      (ereal_lt_and_lt_add_coe_iff (η := η') (g xStar) (g x) hx_eq).1 ⟨h1, h2⟩
    have hmem' : (g x).toReal ∈ Set.Ioo (g xStar).toReal ((g xStar).toReal + η) :=
      ⟨hxval.1, lt_trans hxval.2 (by dsimp [η']; linarith [hsat.1.eta_pos])⟩
    have hres := hsat.2 x (hVU hxV) hbot htop hmem' (innerSL ℝ v) hv
    simpa [innerSL_apply_norm] using hres

end KLProperty

/-! ### Aragón Artacho et al. (2018) Rate Recursion Lemma -/

section AragonLemma

/-- Counterexample showing that the Aragón Artacho et al. (2018) linear-rate recursion fails
without `1 < β`: for `s 0 = 4`, `s (k + 1) = 0`, `α = 1 / 2`, and `β = 1 / 2`, all hypotheses
hold (`α ∈ (0, 1]`, `β > 0`, `s ≥ 0`, `Antitone s`, `s → 0`, `s k ^ α ≤ β * (s k - s (k + 1))`
for all `k`), yet `1 - 1 / β = -1 ∉ (0, 1)` so `s` does not converge Q-linearly to `0` with
rate `1 - 1 / β`. -/
theorem not_lemma_aragon_part_a_unrestricted :
    ∃ (s : ℕ → ℝ) (α β : ℝ),
      α ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < β ∧ (∀ k, 0 ≤ s k) ∧ Antitone s ∧
      Tendsto s atTop (𝓝 0) ∧ (∀ k, s k ^ α ≤ β * (s k - s (k + 1))) ∧
      ¬ Optimization.ConvergesQLinearlyTo s 0 (1 - 1 / β) := by
  let s : ℕ → ℝ := fun k ↦ if k = 0 then 4 else 0
  refine ⟨s, 1 / 2, 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; by_cases hk : k = 0 <;> simp [s, hk]
  · intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [s, ha, hb]
    · simp [s, ha, hb]
    · omega
    · simp [s, ha, hb]
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      have hk0 : k ≠ 0 := by omega
      simp [s, hk0])
  · intro k
    by_cases hk : k = 0
    · subst hk
      norm_num [s]
    · simp [s, hk]
  · intro hq
    have hpos : (0 : ℝ) < 1 - 1 / (1 / 2 : ℝ) := hq.1
    norm_num at hpos

/-- Q-linear convergence for a nonnegative antitone null sequence satisfying
`s k ^ α ≤ β * (s k - s (k + 1))` eventually with `α ∈ (0, 1]` and `1 < β`: `s` converges
Q-linearly to `0` with rate `1 - 1 / β ∈ (0, 1)`. -/
theorem lemma_aragon_part_a_of_one_lt {s : ℕ → ℝ} {α β : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : 1 < β)
    (hs_nn : ∀ k, 0 ≤ s k) (hs_anti : Antitone s) (hs_lim : Tendsto s atTop (𝓝 0))
    (hstep : ∀ᶠ k in atTop, s k ^ α ≤ β * (s k - s (k + 1))) :
    Optimization.ConvergesQLinearlyTo s 0 (1 - 1 / β) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  refine ⟨sub_pos.2 ((div_lt_one hβ_pos).2 hβ), by linarith [one_div_pos.2 hβ_pos], ?_⟩
  filter_upwards [hs_lim.eventually (Iic_mem_nhds zero_lt_one), hstep] with k hk_le1 hk_step
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nn (k + 1)), Real.dist_eq, sub_zero,
    abs_of_nonneg (hs_nn k)]
  rcases eq_or_lt_of_le (hs_nn k) with hk0 | hk_pos
  · have hk1 : s (k + 1) = 0 := le_antisymm (hk0 ▸ hs_anti (Nat.le_succ k)) (hs_nn (k + 1))
    rw [← hk0, hk1, mul_zero]
  · have hpow : s k ≤ s k ^ α := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hk_pos hk_le1 hα.2
    have hdiv : (1 / β) * s k ≤ s k - s (k + 1) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hβ_pos, mul_comm]
      exact hpow.trans hk_step
    linarith

/-- Complementary finite-termination regime when `β ≤ 1` for a nonnegative antitone null sequence
satisfying `s k ^ α ≤ β * (s k - s (k + 1))` eventually with `α ∈ (0, 1]`: `s` reaches `0` in
finitely many steps. -/
theorem lemma_aragon_part_a_of_le_one {s : ℕ → ℝ} {α β : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ_le : β ≤ 1)
    (hs_nn : ∀ k, 0 ≤ s k) (hs_anti : Antitone s) (hs_lim : Tendsto s atTop (𝓝 0))
    (hstep : ∀ᶠ k in atTop, s k ^ α ≤ β * (s k - s (k + 1))) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, s k = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hs_lim.eventually (Iic_mem_nhds zero_lt_one)).and hstep)
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  have hN1 : s (N + 1) = 0 := by
    by_contra hne
    have hpos1 : 0 < s (N + 1) := lt_of_le_of_ne (hs_nn (N + 1)) (Ne.symm hne)
    have hpos0 : 0 < s N := hpos1.trans_le (hs_anti (Nat.le_succ N))
    obtain ⟨hle1, hstepN⟩ := hN N le_rfl
    have hpow : s N ≤ s N ^ α := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos0 hle1 hα.2
    have hmul_le : β * (s N - s (N + 1)) ≤ s N - s (N + 1) :=
      mul_le_of_le_one_left (sub_nonneg.2 (hs_anti (Nat.le_succ N))) hβ_le
    linarith
  exact le_antisymm (hN1 ▸ hs_anti hk) (hs_nn k)

/-- Polynomial decay bound for a nonnegative antitone sequence satisfying
`s k ^ α ≤ β * (s k - s (k + 1))` eventually with `α > 1` and `β > 0`: there exists `η > 0`
such that `s k ≤ η * k ^ (-(1 / (α - 1)))` for all sufficiently large `k`. -/
theorem lemma_aragon_part_b {s : ℕ → ℝ} {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β)
    (hs_nn : ∀ k, 0 ≤ s k) (hs_anti : Antitone s)
    (hstep : ∀ᶠ k in atTop, s k ^ α ≤ β * (s k - s (k + 1))) :
    ∃ η > (0 : ℝ), ∀ᶠ k in atTop, s k ≤ η * (k : ℝ) ^ (-(1 / (α - 1))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
  have htail := Optimization.rpow_tail_le_of_rpow_le_sub_succ_gt_one hα hβ
    (fun k _ ↦ hs_nn k) (fun k _ ↦ hs_anti (Nat.le_succ k)) (fun k hk _ ↦ hN k hk)
  have hc_pos : 0 < ((α - 1) / (2 * β)) ^ (-(1 / (α - 1))) :=
    Real.rpow_pos_of_pos (div_pos (sub_pos.2 hα) (mul_pos two_pos hβ)) _
  exact ⟨_, hc_pos, eventually_atTop.2 ⟨max (2 * N) 1, htail⟩⟩

end AragonLemma

/-! ### Composite Objective, Standing Assumptions, and Nonmonotone Proximal Gradient Algorithm -/

section ObjectiveAndAssumptions

/-- Composite objective `ψ(x) := f(x) + φ(x)` taking values in `EReal`. -/
noncomputable def compositeObj {X : Type*} (f : X → ℝ) (φ : X → EReal) (x : X) : EReal :=
  (f x : EReal) + φ x

/-- Definitional unfolding of `compositeObj`. -/
theorem compositeObj_def {X : Type*} (f : X → ℝ) (φ : X → EReal) :
    compositeObj f φ = fun x ↦ (f x : EReal) + φ x :=
  rfl

/-- Pointwise evaluation of `compositeObj`. -/
@[simp, grind =]
theorem compositeObj_apply {X : Type*} (f : X → ℝ) (φ : X → EReal) (x : X) :
    compositeObj f φ x = (f x : EReal) + φ x :=
  rfl

/-- `compositeObj f φ x` is finite from above iff `φ x ≠ ⊤`. -/
theorem compositeObj_ne_top_iff {X : Type*} {f : X → ℝ} {φ : X → EReal} {x : X} :
    compositeObj f φ x ≠ ⊤ ↔ φ x ≠ ⊤ := by
  rw [compositeObj_apply]
  exact ⟨fun hne htop ↦ hne (by simp [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]),
    fun hne ↦ EReal.add_ne_top (EReal.coe_ne_top _) hne⟩

/-- Baseline regularity for a composite optimization problem: `f : X → ℝ` is `C¹`, while
`φ : X → EReal` is proper and lower semicontinuous. -/
def IsCompositeProblem {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → ℝ) (φ : X → EReal) : Prop :=
  ContDiff ℝ 1 f ∧ VariationalAnalysis.IsProperPotential φ ∧ LowerSemicontinuous φ

/-- Definitional unfolding of `IsCompositeProblem`. -/
theorem isCompositeProblem_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → ℝ) (φ : X → EReal) :
    IsCompositeProblem f φ =
      (ContDiff ℝ 1 f ∧ VariationalAnalysis.IsProperPotential φ ∧ LowerSemicontinuous φ) :=
  rfl

/-- Simplification characterization of `IsCompositeProblem`. -/
@[simp, grind =]
theorem isCompositeProblem_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {φ : X → EReal} :
    IsCompositeProblem f φ ↔
      ContDiff ℝ 1 f ∧ VariationalAnalysis.IsProperPotential φ ∧ LowerSemicontinuous φ :=
  Iff.rfl

/-- Standing assumptions for nonmonotone proximal gradient convergence together with baseline
composite problem regularity:
(a) `ψ` is bounded from below on `dom(φ)`,
(b) `φ` is bounded from below by an affine function `x ↦ ⟪aAff, x⟫ + bAff`, and
(c) `∇f` is locally Lipschitz continuous. -/
def IsStandingAssumption {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) : Prop :=
  IsCompositeProblem f φ ∧
    (∃ cLb : ℝ, ∀ x : X, φ x ≠ ⊤ → (cLb : EReal) ≤ compositeObj f φ x) ∧
    (∃ (aAff : X) (bAff : ℝ), ∀ x : X, ((⟪aAff, x⟫_ℝ + bAff : ℝ) : EReal) ≤ φ x) ∧
    LocallyLipschitz (gradient f)

/-- Definitional unfolding of `IsStandingAssumption`. -/
theorem isStandingAssumption_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) :
    IsStandingAssumption f φ =
      (IsCompositeProblem f φ ∧
        (∃ cLb : ℝ, ∀ x : X, φ x ≠ ⊤ → (cLb : EReal) ≤ compositeObj f φ x) ∧
        (∃ (aAff : X) (bAff : ℝ), ∀ x : X, ((⟪aAff, x⟫_ℝ + bAff : ℝ) : EReal) ≤ φ x) ∧
        LocallyLipschitz (gradient f)) :=
  rfl

/-- Simplification characterization of `IsStandingAssumption`. -/
@[simp, grind =]
theorem isStandingAssumption_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {f : X → ℝ} {φ : X → EReal} :
    IsStandingAssumption f φ ↔
      IsCompositeProblem f φ ∧
        (∃ cLb : ℝ, ∀ x : X, φ x ≠ ⊤ → (cLb : EReal) ≤ compositeObj f φ x) ∧
        (∃ (aAff : X) (bAff : ℝ), ∀ x : X, ((⟪aAff, x⟫_ℝ + bAff : ℝ) : EReal) ≤ φ x) ∧
        LocallyLipschitz (gradient f) :=
  Iff.rfl

namespace IsStandingAssumption

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {f : X → ℝ} {φ : X → EReal}

/-- Under `IsStandingAssumption`, `f` is `C¹`. -/
theorem contDiff (h : IsStandingAssumption f φ) : ContDiff ℝ 1 f := h.1.1

/-- Under `IsStandingAssumption`, `φ` is proper. -/
theorem isProperPotential (h : IsStandingAssumption f φ) :
    VariationalAnalysis.IsProperPotential φ := h.1.2.1

/-- Under `IsStandingAssumption`, `φ` is lower semicontinuous. -/
theorem lowerSemicontinuous (h : IsStandingAssumption f φ) : LowerSemicontinuous φ := h.1.2.2

/-- Under `IsStandingAssumption`, `compositeObj f φ` is bounded below on `dom(φ)` (and in fact on
all of `X` since `φ x = ⊤` yields `compositeObj f φ x = ⊤`). -/
theorem bddBelow (h : IsStandingAssumption f φ) :
    ∃ cLb : ℝ, ∀ x : X, (cLb : EReal) ≤ compositeObj f φ x := by
  rcases h.2.1 with ⟨cLb, hc⟩
  refine ⟨cLb, fun x ↦ ?_⟩
  by_cases hx : φ x = ⊤
  · simp [compositeObj_apply, hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · exact hc x hx

/-- Under `IsStandingAssumption`, `φ` admits a global affine minorant. -/
theorem affine_lower_bound (h : IsStandingAssumption f φ) :
    ∃ (aAff : X) (bAff : ℝ), ∀ x : X, ((⟪aAff, x⟫_ℝ + bAff : ℝ) : EReal) ≤ φ x :=
  h.2.2.1

/-- Under `IsStandingAssumption`, `gradient f` is locally Lipschitz. -/
theorem locallyLipschitz_gradient (h : IsStandingAssumption f φ) :
    LocallyLipschitz (gradient f) :=
  h.2.2.2

/-- Under `IsStandingAssumption`, `compositeObj f φ` is never `⊥`. -/
theorem compositeObj_ne_bot (h : IsStandingAssumption f φ) (x : X) :
    compositeObj f φ x ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, h.isProperPotential.ne_bot x⟩

/-- Under `IsStandingAssumption`, `compositeObj f φ` is lower semicontinuous. -/
theorem lowerSemicontinuous_compositeObj (h : IsStandingAssumption f φ) :
    LowerSemicontinuous (compositeObj f φ) := by
  intro x c hc
  have hfc : ContinuousAt f x := h.contDiff.continuous.continuousAt
  induction c with
  | bot =>
    exact Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.2 (h.compositeObj_ne_bot y)
  | top => exact False.elim (not_top_lt hc)
  | coe r =>
    have hgap : ∃ δ > (0 : ℝ), ((r - f x + δ : ℝ) : EReal) < φ x := by
      rw [compositeObj_apply] at hc
      generalize hφ : φ x = w at hc ⊢
      induction w with
      | bot => exact False.elim (h.isProperPotential.ne_bot x hφ)
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
      | coe s =>
        rw [← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hc
        exact ⟨(f x + s - r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨δ, hδ, hφ_lt⟩ := hgap
    have hf_ev := (tendsto_order.1 hfc.tendsto).1 (f x - δ) (by linarith)
    have hφ_ev := h.lowerSemicontinuous x ((r - f x + δ : ℝ) : EReal) hφ_lt
    filter_upwards [hf_ev, hφ_ev] with y hyf hyφ
    have hsum := EReal.add_lt_add_of_lt_of_le hyφ (EReal.coe_le_coe_iff.2 hyf.le)
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    have heq : ((r - f x + δ : ℝ) : EReal) + ((f x - δ : ℝ) : EReal) = (r : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    rw [heq] at hsum
    simpa [compositeObj_apply, add_comm] using hsum

end IsStandingAssumption

/-- In a complete real inner product space, `gradient f` is locally Lipschitz iff `fderiv ℝ f` is
locally Lipschitz. -/
theorem locallyLipschitz_gradient_iff_fderiv {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} :
    LocallyLipschitz (gradient f) ↔ LocallyLipschitz (fderiv ℝ f) := by
  have hdist : ∀ a b : X,
      dist (gradient f a) (gradient f b) = dist (fderiv ℝ f a) (fderiv ℝ f b) := fun a b ↦ by
    rw [← toDual_gradient (f := f) (x := a), ← toDual_gradient (f := f) (x := b)]
    exact ((InnerProductSpace.toDual ℝ X).isometry.dist_eq _ _).symm
  constructor
  · intro hg x
    obtain ⟨K, U, hU, hlip⟩ := hg x
    refine ⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [← hdist]
    exact hlip.dist_le_mul a ha b hb
  · intro hf x
    obtain ⟨K, U, hU, hlip⟩ := hf x
    refine ⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [hdist]
    exact hlip.dist_le_mul a ha b hb

/-- Parameter configuration for the mean-type nonmonotone proximal gradient method. -/
@[ext]
structure ProxGradParams (X : Type*) where
  /-- Practical stopping tolerance `ε` (`ε ≥ 0`; see `IsNonmonotoneProxGradParams`). -/
  eps : ℝ
  /-- Minimum initial stepsize `γ_min`. -/
  gammaMin : ℝ
  /-- Maximum initial stepsize `γ_max`. -/
  gammaMax : ℝ
  /-- Minimum nonmonotone descent parameter `α_min`. -/
  alphaMin : ℝ
  /-- Maximum nonmonotone descent parameter `α_max`. -/
  alphaMax : ℝ
  /-- Minimum backtracking factor `β_min`. -/
  betaMin : ℝ
  /-- Maximum backtracking factor `β_max`. -/
  betaMax : ℝ
  /-- Minimum reference averaging weight `p_min`. -/
  pMin : ℝ
  /-- Starting point `x^0 ∈ dom(φ)`. -/
  x0 : X

/-- Execution trace of the mean-type nonmonotone proximal gradient method, recording outer
iterates, reference values, accepted stepsizes and parameters, and inner backtracking trials. -/
@[ext]
structure ProxGradTrace (X : Type*) where
  /-- Outer iterate sequence `k ↦ x^k`. -/
  x : ℕ → X
  /-- Reference value sequence `k ↦ R_k`. -/
  rVal : ℕ → ℝ
  /-- Accepted stepsizes `k ↦ γ_k`. -/
  gamma : ℕ → ℝ
  /-- Initial trial stepsizes `k ↦ γ_{k,0} ∈ [γ_min, γ_max]`. -/
  gammaInit : ℕ → ℝ
  /-- Accepted nonmonotone parameters `k ↦ α_k ∈ [α_min, α_max]`. -/
  alpha : ℕ → ℝ
  /-- Reference averaging weights `k ↦ p_k ∈ [p_min, 1]`. -/
  p : ℕ → ℝ
  /-- Number of inner-loop rejections before acceptance at outer step `k`. -/
  backtrackCount : ℕ → ℕ
  /-- Inner-loop trial stepsizes `k, t ↦ γ_{k,t}`. -/
  gammaTrial : ℕ → ℕ → ℝ
  /-- Inner-loop trial proximal iterates `k, t ↦ x^{k+1}_{trial,t}`. -/
  xTrial : ℕ → ℕ → X
  /-- Inner-loop trial parameters `k, t ↦ α_{k,t} ∈ [α_min, α_max]`. -/
  alphaTrial : ℕ → ℕ → ℝ
  /-- Inner-loop trial backtracking factors `k, t ↦ β_{k,t} ∈ [β_min, β_max]`. -/
  betaTrial : ℕ → ℕ → ℝ

/-- Feasibility predicate for `ProxGradParams`, requiring `0 ≤ prm.eps` (so `ε = 0` is permitted
for infinite non-terminating sequences with accumulation points), `0 < prm.gammaMin ≤ prm.gammaMax`,
`0 < prm.alphaMin ≤ prm.alphaMax < 1`, `0 < prm.betaMin ≤ prm.betaMax < 1`, `0 < prm.pMin ≤ 1`,
and `prm.x0 ∈ dom(φ)`. -/
def IsNonmonotoneProxGradParams {X : Type*} (φ : X → EReal) (prm : ProxGradParams X) : Prop :=
  0 ≤ prm.eps ∧
    0 < prm.gammaMin ∧ prm.gammaMin ≤ prm.gammaMax ∧
    0 < prm.alphaMin ∧ prm.alphaMin ≤ prm.alphaMax ∧ prm.alphaMax < 1 ∧
    0 < prm.betaMin ∧ prm.betaMin ≤ prm.betaMax ∧ prm.betaMax < 1 ∧
    0 < prm.pMin ∧ prm.pMin ≤ 1 ∧
    φ prm.x0 ≠ ⊤

/-- Definitional unfolding of `IsNonmonotoneProxGradParams`. -/
theorem isNonmonotoneProxGradParams_def {X : Type*} (φ : X → EReal) (prm : ProxGradParams X) :
    IsNonmonotoneProxGradParams φ prm =
      (0 ≤ prm.eps ∧
        0 < prm.gammaMin ∧ prm.gammaMin ≤ prm.gammaMax ∧
        0 < prm.alphaMin ∧ prm.alphaMin ≤ prm.alphaMax ∧ prm.alphaMax < 1 ∧
        0 < prm.betaMin ∧ prm.betaMin ≤ prm.betaMax ∧ prm.betaMax < 1 ∧
        0 < prm.pMin ∧ prm.pMin ≤ 1 ∧
        φ prm.x0 ≠ ⊤) :=
  rfl

/-- Simplification characterization of `IsNonmonotoneProxGradParams`. -/
@[simp, grind =]
theorem isNonmonotoneProxGradParams_iff {X : Type*} {φ : X → EReal} {prm : ProxGradParams X} :
    IsNonmonotoneProxGradParams φ prm ↔
      0 ≤ prm.eps ∧
        0 < prm.gammaMin ∧ prm.gammaMin ≤ prm.gammaMax ∧
        0 < prm.alphaMin ∧ prm.alphaMin ≤ prm.alphaMax ∧ prm.alphaMax < 1 ∧
        0 < prm.betaMin ∧ prm.betaMin ≤ prm.betaMax ∧ prm.betaMax < 1 ∧
        0 < prm.pMin ∧ prm.pMin ≤ 1 ∧
        φ prm.x0 ≠ ⊤ :=
  Iff.rfl

/-- Predicate expressing that `tr : ProxGradTrace X` is an infinite sequence generated by the
mean-type nonmonotone proximal gradient method on `(f, φ)` with parameters `prm` without
triggering the stopping-residual test `‖(1 / γ_k)(x^{k+1} - x^k) - ∇f(x^{k+1}) + ∇f(x^k)‖ ≤ ε`. -/
def IsNonmonotoneProxGradSeq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) (prm : ProxGradParams X)
    (tr : ProxGradTrace X) : Prop :=
  tr.x 0 = prm.x0 ∧
    tr.rVal 0 = f prm.x0 + (φ prm.x0).toReal ∧
    ∀ k : ℕ,
      tr.gammaInit k ∈ Set.Icc prm.gammaMin prm.gammaMax ∧
      tr.gammaTrial k 0 = tr.gammaInit k ∧
      (∀ t ≤ tr.backtrackCount k,
        tr.xTrial k t ∈ VariationalAnalysis.highOrderProxOp φ 2 (tr.gammaTrial k t)
          (tr.x k - tr.gammaTrial k t • gradient f (tr.x k)) ∧
        prm.eps < ‖(1 / tr.gammaTrial k t) • (tr.xTrial k t - tr.x k) -
          gradient f (tr.xTrial k t) + gradient f (tr.x k)‖ ∧
        tr.alphaTrial k t ∈ Set.Icc prm.alphaMin prm.alphaMax ∧
        tr.betaTrial k t ∈ Set.Icc prm.betaMin prm.betaMax) ∧
      (∀ t < tr.backtrackCount k,
        ((tr.rVal k - (1 - tr.alphaTrial k t) / (2 * tr.gammaTrial k t) *
          ‖tr.xTrial k t - tr.x k‖ ^ 2 : ℝ) : EReal) < compositeObj f φ (tr.xTrial k t) ∧
        tr.gammaTrial k (t + 1) = tr.betaTrial k t * tr.gammaTrial k t) ∧
      compositeObj f φ (tr.xTrial k (tr.backtrackCount k)) ≤
        ((tr.rVal k - (1 - tr.alphaTrial k (tr.backtrackCount k)) /
          (2 * tr.gammaTrial k (tr.backtrackCount k)) *
          ‖tr.xTrial k (tr.backtrackCount k) - tr.x k‖ ^ 2 : ℝ) : EReal) ∧
      tr.gamma k = tr.gammaTrial k (tr.backtrackCount k) ∧
      tr.alpha k = tr.alphaTrial k (tr.backtrackCount k) ∧
      tr.x (k + 1) = tr.xTrial k (tr.backtrackCount k) ∧
      tr.p (k + 1) ∈ Set.Icc prm.pMin 1 ∧
      tr.rVal (k + 1) = (1 - tr.p (k + 1)) * tr.rVal k +
        tr.p (k + 1) * (f (tr.x (k + 1)) + (φ (tr.x (k + 1))).toReal)

/-- Definitional unfolding of `IsNonmonotoneProxGradSeq`. -/
theorem isNonmonotoneProxGradSeq_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) (prm : ProxGradParams X)
    (tr : ProxGradTrace X) :
    IsNonmonotoneProxGradSeq f φ prm tr =
      (tr.x 0 = prm.x0 ∧
        tr.rVal 0 = f prm.x0 + (φ prm.x0).toReal ∧
        ∀ k : ℕ,
          tr.gammaInit k ∈ Set.Icc prm.gammaMin prm.gammaMax ∧
          tr.gammaTrial k 0 = tr.gammaInit k ∧
          (∀ t ≤ tr.backtrackCount k,
            tr.xTrial k t ∈ VariationalAnalysis.highOrderProxOp φ 2 (tr.gammaTrial k t)
              (tr.x k - tr.gammaTrial k t • gradient f (tr.x k)) ∧
            prm.eps < ‖(1 / tr.gammaTrial k t) • (tr.xTrial k t - tr.x k) -
              gradient f (tr.xTrial k t) + gradient f (tr.x k)‖ ∧
            tr.alphaTrial k t ∈ Set.Icc prm.alphaMin prm.alphaMax ∧
            tr.betaTrial k t ∈ Set.Icc prm.betaMin prm.betaMax) ∧
          (∀ t < tr.backtrackCount k,
            ((tr.rVal k - (1 - tr.alphaTrial k t) / (2 * tr.gammaTrial k t) *
              ‖tr.xTrial k t - tr.x k‖ ^ 2 : ℝ) : EReal) < compositeObj f φ (tr.xTrial k t) ∧
            tr.gammaTrial k (t + 1) = tr.betaTrial k t * tr.gammaTrial k t) ∧
          compositeObj f φ (tr.xTrial k (tr.backtrackCount k)) ≤
            ((tr.rVal k - (1 - tr.alphaTrial k (tr.backtrackCount k)) /
              (2 * tr.gammaTrial k (tr.backtrackCount k)) *
              ‖tr.xTrial k (tr.backtrackCount k) - tr.x k‖ ^ 2 : ℝ) : EReal) ∧
          tr.gamma k = tr.gammaTrial k (tr.backtrackCount k) ∧
          tr.alpha k = tr.alphaTrial k (tr.backtrackCount k) ∧
          tr.x (k + 1) = tr.xTrial k (tr.backtrackCount k) ∧
          tr.p (k + 1) ∈ Set.Icc prm.pMin 1 ∧
          tr.rVal (k + 1) = (1 - tr.p (k + 1)) * tr.rVal k +
            tr.p (k + 1) * (f (tr.x (k + 1)) + (φ (tr.x (k + 1))).toReal)) :=
  rfl

namespace IsNonmonotoneProxGradSeq

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {f : X → ℝ} {φ : X → EReal} {prm : ProxGradParams X} {tr : ProxGradTrace X}

/-- All inner-loop trial stepsizes `tr.gammaTrial k t` (`t ≤ tr.backtrackCount k`) lie in
`(0, prm.gammaMax]`. -/
theorem gammaTrial_pos (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k t : ℕ) (ht : t ≤ tr.backtrackCount k) :
    0 < tr.gammaTrial k t := by
  have hk := htr.2.2 k
  induction t with
  | zero =>
    rw [hk.2.1]
    exact lt_of_lt_of_le hprm.2.1 hk.1.1
  | succ t ih =>
    have hlt : t < tr.backtrackCount k := Nat.lt_of_succ_le ht
    rw [(hk.2.2.2.1 t hlt).2]
    have hβ_pos : 0 < tr.betaTrial k t :=
      lt_of_lt_of_le hprm.2.2.2.2.2.2.1 (hk.2.2.1 t hlt.le).2.2.2.1
    exact mul_pos hβ_pos (ih hlt.le)

/-- Every accepted stepsize `tr.gamma k` is strictly positive. -/
theorem gamma_pos (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    0 < tr.gamma k := by
  rw [(htr.2.2 k).2.2.2.2.2.1]
  exact gammaTrial_pos hprm htr k (tr.backtrackCount k) le_rfl

/-- Every inner-loop trial stepsize is at most `prm.gammaMax`. -/
theorem gammaTrial_le_gammaMax (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k t : ℕ) (ht : t ≤ tr.backtrackCount k) :
    tr.gammaTrial k t ≤ prm.gammaMax := by
  have hk := htr.2.2 k
  induction t with
  | zero =>
    rw [hk.2.1]
    exact hk.1.2
  | succ t ih =>
    have hlt : t < tr.backtrackCount k := Nat.lt_of_succ_le ht
    rw [(hk.2.2.2.1 t hlt).2]
    have hβ_le : tr.betaTrial k t ≤ 1 :=
      (hk.2.2.1 t hlt.le).2.2.2.2.trans hprm.2.2.2.2.2.2.2.2.1.le
    have hγ_nn : 0 ≤ tr.gammaTrial k t := (gammaTrial_pos hprm htr k t hlt.le).le
    exact (mul_le_of_le_one_left hγ_nn hβ_le).trans (ih hlt.le)

/-- Every accepted stepsize `tr.gamma k` is at most `prm.gammaMax`. -/
theorem gamma_le_gammaMax (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    tr.gamma k ≤ prm.gammaMax := by
  rw [(htr.2.2 k).2.2.2.2.2.1]
  exact gammaTrial_le_gammaMax hprm htr k (tr.backtrackCount k) le_rfl

/-- Accepted stepsize `tr.gamma k` satisfies `prm.gammaMin ≤ tr.gamma k` when
`tr.backtrackCount k = 0`. -/
theorem gammaMin_le_gamma_of_backtrackCount_zero (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {k : ℕ} (h0 : tr.backtrackCount k = 0) : prm.gammaMin ≤ tr.gamma k := by
  have hk := htr.2.2 k
  rw [hk.2.2.2.2.2.1, h0, hk.2.1]
  exact hk.1.1

/-- Accepted iterate `tr.x (k + 1)` belongs to
`VariationalAnalysis.highOrderProxOp φ 2 (tr.gamma k) (tr.x k - tr.gamma k • gradient f (tr.x k))`.
-/
theorem succ_mem_highOrderProxOp (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    tr.x (k + 1) ∈ VariationalAnalysis.highOrderProxOp φ 2 (tr.gamma k)
      (tr.x k - tr.gamma k • gradient f (tr.x k)) := by
  have hk := htr.2.2 k
  rw [hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1]
  exact (hk.2.2.1 (tr.backtrackCount k) le_rfl).1

/-- Strict residual lower bound `prm.eps < ‖(1 / tr.gamma k) • (tr.x (k + 1) - tr.x k) -
gradient f (tr.x (k + 1)) + gradient f (tr.x k)‖` for the accepted step. -/
theorem eps_lt_residual (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    prm.eps < ‖(1 / tr.gamma k) • (tr.x (k + 1) - tr.x k) -
      gradient f (tr.x (k + 1)) + gradient f (tr.x k)‖ := by
  have hk := htr.2.2 k
  rw [hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1]
  exact (hk.2.2.1 (tr.backtrackCount k) le_rfl).2.1

/-- Consecutive iterates are distinct (`x^{k+1} ≠ x^k`) whenever the stopping-residual tolerance
never triggers. -/
theorem succ_ne_self (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    tr.x (k + 1) ≠ tr.x k := by
  intro heq
  have hlt := eps_lt_residual htr k
  rw [heq, sub_self, smul_zero, zero_sub, neg_add_cancel, norm_zero] at hlt
  linarith [hprm.1]

/-- Accepted parameter `tr.alpha k` lies in `[prm.alphaMin, prm.alphaMax]`. -/
theorem alpha_mem (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    tr.alpha k ∈ Set.Icc prm.alphaMin prm.alphaMax := by
  have hk := htr.2.2 k
  rw [hk.2.2.2.2.2.2.1]
  exact (hk.2.2.1 (tr.backtrackCount k) le_rfl).2.2.1

/-- Reference weight `tr.p (k + 1)` lies in `[prm.pMin, 1]`. -/
theorem p_succ_mem (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    tr.p (k + 1) ∈ Set.Icc prm.pMin 1 :=
  (htr.2.2 k).2.2.2.2.2.2.2.2.1

/-- Accepted descent inequality `ψ(x^{k+1}) ≤ R_k - (1 - α_k)/(2 γ_k) ‖x^{k+1} - x^k‖²`. -/
theorem compositeObj_succ_le (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    compositeObj f φ (tr.x (k + 1)) ≤
      ((tr.rVal k - (1 - tr.alpha k) / (2 * tr.gamma k) *
        ‖tr.x (k + 1) - tr.x k‖ ^ 2 : ℝ) : EReal) := by
  have hk := htr.2.2 k
  rw [hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1]
  exact hk.2.2.2.2.1

/-- Reference value update `R_{k+1} = (1 - p_{k+1}) R_k + p_{k+1} ψ(x^{k+1})`. -/
theorem rVal_succ_eq (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    tr.rVal (k + 1) = (1 - tr.p (k + 1)) * tr.rVal k +
      tr.p (k + 1) * (f (tr.x (k + 1)) + (φ (tr.x (k + 1))).toReal) :=
  (htr.2.2 k).2.2.2.2.2.2.2.2.2

end IsNonmonotoneProxGradSeq

end ObjectiveAndAssumptions

end Papers.arxiv_2411_12376
