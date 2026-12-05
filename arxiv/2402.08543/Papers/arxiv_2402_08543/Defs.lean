module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v1), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Convex.Deriv

/-!
# Regularized Empirical Risk Minimization, Leave-One-Out Stability, and Risk Decomposition

Foundational definitions, strongly convex variational guarantees, deterministic stability bounds,
data $\sigma$-algebras, risk functionals, and assumption predicates for leave-one-out cross
validation of regularized empirical risk minimizers (R-ERM) with non-differentiable penalties on
closed convex parameter sets in $\mathbb{R}^p$.

## Main declarations

- **R-ERM objectives and minimizers**:
  `rermObjectiveSubset`, `rermObjective`, `rermObjectiveLeaveOne`, `rermObjectiveLeaveTwo`,
  `strongConvexOn_rermObjectiveSubset`, `isMinOn_sub_ge_strongConvex`,
  `existsUnique_isMinOn_rermObjectiveSubset`, `rermMinimizerSubset`, `rermMinimizer`,
  `rermMinimizerLeaveOne`, `rermMinimizerLeaveTwo`, `rermMinimizerSubset_congr_on`,
  `continuous_rermMinimizerSubset`.
- **Deterministic stability bounds**:
  `norm_rermMinimizerSubset_sub_le_of_sup_diff`, `norm_rermMinimizer_sub_smooth_le`,
  `norm_rermMinimizerLeaveOne_sub_smooth_le`, `norm_rermMinimizerSubset_insert_sub_le`,
  `norm_rermMinimizerSubset_insert_sub_le_min`, `norm_rermMinimizer_sub_leaveOne_le`,
  `norm_rermMinimizer_sub_leaveOne_le_min`, `norm_rermMinimizerLeaveOne_sub_leaveTwo_le`,
  `norm_rermMinimizerLeaveOne_sub_leaveTwo_le_min`.
- **Data $\sigma$-algebras, risk functionals, and assumption predicates**:
  `subsetSigmaAlg`, `dataSigmaAlg`, `leaveOneSigmaAlg`, `leaveTwoSigmaAlg`, `subsetSigmaAlg_le`,
  `subsetSigmaAlg_mono`, `measurable_rermMinimizerSubset_subsetSigmaAlg`, `leaveOneOutRisk`,
  `outOfSampleRisk`, `cvTermV1`, `cvTermV2`, `integral_lo_sub_oo_sq_le_two_mul_add`,
  `IsPolyGrowthLoss`, `HasBoundedMoments`.

## Source correspondence

- `Consistency_LO.tex` (`arXiv:2402.08543v1`):
  problem setup, `\label{eq:opt:prob}`, `\label{eq:OO}`, `\label{eq:beta_wo_i}`,
  `\label{subsec:assumptions}` (Assumptions A1–A5), `\label{eq:v1+v2}`,
  `\label{lem:beta_lo_error}`, and `\label{lem:beta_smooth_error}`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2402_08543

/-! ### 1. R-ERM Objectives and Strongly Convex Minimization -/

section Objectives

/-- Subset-indexed R-ERM objective
`(∑ j ∈ S, ℓ (y j) ⟪x j, β⟫_ℝ) + lam * ((1 - η) * r₀ β + η * ‖β‖ ^ 2)`. -/
noncomputable def rermObjectiveSubset {n p : ℕ} (S : Finset (Fin n)) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ j ∈ S, ℓ (y j) ⟪x j, β⟫_ℝ) + lam * ((1 - η) * r₀ β + η * ‖β‖ ^ 2)

/-- Definitional unfolding of `rermObjectiveSubset`. -/
theorem rermObjectiveSubset_def {n p : ℕ} (S : Finset (Fin n)) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    rermObjectiveSubset S ℓ r₀ lam η y x β =
      (∑ j ∈ S, ℓ (y j) ⟪x j, β⟫_ℝ) + lam * ((1 - η) * r₀ β + η * ‖β‖ ^ 2) :=
  rfl

/-- Full-sample R-ERM objective on `Finset.univ`. -/
noncomputable def rermObjective {n p : ℕ} (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  rermObjectiveSubset Finset.univ ℓ r₀ lam η y x β

/-- Definitional unfolding of `rermObjective`. -/
theorem rermObjective_def {n p : ℕ} (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    rermObjective ℓ r₀ lam η y x β =
      rermObjectiveSubset Finset.univ ℓ r₀ lam η y x β :=
  rfl

/-- Leave-one-out R-ERM objective excluding observation `i`. -/
noncomputable def rermObjectiveLeaveOne {n p : ℕ} (i : Fin n) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  rermObjectiveSubset (Finset.univ.erase i) ℓ r₀ lam η y x β

/-- Definitional unfolding of `rermObjectiveLeaveOne`. -/
theorem rermObjectiveLeaveOne_def {n p : ℕ} (i : Fin n) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    rermObjectiveLeaveOne i ℓ r₀ lam η y x β =
      rermObjectiveSubset (Finset.univ.erase i) ℓ r₀ lam η y x β :=
  rfl

/-- Leave-two-out R-ERM objective excluding observations `i` and `j`. -/
noncomputable def rermObjectiveLeaveTwo {n p : ℕ} (i j : Fin n) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  rermObjectiveSubset ((Finset.univ.erase i).erase j) ℓ r₀ lam η y x β

/-- Definitional unfolding of `rermObjectiveLeaveTwo`. -/
theorem rermObjectiveLeaveTwo_def {n p : ℕ} (i j : Fin n) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    rermObjectiveLeaveTwo i j ℓ r₀ lam η y x β =
      rermObjectiveSubset ((Finset.univ.erase i).erase j) ℓ r₀ lam η y x β :=
  rfl

private lemma rermObjectiveSubset_nonneg {n p : ℕ} (S : Finset (Fin n)) {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hlam : 0 ≤ lam) (hη_pos : 0 ≤ η) (hη_lt : η ≤ 1)
    (β : EuclideanSpace ℝ (Fin p)) :
    0 ≤ rermObjectiveSubset S ℓ r₀ lam η y x β := by
  rw [rermObjectiveSubset_def]
  have hsum : 0 ≤ ∑ j ∈ S, ℓ (y j) ⟪x j, β⟫_ℝ :=
    Finset.sum_nonneg fun j _ ↦ hℓ_nn (y j) ⟪x j, β⟫_ℝ
  have hreg : 0 ≤ lam * ((1 - η) * r₀ β + η * ‖β‖ ^ 2) :=
    mul_nonneg hlam (add_nonneg (mul_nonneg (sub_nonneg.mpr hη_lt) (hr₀_nn β))
      (mul_nonneg hη_pos (sq_nonneg _)))
  exact add_nonneg hsum hreg

private lemma mul_norm_sq_le_rermObjectiveSubset {n p : ℕ} (S : Finset (Fin n)) {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hlam : 0 ≤ lam) (hη_lt : η ≤ 1)
    (β : EuclideanSpace ℝ (Fin p)) :
    lam * η * ‖β‖ ^ 2 ≤ rermObjectiveSubset S ℓ r₀ lam η y x β := by
  rw [rermObjectiveSubset_def]
  have hsum : 0 ≤ ∑ j ∈ S, ℓ (y j) ⟪x j, β⟫_ℝ :=
    Finset.sum_nonneg fun j _ ↦ hℓ_nn (y j) ⟪x j, β⟫_ℝ
  have hr : 0 ≤ lam * ((1 - η) * r₀ β) :=
    mul_nonneg hlam (mul_nonneg (sub_nonneg.mpr hη_lt) (hr₀_nn β))
  linarith

private lemma continuous_rermObjectiveSubset {n p : ℕ} (S : Finset (Fin n)) {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_cont : Continuous r₀) :
    Continuous (rermObjectiveSubset S ℓ r₀ lam η y x) := by
  have hfun : rermObjectiveSubset S ℓ r₀ lam η y x = fun β ↦
      (∑ j ∈ S, ℓ (y j) ⟪x j, β⟫_ℝ) + lam * ((1 - η) * r₀ β + η * ‖β‖ ^ 2) := by
    ext β
    exact rermObjectiveSubset_def S ℓ r₀ lam η y x β
  rw [hfun]
  refine Continuous.add (continuous_finsetSum S fun j _ ↦ ?_) ?_
  · exact (hℓ_cont (y j)).comp (continuous_const.inner continuous_id)
  · exact continuous_const.mul ((continuous_const.mul hr₀_cont).add
      (continuous_const.mul (continuous_norm.pow 2)))

/-- Strong convexity of `rermObjectiveSubset` on any convex set `Θ`, with modulus `2 * lam * η`. -/
theorem strongConvexOn_rermObjectiveSubset {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (hΘ : Convex ℝ Θ)
    (hℓ : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hr₀ : ConvexOn ℝ Set.univ r₀)
    (hlam : 0 ≤ lam) (hη : η ≤ 1) :
    StrongConvexOn Θ (2 * lam * η) (rermObjectiveSubset S ℓ r₀ lam η y x) := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun β ↦ rermObjectiveSubset S ℓ r₀ lam η y x β - 2 * lam * η / 2 * ‖β‖ ^ 2) =
      fun β ↦ (∑ j ∈ S, ℓ (y j) ⟪x j, β⟫_ℝ) + lam * (1 - η) * r₀ β := by
    ext β
    rw [rermObjectiveSubset_def]
    ring
  rw [hsub]
  refine ⟨hΘ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hsum_le : ∑ j ∈ S, ℓ (y j) ⟪x j, a • β₁ + b • β₂⟫_ℝ ≤
      a * (∑ j ∈ S, ℓ (y j) ⟪x j, β₁⟫_ℝ) + b * (∑ j ∈ S, ℓ (y j) ⟪x j, β₂⟫_ℝ) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simpa only [smul_eq_mul] using (hℓ (y j)).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hr₀_le : lam * (1 - η) * r₀ (a • β₁ + b • β₂) ≤
      a * (lam * (1 - η) * r₀ β₁) + b * (lam * (1 - η) * r₀ β₂) := by
    have hcoeff : 0 ≤ lam * (1 - η) := mul_nonneg hlam (sub_nonneg.mpr hη)
    have hr := hr₀.2 (Set.mem_univ β₁) (Set.mem_univ β₂) ha hb hab
    simp only [smul_eq_mul] at hr
    calc
      lam * (1 - η) * r₀ (a • β₁ + b • β₂)
          ≤ lam * (1 - η) * (a * r₀ β₁ + b * r₀ β₂) := mul_le_mul_of_nonneg_left hr hcoeff
      _ = a * (lam * (1 - η) * r₀ β₁) + b * (lam * (1 - η) * r₀ β₂) := by ring
  calc
    (∑ j ∈ S, ℓ (y j) ⟪x j, a • β₁ + b • β₂⟫_ℝ) + lam * (1 - η) * r₀ (a • β₁ + b • β₂)
        ≤ (a * (∑ j ∈ S, ℓ (y j) ⟪x j, β₁⟫_ℝ) + b * (∑ j ∈ S, ℓ (y j) ⟪x j, β₂⟫_ℝ)) +
            (a * (lam * (1 - η) * r₀ β₁) + b * (lam * (1 - η) * r₀ β₂)) :=
          add_le_add hsum_le hr₀_le
    _ = a • ((∑ j ∈ S, ℓ (y j) ⟪x j, β₁⟫_ℝ) + lam * (1 - η) * r₀ β₁) +
          b • ((∑ j ∈ S, ℓ (y j) ⟪x j, β₂⟫_ℝ) + lam * (1 - η) * r₀ β₂) := by
        simp only [smul_eq_mul]; ring

/-- Quadratic growth of any strongly convex function around a constrained minimizer `βStar ∈ Θ`. -/
theorem isMinOn_sub_ge_strongConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : Set E} {m : ℝ} {f : E → ℝ} {βStar β : E} (hf : StrongConvexOn Θ m f)
    (hβStar : βStar ∈ Θ) (hmin : IsMinOn f Θ βStar) (hβ : β ∈ Θ) :
    m / 2 * ‖β - βStar‖ ^ 2 ≤ f β - f βStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (1 - t) * (m / 2 * ‖β - βStar‖ ^ 2) ≤ f β - f βStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • βStar + t • β ∈ Θ :=
      hf.1 hβStar hβ (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hle : f βStar ≤ f ((1 - t) • βStar + t • β) := hmin hmem
    have hsc := hf.2 hβStar hβ (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev βStar β] at hsc
    exact le_of_mul_le_mul_left
      (by linarith : t * ((1 - t) * (m / 2 * ‖β - βStar‖ ^ 2)) ≤ t * (f β - f βStar)) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (m / 2 * ‖β - βStar‖ ^ 2)) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - 0) * (m / 2 * ‖β - βStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

private lemma eq_of_isMinOn_rermObjectiveSubset {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hΘ_conv : Convex ℝ Θ)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hr₀_conv : ConvexOn ℝ Set.univ r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {β₁ β₂ : EuclideanSpace ℝ (Fin p)} (hβ₁ : β₁ ∈ Θ) (hβ₂ : β₂ ∈ Θ)
    (hmin₁ : IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β₁)
    (hmin₂ : IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β₂) :
    β₁ = β₂ := by
  have hsc := strongConvexOn_rermObjectiveSubset S y x hΘ_conv hℓ_conv hr₀_conv hlam.le hη_lt.le
  have hq := isMinOn_sub_ge_strongConvex hsc hβ₂ hmin₂ hβ₁
  have hle : rermObjectiveSubset S ℓ r₀ lam η y x β₁ ≤
      rermObjectiveSubset S ℓ r₀ lam η y x β₂ := hmin₁ hβ₂
  have hm : 0 < lam * η := mul_pos hlam hη_pos
  have hsq : ‖β₁ - β₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Existence and uniqueness of the constrained minimizer of `rermObjectiveSubset` on any
nonempty closed convex set `Θ`. -/
theorem existsUnique_isMinOn_rermObjectiveSubset {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    ∃! β, β ∈ Θ ∧ IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β := by
  obtain ⟨β₀, hβ₀⟩ := hΘ_ne
  let J := rermObjectiveSubset S ℓ r₀ lam η y x
  let R := Real.sqrt (J β₀ / (lam * η))
  have hJ₀ : 0 ≤ J β₀ :=
    rermObjectiveSubset_nonneg S hℓ_nn hr₀_nn hlam.le hη_pos.le hη_lt.le β₀
  have hlamη : 0 < lam * η := mul_pos hlam hη_pos
  have hdiv0 : 0 ≤ J β₀ / (lam * η) := div_nonneg hJ₀ hlamη.le
  have hβ₀_mem : β₀ ∈ Θ ∩ Metric.closedBall 0 R := by
    refine ⟨hβ₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Real.le_sqrt (norm_nonneg β₀) hdiv0).mpr ?_
    rw [le_div_iff₀' hlamη]
    exact mul_norm_sq_le_rermObjectiveSubset S hℓ_nn hr₀_nn hlam.le hη_lt.le β₀
  have hcomp : IsCompact (Θ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) R).inter_left hΘ_closed
  have hcont := continuous_rermObjectiveSubset S lam η y x hℓ_cont hr₀_cont
  obtain ⟨βStar, hβStar_mem, hminK⟩ := hcomp.exists_isMinOn ⟨β₀, hβ₀_mem⟩ hcont.continuousOn
  have hminΘ : IsMinOn J Θ βStar := fun β hβ ↦ by
    by_cases hR : ‖β‖ ≤ R
    · exact hminK ⟨hβ, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    · have hgt : R < ‖β‖ := lt_of_not_ge hR
      have hsq : R ^ 2 < ‖β‖ ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (J β₀ / (lam * η))]) hgt
      rw [Real.sq_sqrt hdiv0, div_lt_iff₀' hlamη] at hsq
      have hle_β₀ : J βStar ≤ J β₀ := hminK hβ₀_mem
      have hle_β : lam * η * ‖β‖ ^ 2 ≤ J β :=
        mul_norm_sq_le_rermObjectiveSubset S hℓ_nn hr₀_nn hlam.le hη_lt.le β
      exact hle_β₀.trans (hsq.le.trans hle_β)
  refine ⟨βStar, ⟨hβStar_mem.1, hminΘ⟩, fun β ⟨hβ, hmin⟩ ↦ ?_⟩
  exact eq_of_isMinOn_rermObjectiveSubset S hΘ_conv hℓ_conv hr₀_conv hlam hη_pos hη_lt
    hβ hβStar_mem.1 hmin hminΘ

/-- Canonical R-ERM minimizer of `rermObjectiveSubset S ℓ r₀ lam η y x` on `Θ`, choosing a
minimizer via `Classical.choose` when one exists and defaulting to `0` otherwise. -/
noncomputable def rermMinimizerSubset {n p : ℕ} (S : Finset (Fin n))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  @dite (EuclideanSpace ℝ (Fin p))
    (∃ β ∈ Θ, IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ 0)

/-- Definitional unfolding of `rermMinimizerSubset`. -/
theorem rermMinimizerSubset_def {n p : ℕ} (S : Finset (Fin n))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rermMinimizerSubset S Θ ℓ r₀ lam η y x =
      @dite (EuclideanSpace ℝ (Fin p))
        (∃ β ∈ Θ, IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) :=
  rfl

private lemma rermMinimizerSubset_mem_of_exists {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (h : ∃ β ∈ Θ, IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β) :
    rermMinimizerSubset S Θ ℓ r₀ lam η y x ∈ Θ := by
  rw [rermMinimizerSubset_def, dite_eq_left h]
  exact (Classical.choose_spec h).1

private lemma rermMinimizerSubset_isMinOn_of_exists {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (h : ∃ β ∈ Θ, IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β) :
    IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ
      (rermMinimizerSubset S Θ ℓ r₀ lam η y x) := by
  rw [rermMinimizerSubset_def, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- Membership of `rermMinimizerSubset` in `Θ` under standing convexity and nonnegativity. -/
theorem rermMinimizerSubset_mem {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    rermMinimizerSubset S Θ ℓ r₀ lam η y x ∈ Θ :=
  rermMinimizerSubset_mem_of_exists S
    (existsUnique_isMinOn_rermObjectiveSubset S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
      hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt).exists

/-- Optimality of `rermMinimizerSubset` on `Θ` under standing convexity and nonnegativity. -/
theorem rermMinimizerSubset_isMinOn {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ
      (rermMinimizerSubset S Θ ℓ r₀ lam η y x) :=
  rermMinimizerSubset_isMinOn_of_exists S
    (existsUnique_isMinOn_rermObjectiveSubset S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
      hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt).exists

/-- Uniqueness characterization: any minimizer `β ∈ Θ` of `rermObjectiveSubset` coincides with
`rermMinimizerSubset`. -/
theorem rermMinimizerSubset_unique {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (hΘ_conv : Convex ℝ Θ) (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : β ∈ Θ)
    (hmin : IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β) :
    rermMinimizerSubset S Θ ℓ r₀ lam η y x = β := by
  have hex : ∃ β' ∈ Θ, IsMinOn (rermObjectiveSubset S ℓ r₀ lam η y x) Θ β' := ⟨β, hβ, hmin⟩
  exact eq_of_isMinOn_rermObjectiveSubset S hΘ_conv hℓ_conv hr₀_conv hlam hη_pos hη_lt
    (rermMinimizerSubset_mem_of_exists S hex) hβ
    (rermMinimizerSubset_isMinOn_of_exists S hex) hmin

/-- Full-sample R-ERM estimator `β̂`. -/
noncomputable def rermMinimizer {n p : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (ℓ : ℝ → ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  rermMinimizerSubset Finset.univ Θ ℓ r₀ lam η y x

/-- Identification of `rermMinimizer` with `rermMinimizerSubset Finset.univ`. -/
theorem rermMinimizer_eq_subset {n p : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (ℓ : ℝ → ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rermMinimizer Θ ℓ r₀ lam η y x = rermMinimizerSubset Finset.univ Θ ℓ r₀ lam η y x :=
  rfl

/-- Definitional unfolding of `rermMinimizer` in terms of `rermObjective`. -/
theorem rermMinimizer_def {n p : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (ℓ : ℝ → ℝ → ℝ) (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rermMinimizer Θ ℓ r₀ lam η y x =
      @dite (EuclideanSpace ℝ (Fin p))
        (∃ β ∈ Θ, IsMinOn (rermObjective ℓ r₀ lam η y x) Θ β)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) :=
  rfl

/-- Membership of `rermMinimizer` in `Θ`. -/
theorem rermMinimizer_mem {n p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    rermMinimizer Θ ℓ r₀ lam η y x ∈ Θ :=
  rermMinimizerSubset_mem Finset.univ y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
    hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- Optimality of `rermMinimizer` for `rermObjective` on `Θ`. -/
theorem rermMinimizer_isMinOn {n p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    IsMinOn (rermObjective ℓ r₀ lam η y x) Θ (rermMinimizer Θ ℓ r₀ lam η y x) :=
  rermMinimizerSubset_isMinOn Finset.univ y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
    hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- Uniqueness characterization of `rermMinimizer`. -/
theorem rermMinimizer_unique {n p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {ℓ : ℝ → ℝ → ℝ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (hΘ_conv : Convex ℝ Θ) (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : β ∈ Θ)
    (hmin : IsMinOn (rermObjective ℓ r₀ lam η y x) Θ β) :
    rermMinimizer Θ ℓ r₀ lam η y x = β :=
  rermMinimizerSubset_unique Finset.univ hΘ_conv hℓ_conv hr₀_conv hlam hη_pos hη_lt hβ hmin

/-- Leave-one-out R-ERM estimator `β̂_{/i}` excluding observation `i`. -/
noncomputable def rermMinimizerLeaveOne {n p : ℕ} (i : Fin n)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  rermMinimizerSubset (Finset.univ.erase i) Θ ℓ r₀ lam η y x

/-- Identification of `rermMinimizerLeaveOne` with `rermMinimizerSubset (Finset.univ.erase i)`. -/
theorem rermMinimizerLeaveOne_eq_subset {n p : ℕ} (i : Fin n)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x =
      rermMinimizerSubset (Finset.univ.erase i) Θ ℓ r₀ lam η y x :=
  rfl

/-- Definitional unfolding of `rermMinimizerLeaveOne` in terms of `rermObjectiveLeaveOne`. -/
theorem rermMinimizerLeaveOne_def {n p : ℕ} (i : Fin n)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x =
      @dite (EuclideanSpace ℝ (Fin p))
        (∃ β ∈ Θ, IsMinOn (rermObjectiveLeaveOne i ℓ r₀ lam η y x) Θ β)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) :=
  rfl

/-- Membership of `rermMinimizerLeaveOne` in `Θ`. -/
theorem rermMinimizerLeaveOne_mem {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x ∈ Θ :=
  rermMinimizerSubset_mem (Finset.univ.erase i) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
    hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- Optimality of `rermMinimizerLeaveOne` for `rermObjectiveLeaveOne` on `Θ`. -/
theorem rermMinimizerLeaveOne_isMinOn {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    IsMinOn (rermObjectiveLeaveOne i ℓ r₀ lam η y x) Θ
      (rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x) :=
  rermMinimizerSubset_isMinOn (Finset.univ.erase i) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn
    hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- Uniqueness characterization of `rermMinimizerLeaveOne`. -/
theorem rermMinimizerLeaveOne_unique {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (hΘ_conv : Convex ℝ Θ) (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : β ∈ Θ)
    (hmin : IsMinOn (rermObjectiveLeaveOne i ℓ r₀ lam η y x) Θ β) :
    rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x = β :=
  rermMinimizerSubset_unique (Finset.univ.erase i) hΘ_conv hℓ_conv hr₀_conv hlam hη_pos hη_lt hβ
    hmin

/-- Leave-two-out R-ERM estimator `β̂_{/ij}` excluding observations `i` and `j`. -/
noncomputable def rermMinimizerLeaveTwo {n p : ℕ} (i j : Fin n)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  rermMinimizerSubset ((Finset.univ.erase i).erase j) Θ ℓ r₀ lam η y x

/-- Identification of `rermMinimizerLeaveTwo` with
`rermMinimizerSubset ((Finset.univ.erase i).erase j)`. -/
theorem rermMinimizerLeaveTwo_eq_subset {n p : ℕ} (i j : Fin n)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x =
      rermMinimizerSubset ((Finset.univ.erase i).erase j) Θ ℓ r₀ lam η y x :=
  rfl

/-- Definitional unfolding of `rermMinimizerLeaveTwo` in terms of `rermObjectiveLeaveTwo`. -/
theorem rermMinimizerLeaveTwo_def {n p : ℕ} (i j : Fin n)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ) (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x =
      @dite (EuclideanSpace ℝ (Fin p))
        (∃ β ∈ Θ, IsMinOn (rermObjectiveLeaveTwo i j ℓ r₀ lam η y x) Θ β)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) :=
  rfl

/-- Membership of `rermMinimizerLeaveTwo` in `Θ`. -/
theorem rermMinimizerLeaveTwo_mem {n p : ℕ} (i j : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x ∈ Θ :=
  rermMinimizerSubset_mem ((Finset.univ.erase i).erase j) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv
    hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- Optimality of `rermMinimizerLeaveTwo` for `rermObjectiveLeaveTwo` on `Θ`. -/
theorem rermMinimizerLeaveTwo_isMinOn {n p : ℕ} (i j : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    IsMinOn (rermObjectiveLeaveTwo i j ℓ r₀ lam η y x) Θ
      (rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x) :=
  rermMinimizerSubset_isMinOn ((Finset.univ.erase i).erase j) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv
    hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- Uniqueness characterization of `rermMinimizerLeaveTwo`. -/
theorem rermMinimizerLeaveTwo_unique {n p : ℕ} (i j : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} {y : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (hΘ_conv : Convex ℝ Θ) (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : β ∈ Θ)
    (hmin : IsMinOn (rermObjectiveLeaveTwo i j ℓ r₀ lam η y x) Θ β) :
    rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x = β :=
  rermMinimizerSubset_unique ((Finset.univ.erase i).erase j) hΘ_conv hℓ_conv hr₀_conv hlam hη_pos
    hη_lt hβ hmin

/-- `rermMinimizerSubset` depends only on observations `(y j, x j)` with `j ∈ S`. -/
theorem rermMinimizerSubset_congr_on {n p : ℕ} (S : Finset (Fin n))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (ℓ : ℝ → ℝ → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (lam η : ℝ)
    {y₁ y₂ : Fin n → ℝ} {x₁ x₂ : Fin n → EuclideanSpace ℝ (Fin p)}
    (h : ∀ j ∈ S, y₁ j = y₂ j ∧ x₁ j = x₂ j) :
    rermMinimizerSubset S Θ ℓ r₀ lam η y₁ x₁ =
      rermMinimizerSubset S Θ ℓ r₀ lam η y₂ x₂ := by
  have hobj : rermObjectiveSubset S ℓ r₀ lam η y₁ x₁ =
      rermObjectiveSubset S ℓ r₀ lam η y₂ x₂ := by
    ext β
    simp only [rermObjectiveSubset_def]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(h j hj).1, (h j hj).2]
  have hcongr : ∀ (f g : EuclideanSpace ℝ (Fin p) → ℝ), f = g →
      @dite (EuclideanSpace ℝ (Fin p)) (∃ β ∈ Θ, IsMinOn f Θ β) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ 0) =
      @dite (EuclideanSpace ℝ (Fin p)) (∃ β ∈ Θ, IsMinOn g Θ β) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ 0) := by
    rintro f _ rfl
    rfl
  rw [rermMinimizerSubset_def, rermMinimizerSubset_def]
  exact hcongr _ _ hobj

/-- Continuity of `rermMinimizerSubset` with respect to the dataset `(y, x)`. -/
theorem continuous_rermMinimizerSubset {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ}
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Continuous (fun p_data : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p)) ↦
      rermMinimizerSubset S Θ ℓ r₀ lam η p_data.1 p_data.2) := by
  have hℓ_cont_y : ∀ a, Continuous (ℓ a) := fun a ↦
    hℓ_cont.comp (Continuous.prodMk continuous_const continuous_id)
  let βstar : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) :=
    fun d ↦ rermMinimizerSubset S Θ ℓ r₀ lam η d.1 d.2
  let lossSum : ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p))) ×
      EuclideanSpace ℝ (Fin p) → ℝ :=
    fun z ↦ ∑ j ∈ S, ℓ (z.1.1 j) ⟪z.1.2 j, z.2⟫_ℝ
  have hlossSum_cont : Continuous lossSum := by
    refine continuous_finsetSum S fun j _ ↦ hℓ_cont.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_apply j).comp (continuous_fst.comp continuous_fst)
    · exact ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).inner continuous_snd
  rw [continuous_iff_continuousAt]
  intro d₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hmem : ∀ d, βstar d ∈ Θ := fun d ↦
    rermMinimizerSubset_mem S d.1 d.2 hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont_y
      hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hmin : ∀ d, IsMinOn (rermObjectiveSubset S ℓ r₀ lam η d.1 d.2) Θ (βstar d) := fun d ↦
    rermMinimizerSubset_isMinOn S d.1 d.2 hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont_y
      hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  let β₀ := βstar d₀
  have hlamη : 0 < lam * η := mul_pos hlam hη_pos
  have hJ₀_cont : Continuous (fun d : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p)) ↦
      rermObjectiveSubset S ℓ r₀ lam η d.1 d.2 β₀) := by
    have h1 : Continuous (fun d ↦ lossSum (d, β₀)) :=
      hlossSum_cont.comp (Continuous.prodMk continuous_id continuous_const)
    have h2 : Continuous (fun d : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p)) ↦
        lossSum (d, β₀) + lam * ((1 - η) * r₀ β₀ + η * ‖β₀‖ ^ 2)) :=
      h1.add continuous_const
    exact h2.congr fun d ↦ by simp only [rermObjectiveSubset_def, lossSum]
  have hbound_val : ∀ᶠ d in 𝓝 d₀,
      rermObjectiveSubset S ℓ r₀ lam η d.1 d.2 β₀ ≤
        rermObjectiveSubset S ℓ r₀ lam η d₀.1 d₀.2 β₀ + 1 := by
    have hlt : rermObjectiveSubset S ℓ r₀ lam η d₀.1 d₀.2 β₀ <
        rermObjectiveSubset S ℓ r₀ lam η d₀.1 d₀.2 β₀ + 1 := lt_add_one _
    exact ((hJ₀_cont.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le)
  let M₀ := rermObjectiveSubset S ℓ r₀ lam η d₀.1 d₀.2 β₀ + 1
  have hM₀_nonneg : 0 ≤ M₀ := by
    have := rermObjectiveSubset_nonneg S (y := d₀.1) (x := d₀.2) hℓ_nn hr₀_nn hlam.le hη_pos.le
      hη_lt.le β₀
    linarith
  let R := Real.sqrt (M₀ / (lam * η))
  let K : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall 0 R
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hβ_in_K : ∀ᶠ d in 𝓝 d₀, βstar d ∈ K := by
    filter_upwards [hbound_val] with d hd
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Real.le_sqrt (norm_nonneg _) (div_nonneg hM₀_nonneg hlamη.le)).mpr ?_
    rw [le_div_iff₀' hlamη]
    have h1 := mul_norm_sq_le_rermObjectiveSubset S (y := d.1) (x := d.2)
      hℓ_nn hr₀_nn hlam.le hη_lt.le (βstar d)
    have h2 : rermObjectiveSubset S ℓ r₀ lam η d.1 d.2 (βstar d) ≤
        rermObjectiveSubset S ℓ r₀ lam η d.1 d.2 β₀ := (hmin d) (hmem d₀)
    exact h1.trans (h2.trans hd)
  have hβ₀_in_K : β₀ ∈ K := hβ_in_K.self_of_nhds
  let ε := lam * η * δ ^ 2 / 2
  have hε_pos : 0 < ε := by positivity
  have hP : ∀ β ∈ K, ∀ᶠ z :
      ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p))) × EuclideanSpace ℝ (Fin p) in
      𝓝 (d₀, β), |lossSum (z.1, z.2) - lossSum (d₀, z.2)| < ε := by
    intro β _
    have hdiff_cont : Continuous (fun z :
        ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p))) × EuclideanSpace ℝ (Fin p) ↦
        |lossSum (z.1, z.2) - lossSum (d₀, z.2)|) := by
      have h1 : Continuous (fun z :
          ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p))) × EuclideanSpace ℝ (Fin p) ↦
          lossSum (z.1, z.2)) := hlossSum_cont
      have h2 : Continuous (fun z :
          ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin p))) × EuclideanSpace ℝ (Fin p) ↦
          lossSum (d₀, z.2)) :=
        hlossSum_cont.comp (Continuous.prodMk continuous_const continuous_snd)
      exact (h1.sub h2).abs
    have h0 : |lossSum (d₀, β) - lossSum (d₀, β)| < ε := by simpa using hε_pos
    exact hdiff_cont.continuousAt.eventually (Iio_mem_nhds h0)
  have hunif := hK_comp.eventually_forall_of_forall_eventually
    (P := fun d β ↦ |lossSum (d, β) - lossSum (d₀, β)| < ε) hP
  filter_upwards [hβ_in_K, hunif] with d hdK hdunif
  have hsc₀ := strongConvexOn_rermObjectiveSubset S d₀.1 d₀.2 hΘ_conv hℓ_conv hr₀_conv hlam.le
    hη_lt.le
  have hquad := isMinOn_sub_ge_strongConvex hsc₀ (hmem d₀) (hmin d₀) (hmem d)
  have hopt_d : rermObjectiveSubset S ℓ r₀ lam η d.1 d.2 (βstar d) ≤
      rermObjectiveSubset S ℓ r₀ lam η d.1 d.2 β₀ := (hmin d) (hmem d₀)
  have hdiff_eq : ∀ β, rermObjectiveSubset S ℓ r₀ lam η d₀.1 d₀.2 β -
      rermObjectiveSubset S ℓ r₀ lam η d.1 d.2 β = lossSum (d₀, β) - lossSum (d, β) := by
    intro β
    simp only [rermObjectiveSubset_def, lossSum]
    ring
  have h1 : |lossSum (d, βstar d) - lossSum (d₀, βstar d)| < ε := hdunif (βstar d) hdK
  have h2 : |lossSum (d, β₀) - lossSum (d₀, β₀)| < ε := hdunif β₀ hβ₀_in_K
  have h_le : lam * η * ‖βstar d - β₀‖ ^ 2 < 2 * ε := by
    have ha : lossSum (d₀, βstar d) - lossSum (d, βstar d) < ε := by linarith [(abs_lt.mp h1).1]
    have hb : lossSum (d, β₀) - lossSum (d₀, β₀) < ε := by linarith [(abs_lt.mp h2).2]
    have hc := hdiff_eq (βstar d)
    have hd := hdiff_eq β₀
    linarith
  have hnorm_sq : ‖βstar d - β₀‖ ^ 2 < δ ^ 2 := by
    have h2ε : 2 * ε = lam * η * δ ^ 2 := by simp only [ε]; ring
    rw [h2ε] at h_le
    exact lt_of_mul_lt_mul_left h_le hlamη.le
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (βstar d - β₀)]

end Objectives

/-! ### 2. Deterministic Stability Lemmas -/

section Stability

/-- Regularizer-smoothing stability (`lem:beta_smooth_error`): if `r₀, r₁` satisfy
`|r₁ β - r₀ β| ≤ M` on `Θ`, then the corresponding R-ERM minimizers satisfy
`‖β̂(r₁) - β̂(r₀)‖ ≤ √(2 * (1 - η) / η * M)`. -/
theorem norm_rermMinimizerSubset_sub_le_of_sup_diff {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ r₁ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η M : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₁_conv : ConvexOn ℝ Set.univ r₁) (hr₁_nn : ∀ β, 0 ≤ r₁ β) (hr₁_cont : Continuous r₁)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hM : ∀ β ∈ Θ, |r₁ β - r₀ β| ≤ M) :
    ‖rermMinimizerSubset S Θ ℓ r₁ lam η y x - rermMinimizerSubset S Θ ℓ r₀ lam η y x‖ ≤
      Real.sqrt (2 * (1 - η) / η * M) := by
  let β₁ := rermMinimizerSubset S Θ ℓ r₁ lam η y x
  let β₀ := rermMinimizerSubset S Θ ℓ r₀ lam η y x
  have hβ₁ : β₁ ∈ Θ := rermMinimizerSubset_mem S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn
    hℓ_cont hr₁_conv hr₁_nn hr₁_cont hlam hη_pos hη_lt
  have hβ₀ : β₀ ∈ Θ := rermMinimizerSubset_mem S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn
    hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hmin₁ := rermMinimizerSubset_isMinOn S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
    hr₁_conv hr₁_nn hr₁_cont hlam hη_pos hη_lt
  have hmin₀ := rermMinimizerSubset_isMinOn S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
    hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hsc₁ := strongConvexOn_rermObjectiveSubset S y x hΘ_conv hℓ_conv hr₁_conv hlam.le hη_lt.le
  have hquad := isMinOn_sub_ge_strongConvex hsc₁ hβ₁ hmin₁ hβ₀
  have hopt₀ : rermObjectiveSubset S ℓ r₀ lam η y x β₀ ≤
      rermObjectiveSubset S ℓ r₀ lam η y x β₁ := hmin₀ hβ₁
  have hdiff_eq : ∀ β, rermObjectiveSubset S ℓ r₁ lam η y x β -
      rermObjectiveSubset S ℓ r₀ lam η y x β = lam * (1 - η) * (r₁ β - r₀ β) := by
    intro β
    simp only [rermObjectiveSubset_def]
    ring
  have hM₁ : |r₁ β₁ - r₀ β₁| ≤ M := hM β₁ hβ₁
  have hM₀ : |r₁ β₀ - r₀ β₀| ≤ M := hM β₀ hβ₀
  have hlam1η : 0 ≤ lam * (1 - η) := mul_nonneg hlam.le (sub_nonneg.mpr hη_lt.le)
  have hb₁ : rermObjectiveSubset S ℓ r₀ lam η y x β₁ - rermObjectiveSubset S ℓ r₁ lam η y x β₁ ≤
      lam * (1 - η) * M := by
    have : r₀ β₁ - r₁ β₁ ≤ M := by linarith [(abs_le.mp hM₁).1]
    have := mul_le_mul_of_nonneg_left this hlam1η
    linarith [hdiff_eq β₁]
  have hb₀ : rermObjectiveSubset S ℓ r₁ lam η y x β₀ - rermObjectiveSubset S ℓ r₀ lam η y x β₀ ≤
      lam * (1 - η) * M := by
    have : r₁ β₀ - r₀ β₀ ≤ M := (abs_le.mp hM₀).2
    have := mul_le_mul_of_nonneg_left this hlam1η
    linarith [hdiff_eq β₀]
  have hnorm_sq : ‖β₁ - β₀‖ ^ 2 ≤ 2 * (1 - η) / η * M := by
    have hlamη : 0 < lam * η := mul_pos hlam hη_pos
    rw [norm_sub_rev β₀ β₁] at hquad
    have hcomb : lam * η * ‖β₁ - β₀‖ ^ 2 ≤ 2 * (lam * (1 - η) * M) := by linarith
    have hmul : lam * η * ‖β₁ - β₀‖ ^ 2 ≤ lam * η * (2 * (1 - η) / η * M) := by
      have heq : lam * η * (2 * (1 - η) / η * M) = 2 * (lam * (1 - η) * M) := by
        field_simp [hη_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hlamη
  exact Real.le_sqrt_of_sq_le hnorm_sq

/-- Full-sample specialization of regularizer-smoothing stability. -/
theorem norm_rermMinimizer_sub_smooth_le {n p : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ r₁ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η M : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₁_conv : ConvexOn ℝ Set.univ r₁) (hr₁_nn : ∀ β, 0 ≤ r₁ β) (hr₁_cont : Continuous r₁)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hM : ∀ β ∈ Θ, |r₁ β - r₀ β| ≤ M) :
    ‖rermMinimizer Θ ℓ r₁ lam η y x - rermMinimizer Θ ℓ r₀ lam η y x‖ ≤
      Real.sqrt (2 * (1 - η) / η * M) := by
  simpa only [rermMinimizer_eq_subset] using
    norm_rermMinimizerSubset_sub_le_of_sup_diff Finset.univ y x hΘ_closed hΘ_conv hΘ_ne
      hℓ_conv hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hr₁_conv hr₁_nn hr₁_cont hlam hη_pos hη_lt hM

/-- Leave-one-out specialization of regularizer-smoothing stability. -/
theorem norm_rermMinimizerLeaveOne_sub_smooth_le {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ r₁ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η M : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₁_conv : ConvexOn ℝ Set.univ r₁) (hr₁_nn : ∀ β, 0 ≤ r₁ β) (hr₁_cont : Continuous r₁)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hM : ∀ β ∈ Θ, |r₁ β - r₀ β| ≤ M) :
    ‖rermMinimizerLeaveOne i Θ ℓ r₁ lam η y x - rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x‖ ≤
      Real.sqrt (2 * (1 - η) / η * M) := by
  simpa only [rermMinimizerLeaveOne_eq_subset] using
    norm_rermMinimizerSubset_sub_le_of_sup_diff (Finset.univ.erase i) y x hΘ_closed hΘ_conv
      hΘ_ne hℓ_conv hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hr₁_conv hr₁_nn hr₁_cont
      hlam hη_pos hη_lt hM

private lemma convexOn_sub_le_deriv_mul_sub {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (z₁ z₂ : ℝ) :
    f z₂ - f z₁ ≤ deriv f z₂ * (z₂ - z₁) := by
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · have hslope := hf_conv.slope_le_deriv (Set.mem_univ z₁) (Set.mem_univ z₂) hlt (hf_diff z₂)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hslope
    exact hslope
  · simp
  · have hslope := hf_conv.deriv_le_slope (Set.mem_univ z₂) (Set.mem_univ z₁) hgt (hf_diff z₂)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hslope
    linarith

private lemma div_le_div_min_one {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : x ≤ a / b) :
    x ≤ a / min b 1 :=
  hx.trans (div_le_div_of_nonneg_left ha (lt_min hb zero_lt_one) (min_le_left b 1))

/-- Leave-one-out stability (`lem:beta_lo_error`): for `i ∉ S` and convex loss differentiable in
the second argument at `y i`, without smoothing or differentiability of `r₀`,
`‖β̂(insert i S) - β̂(S)‖ ≤ |deriv (ℓ (y i)) ⟪x i, β̂(S)⟫_ℝ| * ‖x i‖ / (2 * lam * η)`. -/
theorem norm_rermMinimizerSubset_insert_sub_le {n p : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ S) {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hℓ_diff : Differentiable ℝ (ℓ (y i)))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    ‖rermMinimizerSubset (insert i S) Θ ℓ r₀ lam η y x -
        rermMinimizerSubset S Θ ℓ r₀ lam η y x‖ ≤
      |deriv (ℓ (y i)) ⟪x i, rermMinimizerSubset S Θ ℓ r₀ lam η y x⟫_ℝ| * ‖x i‖ /
        (2 * lam * η) := by
  let β₁ := rermMinimizerSubset (insert i S) Θ ℓ r₀ lam η y x
  let β₂ := rermMinimizerSubset S Θ ℓ r₀ lam η y x
  have hβ₁ : β₁ ∈ Θ := rermMinimizerSubset_mem (insert i S) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv
    hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hβ₂ : β₂ ∈ Θ := rermMinimizerSubset_mem S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv
    hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hmin₁ := rermMinimizerSubset_isMinOn (insert i S) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv
    hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hmin₂ := rermMinimizerSubset_isMinOn S y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv
    hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hsc₁ := strongConvexOn_rermObjectiveSubset (insert i S) y x hΘ_conv hℓ_conv hr₀_conv
    hlam.le hη_lt.le
  have hsc₂ := strongConvexOn_rermObjectiveSubset S y x hΘ_conv hℓ_conv hr₀_conv hlam.le hη_lt.le
  have hq₁ := isMinOn_sub_ge_strongConvex hsc₁ hβ₁ hmin₁ hβ₂
  have hq₂ := isMinOn_sub_ge_strongConvex hsc₂ hβ₂ hmin₂ hβ₁
  have hins : ∀ β, rermObjectiveSubset (insert i S) ℓ r₀ lam η y x β =
      ℓ (y i) ⟪x i, β⟫_ℝ + rermObjectiveSubset S ℓ r₀ lam η y x β := by
    intro β
    simp only [rermObjectiveSubset_def, Finset.sum_insert hi]
    ring
  rw [hins β₂, hins β₁, norm_sub_rev β₂ β₁] at hq₁
  have hsum : 2 * lam * η * ‖β₁ - β₂‖ ^ 2 ≤ ℓ (y i) ⟪x i, β₂⟫_ℝ - ℓ (y i) ⟪x i, β₁⟫_ℝ := by
    linarith
  have htan := convexOn_sub_le_deriv_mul_sub (hℓ_conv (y i)) hℓ_diff ⟪x i, β₁⟫_ℝ ⟪x i, β₂⟫_ℝ
  have hcs : deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ * (⟪x i, β₂⟫_ℝ - ⟪x i, β₁⟫_ℝ) ≤
      |deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ| * ‖x i‖ * ‖β₁ - β₂‖ := by
    calc
      deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ * (⟪x i, β₂⟫_ℝ - ⟪x i, β₁⟫_ℝ)
          ≤ |deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ * (⟪x i, β₂⟫_ℝ - ⟪x i, β₁⟫_ℝ)| := le_abs_self _
      _ = |deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ| * |⟪x i, β₂ - β₁⟫_ℝ| := by
        rw [abs_mul, inner_sub_right]
      _ ≤ |deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ| * (‖x i‖ * ‖β₂ - β₁‖) := by
        gcongr; exact abs_real_inner_le_norm (x i) (β₂ - β₁)
      _ = |deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ| * ‖x i‖ * ‖β₁ - β₂‖ := by
        rw [norm_sub_rev β₂ β₁]; ring
  have hmain : 2 * lam * η * ‖β₁ - β₂‖ ^ 2 ≤
      |deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ| * ‖x i‖ * ‖β₁ - β₂‖ := hsum.trans (htan.trans hcs)
  by_cases h0 : ‖β₁ - β₂‖ = 0
  · rw [h0]
    positivity
  · have hpos : 0 < ‖β₁ - β₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hlamη : 0 < 2 * lam * η := by positivity
    rw [le_div_iff₀ hlamη]
    have hmul : (‖β₁ - β₂‖ * (2 * lam * η)) * ‖β₁ - β₂‖ ≤
        (|deriv (ℓ (y i)) ⟪x i, β₂⟫_ℝ| * ‖x i‖) * ‖β₁ - β₂‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- Leave-one-out stability (`lem:beta_lo_error`) with denominator `min (2 * lam * η) 1`. -/
theorem norm_rermMinimizerSubset_insert_sub_le_min {n p : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ S) {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hℓ_diff : Differentiable ℝ (ℓ (y i)))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    ‖rermMinimizerSubset (insert i S) Θ ℓ r₀ lam η y x -
        rermMinimizerSubset S Θ ℓ r₀ lam η y x‖ ≤
      |deriv (ℓ (y i)) ⟪x i, rermMinimizerSubset S Θ ℓ r₀ lam η y x⟫_ℝ| * ‖x i‖ /
        min (2 * lam * η) 1 :=
  div_le_div_min_one (by positivity) (by positivity)
    (norm_rermMinimizerSubset_insert_sub_le S i hi y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn
      hℓ_cont hℓ_diff hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt)

/-- Specialization of `norm_rermMinimizerSubset_insert_sub_le` to `β̂ - β̂_{/i}`. -/
theorem norm_rermMinimizer_sub_leaveOne_le {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hℓ_diff : Differentiable ℝ (ℓ (y i)))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    ‖rermMinimizer Θ ℓ r₀ lam η y x - rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x‖ ≤
      |deriv (ℓ (y i)) ⟪x i, rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x⟫_ℝ| * ‖x i‖ /
        (2 * lam * η) := by
  have hins : insert i (Finset.univ.erase i) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ i)
  have h := norm_rermMinimizerSubset_insert_sub_le (Finset.univ.erase i) i
    (Finset.notMem_erase i Finset.univ) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
    hℓ_diff hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  simpa only [hins, rermMinimizer_eq_subset, rermMinimizerLeaveOne_eq_subset] using h

/-- Specialization of `norm_rermMinimizerSubset_insert_sub_le_min` to `β̂ - β̂_{/i}`. -/
theorem norm_rermMinimizer_sub_leaveOne_le_min {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hℓ_diff : Differentiable ℝ (ℓ (y i)))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    ‖rermMinimizer Θ ℓ r₀ lam η y x - rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x‖ ≤
      |deriv (ℓ (y i)) ⟪x i, rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x⟫_ℝ| * ‖x i‖ /
        min (2 * lam * η) 1 :=
  div_le_div_min_one (by positivity) (by positivity)
    (norm_rermMinimizer_sub_leaveOne_le i y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
      hℓ_diff hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt)

/-- Specialization of `norm_rermMinimizerSubset_insert_sub_le` to `β̂_{/i} - β̂_{/ij}`. -/
theorem norm_rermMinimizerLeaveOne_sub_leaveTwo_le {n p : ℕ} (i j : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hℓ_diff : Differentiable ℝ (ℓ (y j)))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    ‖rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x - rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x‖ ≤
      |deriv (ℓ (y j)) ⟪x j, rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x⟫_ℝ| * ‖x j‖ /
        (2 * lam * η) := by
  rcases eq_or_ne j i with rfl | hji
  · simp only [rermMinimizerLeaveOne_eq_subset, rermMinimizerLeaveTwo_eq_subset,
      Finset.erase_idem, sub_self, norm_zero]
    positivity
  · have hins : insert j ((Finset.univ.erase i).erase j) = Finset.univ.erase i :=
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have h := norm_rermMinimizerSubset_insert_sub_le ((Finset.univ.erase i).erase j) j
      (Finset.notMem_erase j _) y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont
      hℓ_diff hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
    simpa only [hins, rermMinimizerLeaveOne_eq_subset, rermMinimizerLeaveTwo_eq_subset] using h

/-- Specialization of `norm_rermMinimizerSubset_insert_sub_le_min` to `β̂_{/i} - β̂_{/ij}`. -/
theorem norm_rermMinimizerLeaveOne_sub_leaveTwo_le_min {n p : ℕ} (i j : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (y : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_cont : ∀ a, Continuous (ℓ a)) (hℓ_diff : Differentiable ℝ (ℓ (y j)))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    ‖rermMinimizerLeaveOne i Θ ℓ r₀ lam η y x - rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x‖ ≤
      |deriv (ℓ (y j)) ⟪x j, rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η y x⟫_ℝ| * ‖x j‖ /
        min (2 * lam * η) 1 :=
  div_le_div_min_one (by positivity) (by positivity)
    (norm_rermMinimizerLeaveOne_sub_leaveTwo_le i j y x hΘ_closed hΘ_conv hΘ_ne hℓ_conv hℓ_nn
      hℓ_cont hℓ_diff hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt)

end Stability

/-! ### 3. σ-Algebras, Risk Definitions, `V₁`/`V₂`, and Assumption Predicates -/

section SigmaAlgebras

/-- The $\sigma$-algebra generated by the subset of observations `{(Y j, X j) : j ∈ S}`. -/
@[instance_reducible]
def subsetSigmaAlg {Ω : Type*} {n p : ℕ} (S : Finset (Fin n)) (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (j : S) ↦ (Y j ω, X j ω)) inferInstance

/-- Definitional unfolding of `subsetSigmaAlg`. -/
theorem subsetSigmaAlg_def {Ω : Type*} {n p : ℕ} (S : Finset (Fin n)) (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    subsetSigmaAlg S Y X =
      MeasurableSpace.comap (fun ω (j : S) ↦ (Y j ω, X j ω)) inferInstance :=
  rfl

/-- The full-dataset $\sigma$-algebra generated by `{(Y j, X j) : j ∈ Finset.univ}`. -/
@[instance_reducible]
def dataSigmaAlg {Ω : Type*} {n p : ℕ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : MeasurableSpace Ω :=
  subsetSigmaAlg Finset.univ Y X

/-- Definitional unfolding of `dataSigmaAlg`. -/
theorem dataSigmaAlg_def {Ω : Type*} {n p : ℕ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    dataSigmaAlg Y X = subsetSigmaAlg Finset.univ Y X :=
  rfl

/-- The leave-one-out $\sigma$-algebra generated by `{(Y j, X j) : j ≠ i}`. -/
@[instance_reducible]
def leaveOneSigmaAlg {Ω : Type*} {n p : ℕ} (i : Fin n) (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : MeasurableSpace Ω :=
  subsetSigmaAlg (Finset.univ.erase i) Y X

/-- Definitional unfolding of `leaveOneSigmaAlg`. -/
theorem leaveOneSigmaAlg_def {Ω : Type*} {n p : ℕ} (i : Fin n) (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    leaveOneSigmaAlg i Y X = subsetSigmaAlg (Finset.univ.erase i) Y X :=
  rfl

/-- The leave-two-out $\sigma$-algebra generated by `{(Y k, X k) : k ≠ i, k ≠ j}`. -/
@[instance_reducible]
def leaveTwoSigmaAlg {Ω : Type*} {n p : ℕ} (i j : Fin n) (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : MeasurableSpace Ω :=
  subsetSigmaAlg ((Finset.univ.erase i).erase j) Y X

/-- Definitional unfolding of `leaveTwoSigmaAlg`. -/
theorem leaveTwoSigmaAlg_def {Ω : Type*} {n p : ℕ} (i j : Fin n) (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    leaveTwoSigmaAlg i j Y X = subsetSigmaAlg ((Finset.univ.erase i).erase j) Y X :=
  rfl

/-- If each observation `(Y j, X j)` for `j ∈ S` is measurable with respect to the ambient
$\sigma$-algebra, then `subsetSigmaAlg S Y X` is a sub-$\sigma$-algebra. -/
theorem subsetSigmaAlg_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {n p : ℕ} (S : Finset (Fin n))
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hY : ∀ j ∈ S, Measurable (Y j)) (hX : ∀ j ∈ S, Measurable (X j)) :
    subsetSigmaAlg S Y X ≤ mΩ := by
  rw [subsetSigmaAlg_def, ← measurable_iff_comap_le, measurable_pi_iff]
  intro j
  exact (hY j.1 j.2).prodMk (hX j.1 j.2)

/-- Monotonicity of `subsetSigmaAlg` under inclusion of index sets. -/
theorem subsetSigmaAlg_mono {Ω : Type*} {n p : ℕ} {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    subsetSigmaAlg S₁ Y X ≤ subsetSigmaAlg S₂ Y X := by
  let rest : ((j : S₂) → ℝ × EuclideanSpace ℝ (Fin p)) →
      ((j : S₁) → ℝ × EuclideanSpace ℝ (Fin p)) := fun z j ↦ z ⟨j.1, h j.2⟩
  have hrest : Measurable rest :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.1, h j.2⟩ : S₂)
  have heq : (fun ω (j : S₁) ↦ (Y j ω, X j ω)) =
      rest ∘ (fun ω (j : S₂) ↦ (Y j ω, X j ω)) := rfl
  rw [subsetSigmaAlg_def, subsetSigmaAlg_def]
  exact MeasurableSpace.comap_le_comap_of_eq_comp rest hrest heq

private lemma measurable_rermMinimizerSubset_restrict {n p : ℕ} (S : Finset (Fin n))
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ}
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Measurable (fun z : (j : S) → ℝ × EuclideanSpace ℝ (Fin p) ↦
      rermMinimizerSubset S Θ ℓ r₀ lam η
        (fun j ↦ if hj : j ∈ S then (z ⟨j, hj⟩).1 else 0)
        (fun j ↦ if hj : j ∈ S then (z ⟨j, hj⟩).2 else 0)) := by
  classical
  have : Nonempty ↥Θ := hΘ_ne.to_subtype
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq ↥Θ
  let yOf : ((j : S) → ℝ × EuclideanSpace ℝ (Fin p)) → Fin n → ℝ :=
    fun z j ↦ if hj : j ∈ S then (z ⟨j, hj⟩).1 else 0
  let xOf : ((j : S) → ℝ × EuclideanSpace ℝ (Fin p)) → Fin n → EuclideanSpace ℝ (Fin p) :=
    fun z j ↦ if hj : j ∈ S then (z ⟨j, hj⟩).2 else 0
  let obj : ((j : S) → ℝ × EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) → ℝ :=
    fun z β ↦ rermObjectiveSubset S ℓ r₀ lam η (yOf z) (xOf z) β
  have hobj_meas : ∀ β, Measurable (fun z ↦ obj z β) := fun β ↦ by
    have hsum : (fun z ↦ obj z β) = fun z ↦
        (∑ j ∈ S.attach, ℓ (z j).1 ⟪(z j).2, β⟫_ℝ) + lam * ((1 - η) * r₀ β + η * ‖β‖ ^ 2) := by
      ext z
      simp only [obj, rermObjectiveSubset_def, yOf, xOf]
      congr 1
      rw [← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    rw [hsum]
    refine (S.attach.measurable_sum fun j _ ↦ ?_).add_const _
    change Measurable ((Function.uncurry ℓ) ∘
      fun z : (k : S) → ℝ × EuclideanSpace ℝ (Fin p) ↦ ((z j).1, ⟪(z j).2, β⟫_ℝ))
    exact hℓ_meas.comp ((measurable_fst.comp (measurable_pi_apply j)).prodMk
      ((continuous_id.inner continuous_const).measurable.comp
        (measurable_snd.comp (measurable_pi_apply j))))
  let approx : ℕ → ((j : S) → ℝ × EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin p) × ℝ := fun N ↦
    Nat.rec (fun z ↦ ((seq 0).1, obj z (seq 0).1))
      (fun k prev z ↦
        if obj z (seq (k + 1)).1 < (prev z).2 then
          ((seq (k + 1)).1, obj z (seq (k + 1)).1)
        else prev z) N
  have happrox_meas : ∀ N, Measurable (approx N) := fun N ↦ by
    induction N with
    | zero => exact measurable_const.prodMk (hobj_meas (seq 0).1)
    | succ k ih =>
      exact Measurable.ite
        (measurableSet_lt (hobj_meas (seq (k + 1)).1) (measurable_snd.comp ih))
        (measurable_const.prodMk (hobj_meas (seq (k + 1)).1)) ih
  have happrox_spec : ∀ N z, (approx N z).1 ∈ Θ ∧ (approx N z).2 = obj z (approx N z).1 ∧
      ∀ m ≤ N, (approx N z).2 ≤ obj z (seq m).1 := fun N ↦ by
    induction N with
    | zero => exact fun z ↦ ⟨(seq 0).2, rfl, fun m hm ↦ by rw [Nat.le_zero.mp hm]; exact le_rfl⟩
    | succ k ih =>
      intro z
      dsimp only [approx]
      split_ifs with hlt
      · refine ⟨(seq (k + 1)).2, rfl, fun m hm ↦ ?_⟩
        rcases Nat.of_le_succ hm with hmk | rfl
        · exact hlt.le.trans ((ih z).2.2 m hmk)
        · exact le_rfl
      · refine ⟨(ih z).1, (ih z).2.1, fun m hm ↦ ?_⟩
        rcases Nat.of_le_succ hm with hmk | rfl
        · exact (ih z).2.2 m hmk
        · exact not_lt.mp hlt
  refine measurable_of_tendsto_metrizable (fun N ↦ measurable_fst.comp (happrox_meas N))
    (tendsto_pi_nhds.mpr fun z ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  let β₀ := rermMinimizerSubset S Θ ℓ r₀ lam η (yOf z) (xOf z)
  have hβ_mem : β₀ ∈ Θ := rermMinimizerSubset_mem S (yOf z) (xOf z) hΘ_closed hΘ_conv hΘ_ne
    hℓ_conv hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hβ_min : IsMinOn (obj z) Θ β₀ := rermMinimizerSubset_isMinOn S (yOf z) (xOf z) hΘ_closed
    hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hsc := strongConvexOn_rermObjectiveSubset S (yOf z) (xOf z) hΘ_conv hℓ_conv hr₀_conv
    hlam.le hη_lt.le
  have hcont_z := continuous_rermObjectiveSubset S lam η (yOf z) (xOf z) hℓ_cont hr₀_cont
  have hlamη : 0 < lam * η := mul_pos hlam hη_pos
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_z.continuousAt
    (lam * η * ε ^ 2) (by positivity)
  obtain ⟨k₀, hk₀⟩ := Metric.denseRange_iff.mp hseq ⟨β₀, hβ_mem⟩ δ hδ
  have hk₀_dist : dist (seq k₀).1 β₀ < δ := by rwa [Subtype.dist_eq, dist_comm] at hk₀
  have hk₀_val : obj z (seq k₀).1 - obj z β₀ < lam * η * ε ^ 2 := by
    have h := hδ_lt hk₀_dist
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans_lt h
  refine ⟨k₀, fun N hN ↦ ?_⟩
  have hquad := isMinOn_sub_ge_strongConvex hsc hβ_mem hβ_min (happrox_spec N z).1
  have hle_k₀ : obj z (approx N z).1 ≤ obj z (seq k₀).1 := by
    rw [← (happrox_spec N z).2.1]
    exact (happrox_spec N z).2.2 k₀ hN
  have hcomb : lam * η * ‖(approx N z).1 - β₀‖ ^ 2 < lam * η * ε ^ 2 := by linarith
  have hnorm_sq : ‖(approx N z).1 - β₀‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hcomb hlamη.le
  change dist (approx N z).1 β₀ < ε
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((approx N z).1 - β₀)]

/-- The subset R-ERM minimizer is measurable with respect to `subsetSigmaAlg S Y X`. -/
theorem measurable_rermMinimizerSubset_subsetSigmaAlg {Ω : Type*} {n p : ℕ}
    (S : Finset (Fin n)) {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Measurable[subsetSigmaAlg S Y X]
      (fun ω ↦ rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)) := by
  have hmeas_rest := measurable_rermMinimizerSubset_restrict S hΘ_closed hΘ_conv hΘ_ne hℓ_conv
    hℓ_nn hℓ_meas hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt
  have hmeas_map : Measurable[subsetSigmaAlg S Y X] (fun ω (j : S) ↦ (Y j ω, X j ω)) :=
    comap_measurable _
  have hcomp := hmeas_rest.comp hmeas_map
  have heq : (fun ω ↦ rermMinimizerSubset S Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)) =
      (fun z : (j : S) → ℝ × EuclideanSpace ℝ (Fin p) ↦
        rermMinimizerSubset S Θ ℓ r₀ lam η
          (fun j ↦ if hj : j ∈ S then (z ⟨j, hj⟩).1 else 0)
          (fun j ↦ if hj : j ∈ S then (z ⟨j, hj⟩).2 else 0)) ∘
        (fun ω (j : S) ↦ (Y j ω, X j ω)) := by
    funext ω
    dsimp only [Function.comp_def]
    exact rermMinimizerSubset_congr_on S Θ ℓ r₀ lam η fun j hj ↦ by simp [hj]
  rw [heq]
  exact hcomp

/-- The full-sample R-ERM minimizer is measurable with respect to `dataSigmaAlg Y X`. -/
theorem measurable_rermMinimizer_dataSigmaAlg {Ω : Type*} {n p : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Measurable[dataSigmaAlg Y X]
      (fun ω ↦ rermMinimizer Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)) := by
  rw [dataSigmaAlg_def]
  simp_rw [rermMinimizer_eq_subset]
  exact measurable_rermMinimizerSubset_subsetSigmaAlg Finset.univ Y X hΘ_closed hΘ_conv hΘ_ne
    hℓ_conv hℓ_nn hℓ_meas hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- The leave-one-out R-ERM minimizer is measurable with respect to `leaveOneSigmaAlg i Y X`. -/
theorem measurable_rermMinimizerLeaveOne_leaveOneSigmaAlg {Ω : Type*} {n p : ℕ} (i : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Measurable[leaveOneSigmaAlg i Y X]
      (fun ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)) := by
  rw [leaveOneSigmaAlg_def]
  simp_rw [rermMinimizerLeaveOne_eq_subset]
  exact measurable_rermMinimizerSubset_subsetSigmaAlg (Finset.univ.erase i) Y X hΘ_closed hΘ_conv
    hΘ_ne hℓ_conv hℓ_nn hℓ_meas hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

/-- The leave-two-out R-ERM minimizer is measurable with respect to `leaveTwoSigmaAlg i j Y X`. -/
theorem measurable_rermMinimizerLeaveTwo_leaveTwoSigmaAlg {Ω : Type*} {n p : ℕ} (i j : Fin n)
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {lam η : ℝ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty)
    (hℓ_conv : ∀ a, ConvexOn ℝ Set.univ (ℓ a)) (hℓ_nn : ∀ a b, 0 ≤ ℓ a b)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_cont : ∀ a, Continuous (ℓ a))
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1) :
    Measurable[leaveTwoSigmaAlg i j Y X]
      (fun ω ↦ rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)) := by
  rw [leaveTwoSigmaAlg_def]
  simp_rw [rermMinimizerLeaveTwo_eq_subset]
  exact measurable_rermMinimizerSubset_subsetSigmaAlg ((Finset.univ.erase i).erase j) Y X hΘ_closed
    hΘ_conv hΘ_ne hℓ_conv hℓ_nn hℓ_meas hℓ_cont hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt

end SigmaAlgebras

section RiskAndAssumptions

/-- Leave-one-out cross-validation risk estimate
`(n : ℝ)⁻¹ * ∑ i : Fin n, φ (Y i ω) ⟪X i ω, betaLO i ω⟫_ℝ`. -/
noncomputable def leaveOneOutRisk {Ω : Type*} {n p : ℕ} (φ : ℝ → ℝ → ℝ)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaLO : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, φ (Y i ω) ⟪X i ω, betaLO i ω⟫_ℝ

/-- Definitional unfolding of `leaveOneOutRisk`. -/
theorem leaveOneOutRisk_def {Ω : Type*} {n p : ℕ} (φ : ℝ → ℝ → ℝ)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaLO : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    leaveOneOutRisk φ Y X betaLO ω =
      (n : ℝ)⁻¹ * ∑ i : Fin n, φ (Y i ω) ⟪X i ω, betaLO i ω⟫_ℝ :=
  rfl

/-- Out-of-sample prediction risk `P[fun ω' ↦ φ (Y₀ ω') ⟪X₀ ω', betaHat ω'⟫_ℝ | dataSigmaAlg Y X]`.
-/
noncomputable def outOfSampleRisk {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} (P : Measure Ω)
    (φ : ℝ → ℝ → ℝ) (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaHat : Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  P[fun ω' ↦ φ (Y₀ ω') ⟪X₀ ω', betaHat ω'⟫_ℝ | dataSigmaAlg Y X] ω

/-- Definitional unfolding of `outOfSampleRisk`. -/
theorem outOfSampleRisk_def {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} (P : Measure Ω)
    (φ : ℝ → ℝ → ℝ) (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaHat : Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    outOfSampleRisk P φ Y₀ X₀ Y X betaHat ω =
      P[fun ω' ↦ φ (Y₀ ω') ⟪X₀ ω', betaHat ω'⟫_ℝ | dataSigmaAlg Y X] ω :=
  rfl

/-- First cross-validation error term
`V₁ = LO - (n : ℝ)⁻¹ * ∑ i, 𝔼[φ (Y i) ⟪X i, betaLO i⟫ | leaveOneSigmaAlg i Y X]`. -/
noncomputable def cvTermV1 {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} (P : Measure Ω)
    (φ : ℝ → ℝ → ℝ) (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaLO : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  leaveOneOutRisk φ Y X betaLO ω -
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      P[fun ω' ↦ φ (Y i ω') ⟪X i ω', betaLO i ω'⟫_ℝ | leaveOneSigmaAlg i Y X] ω

/-- Definitional unfolding of `cvTermV1`. -/
theorem cvTermV1_def {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} (P : Measure Ω)
    (φ : ℝ → ℝ → ℝ) (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaLO : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    cvTermV1 P φ Y X betaLO ω =
      leaveOneOutRisk φ Y X betaLO ω -
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          P[fun ω' ↦ φ (Y i ω') ⟪X i ω', betaLO i ω'⟫_ℝ | leaveOneSigmaAlg i Y X] ω :=
  rfl

/-- Second cross-validation error term
`V₂ = (n : ℝ)⁻¹ * ∑ i, 𝔼[φ (Y i) ⟪X i, betaLO i⟫ | leaveOneSigmaAlg i Y X] - OO`. -/
noncomputable def cvTermV2 {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} (P : Measure Ω)
    (φ : ℝ → ℝ → ℝ) (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaHat : Ω → EuclideanSpace ℝ (Fin p))
    (betaLO : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
      P[fun ω' ↦ φ (Y i ω') ⟪X i ω', betaLO i ω'⟫_ℝ | leaveOneSigmaAlg i Y X] ω -
    outOfSampleRisk P φ Y₀ X₀ Y X betaHat ω

/-- Definitional unfolding of `cvTermV2`. -/
theorem cvTermV2_def {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} (P : Measure Ω)
    (φ : ℝ → ℝ → ℝ) (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaHat : Ω → EuclideanSpace ℝ (Fin p))
    (betaLO : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    cvTermV2 P φ Y₀ X₀ Y X betaHat betaLO ω =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          P[fun ω' ↦ φ (Y i ω') ⟪X i ω', betaLO i ω'⟫_ℝ | leaveOneSigmaAlg i Y X] ω -
        outOfSampleRisk P φ Y₀ X₀ Y X betaHat ω :=
  rfl

/-- Algebraic decomposition `LO - OO = V₁ + V₂`. -/
theorem leaveOneOutRisk_sub_outOfSampleRisk_eq {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (P : Measure Ω) (φ : ℝ → ℝ → ℝ) (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (betaHat : Ω → EuclideanSpace ℝ (Fin p))
    (betaLO : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    leaveOneOutRisk φ Y X betaLO ω - outOfSampleRisk P φ Y₀ X₀ Y X betaHat ω =
      cvTermV1 P φ Y X betaLO ω + cvTermV2 P φ Y₀ X₀ Y X betaHat betaLO ω := by
  rw [cvTermV1_def, cvTermV2_def]
  ring

/-- Quadratic splitting (`eq:v1+v2`): for square-integrable `V1, V2` with
`LO - OO =ᵐ[P] V1 + V2`,
`∫ ω, (LO ω - OO ω) ^ 2 ∂P ≤ 2 * ∫ ω, (V1 ω) ^ 2 ∂P + 2 * ∫ ω, (V2 ω) ^ 2 ∂P`. -/
theorem integral_lo_sub_oo_sq_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {LO OO V1 V2 : Ω → ℝ} (hV1 : MemLp V1 2 P) (hV2 : MemLp V2 2 P)
    (h_eq : (fun ω ↦ LO ω - OO ω) =ᵐ[P] (fun ω ↦ V1 ω + V2 ω)) :
    ∫ ω, (LO ω - OO ω) ^ 2 ∂P ≤ 2 * ∫ ω, (V1 ω) ^ 2 ∂P + 2 * ∫ ω, (V2 ω) ^ 2 ∂P := by
  have hsum_memLp : MemLp (fun ω ↦ V1 ω + V2 ω) 2 P := hV1.add hV2
  have h1_int : Integrable (fun ω ↦ (V1 ω) ^ 2) P := hV1.integrable_sq
  have h2_int : Integrable (fun ω ↦ (V2 ω) ^ 2) P := hV2.integrable_sq
  have hsum_int : Integrable (fun ω ↦ (V1 ω + V2 ω) ^ 2) P := hsum_memLp.integrable_sq
  have hrhs_int : Integrable (fun ω ↦ 2 * (V1 ω) ^ 2 + 2 * (V2 ω) ^ 2) P :=
    (h1_int.const_mul 2).add (h2_int.const_mul 2)
  have hcongr : ∫ ω, (LO ω - OO ω) ^ 2 ∂P = ∫ ω, (V1 ω + V2 ω) ^ 2 ∂P :=
    integral_congr_ae (h_eq.mono fun ω hω ↦ by
      dsimp only
      rw [show LO ω - OO ω = V1 ω + V2 ω from hω])
  have hpt : ∀ ω, (V1 ω + V2 ω) ^ 2 ≤ 2 * (V1 ω) ^ 2 + 2 * (V2 ω) ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (V1 ω - V2 ω)]
  have hmono : ∫ ω, (V1 ω + V2 ω) ^ 2 ∂P ≤ ∫ ω, (2 * (V1 ω) ^ 2 + 2 * (V2 ω) ^ 2) ∂P :=
    integral_mono hsum_int hrhs_int hpt
  rw [hcongr]
  calc
    ∫ ω, (V1 ω + V2 ω) ^ 2 ∂P ≤ ∫ ω, (2 * (V1 ω) ^ 2 + 2 * (V2 ω) ^ 2) ∂P := hmono
    _ = 2 * ∫ ω, (V1 ω) ^ 2 ∂P + 2 * ∫ ω, (V2 ω) ^ 2 ∂P := by
      rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
        integral_const_mul, integral_const_mul]

/-- Assumption A5 loss condition: `f : ℝ → ℝ → ℝ` is nonnegative, convex and `C¹` in its second
argument, and both `f` and `deriv (f y)` satisfy a polynomial growth bound of degree `s` with
positive constant `C`. -/
def IsPolyGrowthLoss (C : ℝ) (s : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  0 < C ∧
    (∀ y z : ℝ, 0 ≤ f y z) ∧
    (∀ y : ℝ, ConvexOn ℝ Set.univ (f y)) ∧
    (∀ y : ℝ, Differentiable ℝ (f y) ∧ Continuous (deriv (f y))) ∧
    (∀ y z : ℝ, |f y z| ≤ C * (1 + |y| ^ s + |z| ^ s) ∧
      |deriv (f y) z| ≤ C * (1 + |y| ^ s + |z| ^ s))

/-- Definitional unfolding of `IsPolyGrowthLoss`. -/
theorem isPolyGrowthLoss_def (C : ℝ) (s : ℕ) (f : ℝ → ℝ → ℝ) :
    IsPolyGrowthLoss C s f ↔
      0 < C ∧
        (∀ y z : ℝ, 0 ≤ f y z) ∧
        (∀ y : ℝ, ConvexOn ℝ Set.univ (f y)) ∧
        (∀ y : ℝ, Differentiable ℝ (f y) ∧ Continuous (deriv (f y))) ∧
        (∀ y z : ℝ, |f y z| ≤ C * (1 + |y| ^ s + |z| ^ s) ∧
          |deriv (f y) z| ≤ C * (1 + |y| ^ s + |z| ^ s)) :=
  Iff.rfl

/-- Characterization lemma for `IsPolyGrowthLoss`. -/
@[simp, grind =]
theorem isPolyGrowthLoss_iff (C : ℝ) (s : ℕ) (f : ℝ → ℝ → ℝ) :
    IsPolyGrowthLoss C s f ↔
      0 < C ∧
        (∀ y z : ℝ, 0 ≤ f y z) ∧
        (∀ y : ℝ, ConvexOn ℝ Set.univ (f y)) ∧
        (∀ y : ℝ, Differentiable ℝ (f y) ∧ Continuous (deriv (f y))) ∧
        (∀ y z : ℝ, |f y z| ≤ C * (1 + |y| ^ s + |z| ^ s) ∧
          |deriv (f y) z| ≤ C * (1 + |y| ^ s + |z| ^ s)) :=
  Iff.rfl

/-- Positivity of the polynomial-growth constant `C`. -/
theorem IsPolyGrowthLoss.pos {C : ℝ} {s : ℕ} {f : ℝ → ℝ → ℝ} (h : IsPolyGrowthLoss C s f) :
    0 < C := h.1

/-- Nonnegativity of a loss satisfying `IsPolyGrowthLoss`. -/
theorem IsPolyGrowthLoss.nonneg {C : ℝ} {s : ℕ} {f : ℝ → ℝ → ℝ} (h : IsPolyGrowthLoss C s f)
    (y z : ℝ) : 0 ≤ f y z := h.2.1 y z

/-- Convexity in the second argument for a loss satisfying `IsPolyGrowthLoss`. -/
theorem IsPolyGrowthLoss.convexOn {C : ℝ} {s : ℕ} {f : ℝ → ℝ → ℝ} (h : IsPolyGrowthLoss C s f)
    (y : ℝ) : ConvexOn ℝ Set.univ (f y) := h.2.2.1 y

/-- Differentiability in the second argument for a loss satisfying `IsPolyGrowthLoss`. -/
theorem IsPolyGrowthLoss.differentiable {C : ℝ} {s : ℕ} {f : ℝ → ℝ → ℝ}
    (h : IsPolyGrowthLoss C s f) (y : ℝ) : Differentiable ℝ (f y) :=
  (h.2.2.2.1 y).1

/-- Continuity of the second-argument derivative for a loss satisfying `IsPolyGrowthLoss`. -/
theorem IsPolyGrowthLoss.continuous_deriv {C : ℝ} {s : ℕ} {f : ℝ → ℝ → ℝ}
    (h : IsPolyGrowthLoss C s f) (y : ℝ) : Continuous (deriv (f y)) :=
  (h.2.2.2.1 y).2

/-- Polynomial growth bound on `|f y z|`. -/
theorem IsPolyGrowthLoss.abs_le {C : ℝ} {s : ℕ} {f : ℝ → ℝ → ℝ} (h : IsPolyGrowthLoss C s f)
    (y z : ℝ) : |f y z| ≤ C * (1 + |y| ^ s + |z| ^ s) :=
  (h.2.2.2.2 y z).1

/-- Polynomial growth bound on `|deriv (f y) z|`. -/
theorem IsPolyGrowthLoss.abs_deriv_le {C : ℝ} {s : ℕ} {f : ℝ → ℝ → ℝ}
    (h : IsPolyGrowthLoss C s f) (y z : ℝ) :
    |deriv (f y) z| ≤ C * (1 + |y| ^ s + |z| ^ s) :=
  (h.2.2.2.2 y z).2

/-- Assumption A5 moment condition: every `m`-th absolute moment of `Y` is integrable with
expectation bounded by `C_Y m`. -/
def HasBoundedMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (C_Y : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Integrable (fun ω ↦ |Y ω| ^ m) P ∧ ∫ ω, |Y ω| ^ m ∂P ≤ C_Y m

/-- Definitional unfolding of `HasBoundedMoments`. -/
theorem hasBoundedMoments_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (C_Y : ℕ → ℝ) :
    HasBoundedMoments P Y C_Y ↔
      ∀ m : ℕ, Integrable (fun ω ↦ |Y ω| ^ m) P ∧ ∫ ω, |Y ω| ^ m ∂P ≤ C_Y m :=
  Iff.rfl

/-- Characterization lemma for `HasBoundedMoments`. -/
@[simp, grind =]
theorem hasBoundedMoments_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (C_Y : ℕ → ℝ) :
    HasBoundedMoments P Y C_Y ↔
      ∀ m : ℕ, Integrable (fun ω ↦ |Y ω| ^ m) P ∧ ∫ ω, |Y ω| ^ m ∂P ≤ C_Y m :=
  Iff.rfl

/-- Integrability of `|Y| ^ m` under `HasBoundedMoments`. -/
theorem HasBoundedMoments.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {C_Y : ℕ → ℝ} (h : HasBoundedMoments P Y C_Y) (m : ℕ) :
    Integrable (fun ω ↦ |Y ω| ^ m) P :=
  (h m).1

/-- Moment bound `∫ ω, |Y ω| ^ m ∂P ≤ C_Y m` under `HasBoundedMoments`. -/
theorem HasBoundedMoments.integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {C_Y : ℕ → ℝ} (h : HasBoundedMoments P Y C_Y) (m : ℕ) :
    ∫ ω, |Y ω| ^ m ∂P ≤ C_Y m :=
  (h m).2

end RiskAndAssumptions

end Papers.arxiv_2402_08543
