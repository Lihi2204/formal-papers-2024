module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.DecoupledRobd

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Competitive Ratio Lower Bounds and Suboptimality of Naive Baselines

This module formalizes the competitive-ratio lower bounds for multi-agent smoothed online convex
optimization (SOCO), proves the scalar Goel–Lin–Wierman variational limit from first principles,
constructs a fixed-connected-graph heterogeneous counterexample clarifying the role of adaptive
graphs versus homogeneous curvature, and establishes the suboptimality of naive localized ROBD and
consensus-enforcing baselines from:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **Goel–Lin–Wierman variational problem**: `robdLambda_eq_sub_add_sqrt`, `glwSeqCost`,
  `IsGlwFeasible`, `glwMinVal`, `glwSeqCost_eq_add_sum_sq`, `glwWitnessSeq`,
  `isGlwFeasible_glwWitnessSeq`, `glwSeqCost_glwWitnessSeq`, `robdLambda_le_glwMinVal`,
  `glwMinVal_le_robdLambda_add`, `tendsto_glwMinVal`.
* **General dissimilarity costs and causal online algorithms**: `genTotalCost`, `genOptTotalCost`,
  `genTotalCost_eq_totalCost`, `genOptTotalCost_eq_optTotalCost`, `IsValidHittingCostSeq`,
  `IsCausalOnlineAlg`, `AdaptiveSocoInst`, `IsCausalGraphOnlineAlg`, `decoupledRobdOnlineAlg`,
  `isCausalOnlineAlg_decoupledRobdOnlineAlg`, `hasAsymptoticCR_decoupledRobdOnlineAlg`,
  `decoupledRobdGraphAlg`, `isCausalGraphOnlineAlg_decoupledRobdGraphAlg`,
  `hasAsymptoticCR_decoupledRobdGraphAlg`, `adaptiveSocoInst_k2_witness`.
* **Competitive ratio lower bounds and fixed-graph heterogeneous counterexample**:
  `crStar_le_of_homog_consensus_dissim`, `crStar_le_of_homog_fixed_graph`,
  `crStar_minMu_le_of_heterog_zero_dissim`, `crStar_minMu_le_of_adaptive_graph`,
  `fixed_graph_heterog_strictly_beats_crStar_minMu`.
* **Suboptimality of naive baselines**: `IsLocalizedRobdSeq`,
  `localized_robd_uncountable_omega_beta`, `consensus_alg_unbounded_cr`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Section `\ref{sec: main_results}`, Theorem `\ref{main_thm: lower_bound_2}` and Remark
  (`main.tex:229-242`), and Appendix `\ref{appendix_sec: lower_bounds}` (`main.tex:1872-1966`):
  `robdLambda_eq_sub_add_sqrt`, `glwSeqCost`, `IsGlwFeasible`, `glwMinVal`, `tendsto_glwMinVal`,
  `genTotalCost`, `genOptTotalCost`, `IsCausalOnlineAlg`, `AdaptiveSocoInst`,
  `IsCausalGraphOnlineAlg`, `crStar_le_of_homog_consensus_dissim`,
  `crStar_le_of_homog_fixed_graph`, `crStar_minMu_le_of_heterog_zero_dissim`,
  `crStar_minMu_le_of_adaptive_graph`.
* Appendix `\ref{section: naive}` (`main.tex:2019-2050`): `IsLocalizedRobdSeq`,
  `localized_robd_uncountable_omega_beta` (Corollary 1), `consensus_alg_unbounded_cr`
  (Corollary 2).

## Formalization Notes

* Theorem `\ref{main_thm: lower_bound_2}` (`main.tex:231-237`) states `CR_ALG ≥ CR_*` with
  `CR_* = 1 / 2 + 1 / 2 * √(1 + 4 / min_i μ_i)` for heterogeneous `μ_i` and `β > 0`. In Appendix
  `\ref{appendix_sec: lower_bounds}`, Theorem 1 (`main.tex:1874-1928`) proves `CR_ALG ≥ crStar μ`
  for homogeneous `μ_i = μ` under consensus-degenerate dissimilarity (`β > 0`), while Theorem 2
  (`main.tex:1930-1966`) sets `β = 0` for heterogeneous `μ_i`. In the adaptive-graph decentralized
  SOCO model where the adversary chooses `G_t` each round (including `G_t = ⊥`), the heterogeneous
  `β > 0` bound `crStar (minMu μ) ≤ cr` holds verbatim (`crStar_minMu_le_of_adaptive_graph`). By
  contrast, on a fixed connected graph with fixed `β > 0` (`N = 2, d = 1`, `G = ⊤`, `A = 1`,
  `β = 1`) and heterogeneous `μ = ![1, 2]`, spatial coupling increases the joint strong-convexity
  modulus of `roundHittingPlusDissim` to `μ_eff = (5 - √5) / 2 > 1 = minMu ![1, 2]`, so a causal
  centralized ROBD algorithm achieves competitive ratio `crStar μ_eff < crStar (minMu ![1, 2])`
  across all horizons (`fixed_graph_heterog_strictly_beats_crStar_minMu`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Goel–Lin–Wierman Scalar Variational Problem -/

section GlwVariational

/-- Algebraic equivalence `(-μ + √(μ ^ 2 + 4 * μ)) / 2 = robdLambda μ` for `0 < μ`. -/
theorem robdLambda_eq_sub_add_sqrt {μ : ℝ} (hμ : 0 < μ) :
    (-μ + Real.sqrt (μ ^ 2 + 4 * μ)) / 2 = robdLambda μ := by
  have hfac : μ ^ 2 + 4 * μ = μ ^ 2 * (1 + 4 / μ) := by field_simp [hμ.ne']
  rw [hfac, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le, robdLambda_def]
  set s : ℝ := Real.sqrt (1 + 4 / μ)
  have hs_sq : s ^ 2 = 1 + 4 / μ := Real.sq_sqrt (by positivity)
  rw [eq_div_iff (by positivity : (1 + s) ≠ 0)]
  nlinarith [hs_sq, mul_div_cancel₀ (4 : ℝ) hμ.ne']

/-- Scalar `n`-step quadratic hitting-plus-switching functional from the Goel–Lin–Wierman
lower-bound construction. -/
def glwSeqCost (μ : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.range n, (μ / 2) * (x (t + 1)) ^ 2) +
    ∑ t ∈ Finset.range (n + 1), (1 / 2) * (x (t + 1) - x t) ^ 2

/-- Definitional unfolding of `glwSeqCost`. -/
theorem glwSeqCost_def (μ : ℝ) (n : ℕ) (x : ℕ → ℝ) :
    glwSeqCost μ n x = (∑ t ∈ Finset.range n, (μ / 2) * (x (t + 1)) ^ 2) +
      ∑ t ∈ Finset.range (n + 1), (1 / 2) * (x (t + 1) - x t) ^ 2 := by rfl

/-- Monotone scalar trajectories anchored at `x 0 = 0` and `x (n + 1) = 1`. -/
def IsGlwFeasible (n : ℕ) (x : ℕ → ℝ) : Prop := x 0 = 0 ∧ x (n + 1) = 1 ∧ ∀ i ≤ n, x i ≤ x (i + 1)

/-- Definitional unfolding of `IsGlwFeasible`. -/
theorem isGlwFeasible_def (n : ℕ) (x : ℕ → ℝ) :
    IsGlwFeasible n x = (x 0 = 0 ∧ x (n + 1) = 1 ∧ ∀ i ≤ n, x i ≤ x (i + 1)) := by rfl

/-- Characterization of `IsGlwFeasible`. -/
@[simp, grind =]
theorem isGlwFeasible_iff {n : ℕ} {x : ℕ → ℝ} :
    IsGlwFeasible n x ↔ x 0 = 0 ∧ x (n + 1) = 1 ∧ ∀ i ≤ n, x i ≤ x (i + 1) := by rfl

/-- Doubled minimum scalar variational value `a_n = 2 * inf_{x feasible} glwSeqCost μ n x`. -/
def glwMinVal (μ : ℝ) (n : ℕ) : ℝ :=
  2 * sInf { glwSeqCost μ n x | (x : ℕ → ℝ) (_ : IsGlwFeasible n x) }

/-- Definitional unfolding of `glwMinVal`. -/
theorem glwMinVal_def (μ : ℝ) (n : ℕ) :
    glwMinVal μ n = 2 * sInf { glwSeqCost μ n x | (x : ℕ → ℝ) (_ : IsGlwFeasible n x) } := by rfl

private lemma add_robdLambda_mul_robdQ {μ : ℝ} (hμ : 0 < μ) :
    (μ + robdLambda μ) * robdQ μ = robdLambda μ := by
  rw [robdQ_def]; linear_combination -add_robdLambda_mul_robdLambda hμ

/-- Exact sum-of-squares completion for `glwSeqCost` on any boundary-anchored sequence satisfying
`x 0 = 0` and `x (n + 1) = 1`. -/
theorem glwSeqCost_eq_add_sum_sq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) {x : ℕ → ℝ}
    (hx0 : x 0 = 0) (hxn : x (n + 1) = 1) :
    glwSeqCost μ n x = robdLambda μ / 2 +
      (1 / (2 * robdQ μ)) * ∑ t ∈ Finset.range (n + 1), (x t - robdQ μ * x (t + 1)) ^ 2 := by
  set q := robdQ μ; set lam := robdLambda μ
  have hq : 0 < q := robdQ_pos hμ
  have hqlam : 1 - q = lam := by simp only [q, lam, robdQ_def]; ring
  have hmul : (μ + lam) * q = lam := add_robdLambda_mul_robdQ hμ
  have hstep : ∀ a b : ℝ, (1 / 2) * (b - a) ^ 2 - (1 / (2 * q)) * (a - q * b) ^ 2 =
      (lam / 2) * b ^ 2 - (lam / (2 * q)) * a ^ 2 := fun a b ↦ by
    rw [← hqlam]; field_simp [hq.ne']; ring
  have hinner : ∀ t : ℕ, (μ / 2) * (x (t + 1)) ^ 2 + ((1 / 2) * (x (t + 1) - x t) ^ 2 -
        (1 / (2 * q)) * (x t - q * x (t + 1)) ^ 2) =
      (lam / (2 * q)) * ((x (t + 1)) ^ 2 - (x t) ^ 2) := fun t ↦ by
    rw [hstep (x t) (x (t + 1))]; field_simp [hq.ne']; linear_combination (x (t + 1)) ^ 2 * hmul
  suffices hdiff : glwSeqCost μ n x -
      (1 / (2 * q)) * ∑ t ∈ Finset.range (n + 1), (x t - q * x (t + 1)) ^ 2 = lam / 2 by linarith
  rw [glwSeqCost_def, Finset.mul_sum, Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
  have hcomb : (∑ t ∈ Finset.range n, (μ / 2) * (x (t + 1)) ^ 2) +
      ((∑ t ∈ Finset.range n, (1 / 2) * (x (t + 1) - x t) ^ 2) +
        (1 / 2) * (x (n + 1) - x n) ^ 2) -
      ((∑ t ∈ Finset.range n, (1 / (2 * q)) * (x t - q * x (t + 1)) ^ 2) +
        (1 / (2 * q)) * (x n - q * x (n + 1)) ^ 2) =
      (∑ t ∈ Finset.range n, ((μ / 2) * (x (t + 1)) ^ 2 +
        ((1 / 2) * (x (t + 1) - x t) ^ 2 - (1 / (2 * q)) * (x t - q * x (t + 1)) ^ 2))) +
      ((1 / 2) * (x (n + 1) - x n) ^ 2 - (1 / (2 * q)) * (x n - q * x (n + 1)) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hcomb]; simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ (x t) ^ 2) n,
    hstep (x n) (x (n + 1)), hx0, hxn]; ring

/-- Explicit geometric feasible sequence `x_t = q(μ)^{n + 1 - t}` (`1 ≤ t ≤ n + 1`), `x_0 = 0`. -/
def glwWitnessSeq (μ : ℝ) (n : ℕ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else if t ≤ n + 1 then (robdQ μ) ^ (n + 1 - t) else 1

/-- Definitional unfolding of `glwWitnessSeq`. -/
theorem glwWitnessSeq_def (μ : ℝ) (n : ℕ) (t : ℕ) : glwWitnessSeq μ n t =
    if t = 0 then 0 else if t ≤ n + 1 then (robdQ μ) ^ (n + 1 - t) else 1 := by rfl

/-- Feasibility of `glwWitnessSeq μ n` when `0 < μ`. -/
theorem isGlwFeasible_glwWitnessSeq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    IsGlwFeasible n (glwWitnessSeq μ n) := by
  have hq0 : 0 ≤ robdQ μ := (robdQ_pos hμ).le; have hq1 : robdQ μ ≤ 1 := (robdQ_lt_one hμ).le
  refine ⟨by simp only [glwWitnessSeq_def, ↓reduceIte],
    by simp only [glwWitnessSeq_def, Nat.succ_ne_zero, ↓reduceIte, le_refl,
      Nat.sub_self, pow_zero], fun i hi ↦ ?_⟩
  by_cases hi0 : i = 0
  · subst hi0; rw [glwWitnessSeq_def, glwWitnessSeq_def]
    simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.le_add_left]; exact pow_nonneg hq0 _
  · have hi1 : i ≤ n + 1 := Nat.le_succ_of_le hi; have hi2 : i + 1 ≤ n + 1 := Nat.succ_le_succ hi
    have hsub : n + 1 - i = (n + 1 - (i + 1)) + 1 := by omega
    simp only [glwWitnessSeq_def, hi0, Nat.succ_ne_zero, hi1, hi2, ↓reduceIte, hsub]
    exact pow_le_pow_of_le_one hq0 hq1 (Nat.le_succ _)

/-- Exact cost evaluation of `glwWitnessSeq`: all interior squares vanish, leaving only the
`t = 0` boundary residual `(1 / 2) * (robdQ μ) ^ (2 * n + 1)`. -/
theorem glwSeqCost_glwWitnessSeq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    glwSeqCost μ n (glwWitnessSeq μ n) = robdLambda μ / 2 + (1 / 2) * (robdQ μ) ^ (2 * n + 1) := by
  have hfeas := isGlwFeasible_glwWitnessSeq hμ n
  rw [glwSeqCost_eq_add_sum_sq hμ n hfeas.1 hfeas.2.1]; have hq : 0 < robdQ μ := robdQ_pos hμ
  have hsum : (∑ t ∈ Finset.range (n + 1),
      (glwWitnessSeq μ n t - robdQ μ * glwWitnessSeq μ n (t + 1)) ^ 2) =
      (robdQ μ) ^ (2 * n + 2) := by
    rw [Finset.sum_eq_single 0]
    · simp only [glwWitnessSeq_def, ↓reduceIte, zero_add, one_ne_zero, Nat.le_add_left,
        Nat.add_sub_cancel_right]
      have hexp : (- (robdQ μ * (robdQ μ) ^ n)) ^ 2 = (robdQ μ) ^ (2 * n + 2) := by ring
      simpa only [zero_sub] using hexp
    · intro t ht ht0
      have htn : t ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      have ht1 : t ≤ n + 1 := Nat.le_succ_of_le htn
      have ht2 : t + 1 ≤ n + 1 := Nat.succ_le_succ htn
      have hsub : n + 1 - t = (n + 1 - (t + 1)) + 1 := by omega
      simp only [glwWitnessSeq_def, ht0, Nat.succ_ne_zero, ht1, ht2, ↓reduceIte, hsub, pow_succ']
      ring
    · intro h0; exact False.elim (h0 (Finset.mem_range.2 (Nat.succ_pos n)))
  have hpow : (robdQ μ) ^ (2 * n + 2) = robdQ μ * (robdQ μ) ^ (2 * n + 1) := by ring
  rw [hsum, hpow]; field_simp [hq.ne']

/-- Lower bound `robdLambda μ ≤ glwMinVal μ n` for every `n : ℕ`. -/
theorem robdLambda_le_glwMinVal {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : robdLambda μ ≤ glwMinVal μ n := by
  rw [glwMinVal_def]; have hq : 0 < robdQ μ := robdQ_pos hμ
  have hle : robdLambda μ / 2 ≤
      sInf { glwSeqCost μ n x | (x : ℕ → ℝ) (_ : IsGlwFeasible n x) } := by
    refine le_csInf ⟨_, glwWitnessSeq μ n, isGlwFeasible_glwWitnessSeq hμ n, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; rw [glwSeqCost_eq_add_sum_sq hμ n hx.1 hx.2.1]
    linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * robdQ μ))
      (Finset.sum_nonneg fun t (_ : t ∈ Finset.range (n + 1)) ↦
        sq_nonneg (x t - robdQ μ * x (t + 1)))]
  linarith

/-- Non-asymptotic upper bound `glwMinVal μ n ≤ robdLambda μ + (robdQ μ) ^ (2 * n + 1)`. -/
theorem glwMinVal_le_robdLambda_add {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    glwMinVal μ n ≤ robdLambda μ + (robdQ μ) ^ (2 * n + 1) := by
  rw [glwMinVal_def]
  have hbdd : BddBelow { glwSeqCost μ n x | (x : ℕ → ℝ) (_ : IsGlwFeasible n x) } := by
    refine ⟨0, ?_⟩; rintro _ ⟨x, _, rfl⟩; rw [glwSeqCost_def]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
  have hle := csInf_le hbdd ⟨glwWitnessSeq μ n, isGlwFeasible_glwWitnessSeq hμ n, rfl⟩
  rw [glwSeqCost_glwWitnessSeq hμ n] at hle; linarith

/-- Asymptotic limit `lim_{n → ∞} glwMinVal μ n = robdLambda μ` for `0 < μ`. -/
theorem tendsto_glwMinVal {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (glwMinVal μ) atTop (𝓝 (robdLambda μ)) := by
  have hq0 : 0 ≤ robdQ μ := (robdQ_pos hμ).le; have hq1 : robdQ μ < 1 := robdQ_lt_one hμ
  have hupper : Tendsto (fun n : ℕ ↦ robdLambda μ + (robdQ μ) ^ n) atTop (𝓝 (robdLambda μ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (robdLambda_le_glwMinVal hμ) fun n ↦ ?_
  linarith [glwMinVal_le_robdLambda_add hμ n,
    pow_le_pow_of_le_one hq0 hq1.le (by omega : n ≤ 2 * n + 1)]

end GlwVariational

/-! ### 2. General Dissimilarity Costs and Causal Online Algorithms -/

section CausalOnlineAlgorithms

/-- Cumulative horizon-`T` cost under general per-round spatial dissimilarity functions
`s : Fin T → (Fin N → ℝ^d) → ℝ` weighted by `β / 2`. -/
def genTotalCost {T N d : ℕ} (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t : Fin T, ((∑ i : Fin N, f t i (x t i)) + (β / 2) * s t (x t) +
    roundSwitchingCost (prevAction x x0 t) (x t))

/-- Definitional unfolding of `genTotalCost`. -/
theorem genTotalCost_def {T N d : ℕ} (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    genTotalCost f s β x0 x = ∑ t : Fin T, ((∑ i : Fin N, f t i (x t i)) + (β / 2) * s t (x t) +
      roundSwitchingCost (prevAction x x0 t) (x t)) := by rfl

/-- Hindsight optimal cumulative cost under general spatial dissimilarity functions `s`. -/
def genOptTotalCost {T N d : ℕ} (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ := sInf (Set.range (genTotalCost f s β x0))

/-- Definitional unfolding of `genOptTotalCost`. -/
theorem genOptTotalCost_def {T N d : ℕ} (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) (β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    genOptTotalCost f s β x0 = sInf (Set.range (genTotalCost f s β x0)) := by rfl

private lemma genTotalCost_nonneg {T N d : ℕ}
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t i y, 0 ≤ f t i y)
    {s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hs : ∀ t x, 0 ≤ s t x)
    {β : ℝ} (hβ : 0 ≤ β) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ genTotalCost f s β x0 x :=
  Finset.sum_nonneg fun t _ ↦ add_nonneg
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ hf t i (x t i))
      (mul_nonneg (div_nonneg hβ (by norm_num)) (hs t (x t))))
    (roundSwitchingCost_nonneg (prevAction x x0 t) (x t))

private lemma genOptTotalCost_nonneg {T N d : ℕ}
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t i y, 0 ≤ f t i y)
    {s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hs : ∀ t x, 0 ≤ s t x)
    {β : ℝ} (hβ : 0 ≤ β) (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ genOptTotalCost f s β x0 :=
  le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 (genTotalCost_nonneg hf hs hβ x0))

private lemma genOptTotalCost_le {T N d : ℕ}
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t i y, 0 ≤ f t i y)
    {s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hs : ∀ t x, 0 ≤ s t x)
    {β : ℝ} (hβ : 0 ≤ β) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    genOptTotalCost f s β x0 ≤ genTotalCost f s β x0 x :=
  csInf_le ⟨0, Set.forall_mem_range.2 (genTotalCost_nonneg hf hs hβ x0)⟩ (Set.mem_range_self x)

/-- Exact specialization of `genTotalCost` to `totalCost` whenever `(β / 2) * s t x` agrees with
`roundDissimCost (A t) (src t) (tgt t) β x`. -/
theorem genTotalCost_eq_totalCost {T N d : ℕ} {r : Fin T → ℕ} {E : Fin T → Type*}
    [∀ t, Fintype (E t)] (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ) (src tgt : ∀ t : Fin T, E t → Fin N)
    (β : ℝ) (hs : ∀ t x, (β / 2) * s t x = roundDissimCost (A t) (src t) (tgt t) β x)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    genTotalCost f s β x0 x = totalCost f A src tgt β x0 x := by
  simp only [genTotalCost_def, totalCost_def, roundHittingPlusDissim_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hs t (x t)]

/-- Exact specialization of `genOptTotalCost` to `optTotalCost`. -/
theorem genOptTotalCost_eq_optTotalCost {T N d : ℕ} {r : Fin T → ℕ} {E : Fin T → Type*}
    [∀ t, Fintype (E t)] (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ) (src tgt : ∀ t : Fin T, E t → Fin N)
    (β : ℝ) (hs : ∀ t x, (β / 2) * s t x = roundDissimCost (A t) (src t) (tgt t) β x)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    genOptTotalCost f s β x0 = optTotalCost f A src tgt β x0 := by
  rw [genOptTotalCost_def, optTotalCost_def]; congr 1; ext v; simp only [Set.mem_range]
  exact exists_congr fun x ↦ by rw [genTotalCost_eq_totalCost f s A src tgt β hs x0 x]

/-- Valid `T`-round hitting-cost sequence in which each agent `i`'s hitting cost `f t i` is
`(μ i)`-strongly convex on `ℝ^d` and nonnegative. -/
def IsValidHittingCostSeq {T N d : ℕ} (μ : Fin N → ℝ)
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) ∧ ∀ t i y, 0 ≤ f t i y

/-- Definitional unfolding of `IsValidHittingCostSeq`. -/
theorem isValidHittingCostSeq_def {T N d : ℕ} (μ : Fin N → ℝ)
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsValidHittingCostSeq μ f =
      ((∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) ∧ ∀ t i y, 0 ≤ f t i y) := by rfl

/-- Characterization of `IsValidHittingCostSeq`. -/
@[simp, grind =]
theorem isValidHittingCostSeq_iff {T N d : ℕ} {μ : Fin N → ℝ}
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsValidHittingCostSeq μ f ↔
      (∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) ∧ ∀ t i y, 0 ≤ f t i y := by rfl

/-- Causality of an online trajectory map on hitting-cost sequences: round-`t` actions depend only
on hitting costs revealed at rounds `s` with `s.val ≤ t.val`. -/
def IsCausalOnlineAlg {N d : ℕ}
    (alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ⦃T : ℕ⦄ ⦃f₁ f₂ : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ⦄ ⦃t : Fin T⦄,
    (∀ s : Fin T, s.val ≤ t.val → f₁ s = f₂ s) → alg T f₁ t = alg T f₂ t

/-- Definitional unfolding of `IsCausalOnlineAlg`. -/
theorem isCausalOnlineAlg_def {N d : ℕ}
    (alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCausalOnlineAlg alg =
      (∀ ⦃T : ℕ⦄ ⦃f₁ f₂ : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ⦄ ⦃t : Fin T⦄,
        (∀ s : Fin T, s.val ≤ t.val → f₁ s = f₂ s) → alg T f₁ t = alg T f₂ t) := by rfl

/-- Characterization of `IsCausalOnlineAlg`. -/
@[simp, grind =]
theorem isCausalOnlineAlg_iff {N d : ℕ}
    {alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsCausalOnlineAlg alg ↔
      ∀ ⦃T : ℕ⦄ ⦃f₁ f₂ : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ⦄ ⦃t : Fin T⦄,
        (∀ s : Fin T, s.val ≤ t.val → f₁ s = f₂ s) → alg T f₁ t = alg T f₂ t := by rfl

/-- Valid `T`-round adaptive-graph decentralized SOCO instance with per-agent strong-convexity
parameters `μ`, singular-value bounds `m, l`, time-varying graphs `G t`, orientations `(src t,
tgt t)`, and edge dissimilarity matrices `A t`. -/
structure AdaptiveSocoInst {N : ℕ} (μ : Fin N → ℝ) (m l : ℝ) (d T : ℕ) where
  /-- Per-round per-agent hitting costs `f t i : ℝ^d → ℝ`. -/
  f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Time-varying communication graph `G t` at round `t`. -/
  G : Fin T → SimpleGraph (Fin N)
  /-- Number of edges of `G t` at round `t`. -/
  numEdges : Fin T → ℕ
  /-- Row dimension `r_t` of edge dissimilarity matrices at round `t`. -/
  rowDim : Fin T → ℕ
  /-- Edge dissimilarity matrices `A t e` at round `t`. -/
  A : ∀ t : Fin T, Fin (numEdges t) → Matrix (Fin (rowDim t)) (Fin d) ℝ
  /-- Edge source endpoints at round `t`. -/
  src : ∀ t : Fin T, Fin (numEdges t) → Fin N
  /-- Edge target endpoints at round `t`. -/
  tgt : ∀ t : Fin T, Fin (numEdges t) → Fin N
  /-- Each `f t i` is `(μ i)`-strongly convex on `ℝ^d`. -/
  strongConvex : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)
  /-- Each `f t i` is nonnegative on `ℝ^d`. -/
  nonneg : ∀ t i y, 0 ≤ f t i y
  /-- `(src t, tgt t)` is a valid orientation of `G t`. -/
  orientation : ∀ t, (G t).IsGraphOrientation (src t) (tgt t)
  /-- Every edge matrix `A t e` satisfies `IsDissimilarityMatrix m l`. -/
  dissim : ∀ t e, IsDissimilarityMatrix m l (A t e)

/-- Causality of an online algorithm over `AdaptiveSocoInst`: round-`t` actions depend only on the
hitting costs, graphs, orientations, and dissimilarity matrices revealed up to round `t`. -/
def IsCausalGraphOnlineAlg {N d : ℕ} {μ : Fin N → ℝ} {m l : ℝ}
    (alg : ∀ T : ℕ, AdaptiveSocoInst μ m l d T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∀ ⦃T : ℕ⦄ ⦃inst₁ inst₂ : AdaptiveSocoInst μ m l d T⦄ ⦃t : Fin T⦄,
    (∀ s : Fin T, s.val ≤ t.val → inst₁.f s = inst₂.f s ∧ inst₁.G s = inst₂.G s ∧
      inst₁.numEdges s = inst₂.numEdges s ∧ inst₁.rowDim s = inst₂.rowDim s ∧
      HEq (inst₁.A s) (inst₂.A s) ∧ HEq (inst₁.src s) (inst₂.src s) ∧
      HEq (inst₁.tgt s) (inst₂.tgt s)) → alg T inst₁ t = alg T inst₂ t

/-- Definitional unfolding of `IsCausalGraphOnlineAlg`. -/
theorem isCausalGraphOnlineAlg_def {N d : ℕ} {μ : Fin N → ℝ} {m l : ℝ}
    (alg : ∀ T : ℕ, AdaptiveSocoInst μ m l d T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCausalGraphOnlineAlg alg =
      (∀ ⦃T : ℕ⦄ ⦃inst₁ inst₂ : AdaptiveSocoInst μ m l d T⦄ ⦃t : Fin T⦄,
        (∀ s : Fin T, s.val ≤ t.val → inst₁.f s = inst₂.f s ∧ inst₁.G s = inst₂.G s ∧
          inst₁.numEdges s = inst₂.numEdges s ∧ inst₁.rowDim s = inst₂.rowDim s ∧
          HEq (inst₁.A s) (inst₂.A s) ∧ HEq (inst₁.src s) (inst₂.src s) ∧
          HEq (inst₁.tgt s) (inst₂.tgt s)) → alg T inst₁ t = alg T inst₂ t) := by rfl

/-- Characterization of `IsCausalGraphOnlineAlg`. -/
@[simp, grind =]
theorem isCausalGraphOnlineAlg_iff {N d : ℕ} {μ : Fin N → ℝ} {m l : ℝ}
    {alg : ∀ T : ℕ, AdaptiveSocoInst μ m l d T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsCausalGraphOnlineAlg alg ↔
      ∀ ⦃T : ℕ⦄ ⦃inst₁ inst₂ : AdaptiveSocoInst μ m l d T⦄ ⦃t : Fin T⦄,
        (∀ s : Fin T, s.val ≤ t.val → inst₁.f s = inst₂.f s ∧ inst₁.G s = inst₂.G s ∧
          inst₁.numEdges s = inst₂.numEdges s ∧ inst₁.rowDim s = inst₂.rowDim s ∧
          HEq (inst₁.A s) (inst₂.A s) ∧ HEq (inst₁.src s) (inst₂.src s) ∧
          HEq (inst₁.tgt s) (inst₂.tgt s)) → alg T inst₁ t = alg T inst₂ t := by rfl

private def causalRecSeq {T N d : ℕ} (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (step : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | k + 1 => if hk : k < T then step ⟨k, hk⟩ (causalRecSeq x0 step k) else 0

private def causalRecTraj {T N d : ℕ} (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (step : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d))
    (t : Fin T) : Fin N → EuclideanSpace ℝ (Fin d) :=
  causalRecSeq x0 step (t.val + 1)

private lemma causalRecTraj_eq_step {T N d : ℕ} (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (step : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d))
    (t : Fin T) :
    causalRecTraj x0 step t = step t (prevAction (causalRecTraj x0 step) x0 t) := by
  have hprev : prevAction (causalRecTraj x0 step) x0 t = causalRecSeq x0 step t.val := by
    by_cases ht0 : t.val = 0
    · simp only [prevAction_def, ht0, ↓reduceIte, causalRecSeq]
    · simp only [prevAction_def, ht0, ↓reduceIte, causalRecTraj]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
  rw [hprev]; dsimp only [causalRecTraj, causalRecSeq]; simp only [t.isLt, ↓reduceDIte, Fin.eta]

private lemma causalRecTraj_congr {T N d : ℕ} (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    {step₁ step₂ : Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d)}
    {t : Fin T} (h : ∀ s : Fin T, s.val ≤ t.val → step₁ s = step₂ s) :
    causalRecTraj x0 step₁ t = causalRecTraj x0 step₂ t := by
  suffices hseq : ∀ k ≤ t.val + 1, causalRecSeq x0 step₁ k = causalRecSeq x0 step₂ k from
    hseq (t.val + 1) le_rfl
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hkt : k ≤ t.val := Nat.lt_succ_iff.1 hk
    have hkT : k < T := Nat.lt_of_le_of_lt hkt t.isLt
    simp only [causalRecSeq, hkT, ↓reduceDIte, ih (Nat.le_of_succ_le hk), h ⟨k, hkT⟩ hkt]

private def robdRoundMinStep {N d r : ℕ} {E : Type*} [Fintype E]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (prev : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  if h : ∃ cur, IsMinOn (coupledF f lam β A src tgt prev) Set.univ cur then Classical.choose h
  else 0

private lemma robdRoundMinStep_isMinOn {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (prev : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt prev) Set.univ
      (robdRoundMinStep f (fun i ↦ robdLambda (μ i)) β A src tgt prev) := by
  have hsc := strongConvexOn_coupledF hf hβ (minMuPlusRobdLambda_le μ) A src tgt prev
  have hfd : FiniteDimensional ℝ (AgentSpace N d) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  obtain ⟨xStar, hxStar, _⟩ :=
    PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
      (minMuPlusRobdLambda_pos hμ) hsc
  have hex : ∃ cur, IsMinOn (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt prev)
      Set.univ cur := ⟨fun i ↦ xStar i, fun y _ ↦ hxStar (mem_univ (WithLp.toLp 2 y))⟩
  classical
  simp only [robdRoundMinStep, hex, ↓reduceDIte]; exact Classical.choose_spec hex

private lemma robdRoundMinStep_heq {N d e₁ e₂ r₁ r₂ : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    {A₁ : Fin e₁ → Matrix (Fin r₁) (Fin d) ℝ} {A₂ : Fin e₂ → Matrix (Fin r₂) (Fin d) ℝ}
    {src₁ tgt₁ : Fin e₁ → Fin N} {src₂ tgt₂ : Fin e₂ → Fin N}
    (he : e₁ = e₂) (hr : r₁ = r₂) (hA : HEq A₁ A₂) (hsrc : HEq src₁ src₂) (htgt : HEq tgt₁ tgt₂)
    (prev : Fin N → EuclideanSpace ℝ (Fin d)) :
    robdRoundMinStep f lam β A₁ src₁ tgt₁ prev = robdRoundMinStep f lam β A₂ src₂ tgt₂ prev := by
  subst he; subst hr; cases hA; cases hsrc; cases htgt; rfl

/-- Causal online algorithm implementing exact per-round decoupled ROBD on fixed-graph
sequences. -/
def decoupledRobdOnlineAlg {N d : ℕ} (μ : Fin N → ℝ) (β : ℝ)
    (r : ∀ T : ℕ, Fin T → ℕ) (E : ∀ T : ℕ, Fin T → Type*) [∀ T t, Fintype (E T t)]
    (A : ∀ (T : ℕ) (t : Fin T), E T t → Matrix (Fin (r T t)) (Fin d) ℝ)
    (src tgt : ∀ (T : ℕ) (t : Fin T), E T t → Fin N)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    Fin T → Fin N → EuclideanSpace ℝ (Fin d) :=
  causalRecTraj x0 fun t prev ↦
    robdRoundMinStep (f t) (fun i ↦ robdLambda (μ i)) β (A T t) (src T t) (tgt T t) prev

/-- `decoupledRobdOnlineAlg` is causal (`IsCausalOnlineAlg`). -/
theorem isCausalOnlineAlg_decoupledRobdOnlineAlg {N d : ℕ} (μ : Fin N → ℝ) (β : ℝ)
    (r : ∀ T : ℕ, Fin T → ℕ) (E : ∀ T : ℕ, Fin T → Type*) [∀ T t, Fintype (E T t)]
    (A : ∀ (T : ℕ) (t : Fin T), E T t → Matrix (Fin (r T t)) (Fin d) ℝ)
    (src tgt : ∀ (T : ℕ) (t : Fin T), E T t → Fin N)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCausalOnlineAlg (decoupledRobdOnlineAlg μ β r E A src tgt x0) :=
  fun _ _ _ _ h ↦ causalRecTraj_congr x0 fun s hs ↦ by rw [h s hs]

private lemma isDecoupledRobdSeq_decoupledRobdOnlineAlg {T N d : ℕ} [NeZero N] {μ : Fin N → ℝ}
    {β : ℝ} (hμ : ∀ i, 0 < μ i) (hβ : 0 ≤ β)
    (r : ∀ T : ℕ, Fin T → ℕ) (E : ∀ T : ℕ, Fin T → Type*) [∀ T t, Fintype (E T t)]
    (A : ∀ (T : ℕ) (t : Fin T), E T t → Matrix (Fin (r T t)) (Fin d) ℝ)
    (src tgt : ∀ (T : ℕ) (t : Fin T), E T t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) :
    IsDecoupledRobdSeq f μ β (A T) (src T) (tgt T) x0
      (decoupledRobdOnlineAlg μ β r E A src tgt x0 T f) := by
  rw [isDecoupledRobdSeq_iff]; intro t; dsimp only [decoupledRobdOnlineAlg]
  rw [causalRecTraj_eq_step]; exact robdRoundMinStep_isMinOn hμ (hf t) hβ (A T t) (src T t) _ _

/-- `decoupledRobdOnlineAlg` achieves asymptotic competitive ratio `crStar (minMu μ)` over all
valid `(μ i)`-strongly convex nonnegative hitting-cost sequences. -/
theorem hasAsymptoticCR_decoupledRobdOnlineAlg {N d : ℕ} [NeZero N] {μ : Fin N → ℝ} {β : ℝ}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 ≤ β)
    (r : ∀ T : ℕ, Fin T → ℕ) (E : ∀ T : ℕ, Fin T → Type*) [∀ T t, Fintype (E T t)]
    (A : ∀ (T : ℕ) (t : Fin T), E T t → Matrix (Fin (r T t)) (Fin d) ℝ)
    (src tgt : ∀ (T : ℕ) (t : Fin T), E T t → Fin N) (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    HasAsymptoticCR
      (fun T (inst : { f // IsValidHittingCostSeq μ f }) ↦ totalCost inst.1 (A T) (src T)
        (tgt T) β x0 (decoupledRobdOnlineAlg μ β r E A src tgt x0 T inst.1))
      (fun T (inst : { f // IsValidHittingCostSeq μ f }) ↦
        optTotalCost inst.1 (A T) (src T) (tgt T) β x0) (crStar (minMu μ)) :=
  hasAsymptoticCR_decoupledRobd hμ hβ (fun _ inst ↦ inst.2.1) (fun _ inst ↦ inst.2.2)
    fun _ inst ↦ isDecoupledRobdSeq_decoupledRobdOnlineAlg hμ hβ r E A src tgt x0 inst.2.1

/-- Causal online algorithm implementing exact per-round decoupled ROBD on adaptive-graph SOCO
instances `AdaptiveSocoInst μ m l d T`. -/
def decoupledRobdGraphAlg {N d : ℕ} (μ : Fin N → ℝ) (m l β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) (T : ℕ) (inst : AdaptiveSocoInst μ m l d T) :
    Fin T → Fin N → EuclideanSpace ℝ (Fin d) :=
  causalRecTraj x0 fun t prev ↦ robdRoundMinStep (inst.f t) (fun i ↦ robdLambda (μ i)) β
    (inst.A t) (inst.src t) (inst.tgt t) prev

/-- `decoupledRobdGraphAlg` is causal (`IsCausalGraphOnlineAlg`). -/
theorem isCausalGraphOnlineAlg_decoupledRobdGraphAlg {N d : ℕ} (μ : Fin N → ℝ) (m l β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCausalGraphOnlineAlg (decoupledRobdGraphAlg μ m l β x0) := by
  intro T inst₁ inst₂ t hagree; refine causalRecTraj_congr x0 fun s hs ↦ ?_
  obtain ⟨hf, _, he, hr, hA, hsrc, htgt⟩ := hagree s hs
  funext prev; rw [hf]; exact robdRoundMinStep_heq _ _ _ he hr hA hsrc htgt prev

/-- `decoupledRobdGraphAlg` achieves asymptotic competitive ratio `crStar (minMu μ)` over all
adaptive-graph instances `AdaptiveSocoInst μ m l d T`. -/
theorem hasAsymptoticCR_decoupledRobdGraphAlg {N d : ℕ} [NeZero N] {μ : Fin N → ℝ}
    {m l β : ℝ} (hμ : ∀ i, 0 < μ i) (hβ : 0 ≤ β) (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    HasAsymptoticCR
      (fun T (inst : AdaptiveSocoInst μ m l d T) ↦
        totalCost inst.f inst.A inst.src inst.tgt β x0 (decoupledRobdGraphAlg μ m l β x0 T inst))
      (fun T (inst : AdaptiveSocoInst μ m l d T) ↦
        optTotalCost inst.f inst.A inst.src inst.tgt β x0) (crStar (minMu μ)) :=
  hasAsymptoticCR_decoupledRobd hμ hβ (fun _ inst ↦ inst.strongConvex) (fun _ inst ↦ inst.nonneg)
    fun _ inst ↦ isDecoupledRobdSeq_iff.2 fun t ↦ by
      dsimp only [decoupledRobdGraphAlg]; rw [causalRecTraj_eq_step]
      exact robdRoundMinStep_isMinOn hμ (inst.strongConvex t) hβ (inst.A t) (inst.src t) _ _

private lemma norm_affine_comb_sq_euclid {d : ℕ} (p q : EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right]; simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab; ring

private lemma strongConvexOn_quad_sub {d : ℕ} {μ c : ℝ} (hμc : μ ≤ c)
    (v : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ μ (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y - v‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have h1 : (a • x + b • y) - v = a • (x - v) + b • (y - v) := calc
    (a • x + b • y) - v = a • x + b • y - (a + b) • v := by rw [hab, one_smul]
    _ = a • (x - v) + b • (y - v) := by rw [add_smul]; module
  have h2 : x - y = (x - v) - (y - v) := by module
  rw [h1, norm_affine_comb_sq_euclid (x - v) (y - v) hab, ← h2]
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith : μ / 2 ≤ c / 2) (sq_nonneg ‖x - y‖))
    (mul_nonneg ha hb)]

/-- Non-degenerate connected `K₂` witness for `AdaptiveSocoInst` with heterogeneous curvatures
`μ = ![1, 4]` and `3 × 2` full-rank rectangular dissimilarity matrices. -/
theorem adaptiveSocoInst_k2_witness :
    ∃ inst : AdaptiveSocoInst ![1, 4] 1 4 2 2,
      (∀ t, inst.G t = ⊤) ∧ ∀ t, inst.numEdges t = 1 := by
  let μ : Fin 2 → ℝ := ![1, 4]
  refine ⟨{
    f := fun _ i y ↦ (μ i / 2) * ‖y‖ ^ 2, G := fun _ ↦ ⊤
    numEdges := fun _ ↦ 1, rowDim := fun _ ↦ 3
    A := fun _ _ ↦ Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]]
    src := fun _ _ ↦ 0, tgt := fun _ _ ↦ 1
    strongConvex := fun _ _ ↦ by simpa only [sub_zero] using strongConvexOn_quad_sub le_rfl 0
    nonneg := fun _ i _ ↦ by
      have hμ0 : 0 ≤ μ i := by fin_cases i <;> norm_num [μ]
      exact mul_nonneg (div_nonneg hμ0 (by norm_num)) (sq_nonneg _)
    orientation := fun _ ↦ SimpleGraph.isGraphOrientation_top_fin_two
    dissim := fun _ _ ↦ isDissimilarityMatrix_rect_witness
  }, fun _ ↦ rfl, fun _ ↦ rfl⟩

end CausalOnlineAlgorithms

/-! ### 3. Competitive Ratio Lower Bounds and Fixed-Graph Heterogeneous Counterexample -/

section LowerBoundTheorems

private def unitAxisVec (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if j = 0 then (1 : ℝ) else 0

private lemma norm_unitAxisVec (d : ℕ) [NeZero d] : ‖unitAxisVec d‖ = 1 := by
  have hsq : ‖unitAxisVec d‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (0 : Fin d)]
    · simp only [unitAxisVec, WithLp.ofLp_toLp, ↓reduceIte, Real.norm_eq_abs, abs_one, one_pow]
    · intro j _ hj; simp only [unitAxisVec, WithLp.ofLp_toLp, hj, ↓reduceIte, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  nlinarith [norm_nonneg (unitAxisVec d)]

private lemma norm_smul_sub_smul_unitAxisVec_sq (d : ℕ) [NeZero d] (a b : ℝ) :
    ‖a • unitAxisVec d - b • unitAxisVec d‖ ^ 2 = (a - b) ^ 2 := by
  rw [← sub_smul, norm_smul, norm_unitAxisVec, mul_one, Real.norm_eq_abs, sq_abs]

private lemma quad_add_switching_ge {d : ℕ} {μ' : ℝ} (hμ' : 0 < μ')
    (u v y : EuclideanSpace ℝ (Fin d)) :
    (μ' / (2 * (1 + μ'))) * ‖u - v‖ ^ 2 ≤ (μ' / 2) * ‖y - u‖ ^ 2 + (1 / 2) * ‖y - v‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ ‖y - u‖ + ‖y - v‖ := calc
    ‖u - v‖ = ‖(u - y) + (y - v)‖ := by congr 1; abel
    _ ≤ ‖u - y‖ + ‖y - v‖ := norm_add_le _ _
    _ = ‖y - u‖ + ‖y - v‖ := by rw [norm_sub_rev]
  have hsq_le : (μ' / (2 * (1 + μ'))) * ‖u - v‖ ^ 2 ≤
      (μ' / (2 * (1 + μ'))) * (‖y - u‖ + ‖y - v‖) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
  have halg : (μ' / 2) * ‖y - u‖ ^ 2 + (1 / 2) * ‖y - v‖ ^ 2 -
      (μ' / (2 * (1 + μ'))) * (‖y - u‖ + ‖y - v‖) ^ 2 =
      (μ' * ‖y - u‖ - ‖y - v‖) ^ 2 / (2 * (1 + μ')) := by
    have h1 : (1 + μ') ≠ 0 := by linarith
    field_simp [h1]; ring
  linarith [div_nonneg (sq_nonneg (μ' * ‖y - u‖ - ‖y - v‖)) (by positivity : 0 ≤ 2 * (1 + μ'))]

private lemma one_sub_two_mul_le_norm_sub_sq {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {r : ℝ} (hv : ‖v‖ ≤ r) : 1 - 2 * r ≤ ‖u - v‖ ^ 2 := by
  have htri : 1 ≤ ‖u - v‖ + r := by linarith [norm_le_norm_sub_add u v, hu]
  rcases le_or_gt r 1 with hr1 | hr1
  · have hsq : (1 - r) ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hexp : (1 - r) ^ 2 = 1 - 2 * r + r ^ 2 := by ring
    linarith [sq_nonneg r]
  · nlinarith [sq_nonneg ‖u - v‖]

private lemma crStar_le_of_asymptotic_family_bound {μ₀ cr W : ℝ} (hμ₀ : 0 < μ₀) (hW : 0 < W)
    {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hbound : ∀ μ' ≥ μ₀, ∀ n : ℕ,
      W * (μ' / (2 * (1 + μ'))) * (1 - 2 * Real.sqrt (2 * err (n + 1) / μ₀)) ≤
        max 0 cr * (W * glwSeqCost μ₀ n (glwWitnessSeq μ₀ n)) + err (n + 1)) : crStar μ₀ ≤ cr := by
  have herr_shift : Tendsto (fun n : ℕ ↦ err (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 herr
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * err (n + 1) / μ₀)) atTop (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (2 : ℝ)).mul herr_shift).div_const μ₀)
    simpa only [Function.comp_def, mul_zero, zero_div, Real.sqrt_zero] using hcomp
  have hq0 : 0 ≤ robdQ μ₀ := (robdQ_pos hμ₀).le; have hq1 : robdQ μ₀ < 1 := robdQ_lt_one hμ₀
  have hpow : Tendsto (fun n : ℕ ↦ (robdQ μ₀) ^ (2 * n + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ pow_nonneg hq0 _) (fun n ↦ pow_le_pow_of_le_one hq0 hq1.le (by omega))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have hglw : Tendsto (fun n : ℕ ↦ glwSeqCost μ₀ n (glwWitnessSeq μ₀ n)) atTop
      (𝓝 (robdLambda μ₀ / 2)) := by
    simp_rw [glwSeqCost_glwWitnessSeq hμ₀]
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  have hfor_mu' : ∀ μ' ≥ μ₀, μ' / (1 + μ') ≤ max 0 cr * robdLambda μ₀ := fun μ' hμ' ↦ by
    have hlhs := tendsto_const_nhds (x := W * (μ' / (2 * (1 + μ')))).mul
      (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds (x := (2 : ℝ)).mul hsqrt))
    have hrhs := (tendsto_const_nhds (x := max 0 cr).mul
      (tendsto_const_nhds (x := W).mul hglw)).add herr_shift
    have hlim := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall (hbound μ' hμ'))
    have hl : W * (μ' / (2 * (1 + μ'))) * (1 - 2 * 0) = (W / 2) * (μ' / (1 + μ')) := by
      rw [div_mul_div_comm]; ring
    have hr : max 0 cr * (W * (robdLambda μ₀ / 2)) + 0 = (W / 2) * (max 0 cr * robdLambda μ₀) := by
      ring
    rw [hl, hr] at hlim; exact le_of_mul_le_mul_left hlim (by positivity)
  have h1_le : 1 ≤ max 0 cr * robdLambda μ₀ := by
    set C := max 0 cr * robdLambda μ₀; by_contra! hC
    have h1C : 0 < 1 - C := sub_pos.2 hC; let μ' : ℝ := max μ₀ (1 / (1 - C))
    have hpos : 0 < 1 + μ' := by linarith [le_max_left μ₀ (1 / (1 - C))]
    linarith [(div_le_iff₀ hpos).1 (hfor_mu' μ' (le_max_left _ _)),
      (div_le_iff₀ h1C).1 (le_max_right μ₀ (1 / (1 - C)))]
  have hcr_max : crStar μ₀ ≤ max 0 cr := by
    rw [← one_div_robdLambda_eq_crStar hμ₀, div_le_iff₀ (robdLambda_pos hμ₀)]; exact h1_le
  rcases le_or_gt 0 cr with hcr0 | hcr_neg
  · rwa [max_eq_right hcr0] at hcr_max
  · exfalso; rw [max_eq_left hcr_neg.le] at hcr_max; linarith [crStar_pos hμ₀]

private lemma crStar_le_of_active_subset {N d : ℕ} [NeZero d] {μ : Fin N → ℝ}
    {μ₀ β cr : ℝ} (hμ : ∀ i, 0 < μ i) (hμ₀ : 0 < μ₀) (hβ : 0 ≤ β)
    (S : Finset (Fin N)) (hS_ne : S.Nonempty) (hS_mu : ∀ i ∈ S, μ i = μ₀)
    {s : ∀ T : ℕ, Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hs_nn : ∀ T t x, 0 ≤ s T t x)
    (hs_vanish : ∀ (T : ℕ) (t : Fin T) (c : ℝ),
      s T t (fun i ↦ if i ∈ S then c • unitAxisVec d else 0) = 0)
    {alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)} (hcausal : IsCausalOnlineAlg alg)
    (hcr : HasAsymptoticCR
      (fun T (inst : { f // IsValidHittingCostSeq μ f }) ↦
        genTotalCost inst.1 (s T) β 0 (alg T inst.1))
      (fun T (inst : { f // IsValidHittingCostSeq μ f }) ↦
        genOptTotalCost inst.1 (s T) β 0) cr) : crStar μ₀ ≤ cr := by
  rw [hasAsymptoticCR_iff] at hcr; obtain ⟨err, herr, herr_le⟩ := hcr
  refine crStar_le_of_asymptotic_family_bound hμ₀ (Nat.cast_pos.2 hS_ne.card_pos) herr
    fun μ' hμ' n ↦ ?_
  have hμ'_pos : 0 < μ' := hμ₀.trans_le hμ'
  let fA : Fin (n + 1) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun _ i y ↦ (μ i / 2) * ‖y‖ ^ 2
  have hfA : IsValidHittingCostSeq μ fA :=
    ⟨fun _ _ ↦ by simpa only [sub_zero] using strongConvexOn_quad_sub le_rfl 0,
      fun _ i _ ↦ mul_nonneg (div_nonneg (hμ i).le (by norm_num)) (sq_nonneg _)⟩
  let fB : Fin (n + 1) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun t i y ↦
    if t.val = n ∧ i ∈ S then (μ' / 2) * ‖y - unitAxisVec d‖ ^ 2 else (μ i / 2) * ‖y‖ ^ 2
  have hfB : IsValidHittingCostSeq μ fB := by
    refine ⟨fun t i ↦ ?_, fun t i y ↦ ?_⟩
    · by_cases hc : t.val = n ∧ i ∈ S
      · simp only [fB, hc, and_self, ↓reduceIte, hS_mu i hc.2]
        exact strongConvexOn_quad_sub hμ' _
      · simp only [fB, hc, ↓reduceIte]
        simpa only [sub_zero] using strongConvexOn_quad_sub le_rfl 0
    · by_cases hc : t.val = n ∧ i ∈ S
      · simp only [fB, hc, and_self, ↓reduceIte]; positivity
      · simp only [fB, hc, ↓reduceIte]
        exact mul_nonneg (div_nonneg (hμ i).le (by norm_num)) (sq_nonneg _)
  have hoptA : genOptTotalCost fA (s (n + 1)) β 0 = 0 := by
    refine le_antisymm ?_ (genOptTotalCost_nonneg hfA.2 (hs_nn (n + 1)) hβ 0)
    have h0 : genTotalCost fA (s (n + 1)) β 0 0 = 0 := by
      simp only [genTotalCost_def, fA, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hprev0 : prevAction (0 : Fin (n + 1) → Fin N → EuclideanSpace ℝ (Fin d)) 0 t = 0 := by
        simp only [prevAction_def, Pi.zero_apply, ite_self]
      have hs0 : s (n + 1) t 0 = 0 := by
        have hv := hs_vanish (n + 1) t 0
        have hfn : (fun i : Fin N ↦ if i ∈ S then (0 : ℝ) • unitAxisVec d else 0) = 0 := by
          funext i; simp only [zero_smul, ite_self, Pi.zero_apply]
        rwa [hfn] at hv
      rw [hprev0, roundSwitchingCost_self, hs0, mul_zero, add_zero]
    exact h0 ▸ genOptTotalCost_le hfA.2 (hs_nn (n + 1)) hβ 0 0
  have hcostA_le : genTotalCost fA (s (n + 1)) β 0 (alg (n + 1) fA) ≤ err (n + 1) := by
    simpa only [hoptA, mul_zero, zero_add] using herr_le (Nat.succ_pos n) ⟨fA, hfA⟩
  have hprev_norm : ∀ i ∈ S,
      ‖prevAction (alg (n + 1) fB) 0 (Fin.last n) i‖ ≤ Real.sqrt (2 * err (n + 1) / μ₀) :=
    fun i hiS ↦ by
      by_cases hn0 : n = 0
      · subst hn0; simp only [prevAction_def, Fin.val_last, ↓reduceIte, Pi.zero_apply, norm_zero]
        exact Real.sqrt_nonneg _
      · let k : Fin (n + 1) := ⟨n - 1, by omega⟩
        have hprev : prevAction (alg (n + 1) fB) 0 (Fin.last n) = alg (n + 1) fA k := by
          rw [prevAction_def]; simp only [Fin.val_last, hn0, ↓reduceIte]
          exact hcausal fun u hu ↦ by
            have hun : u.val ≠ n := by dsimp only [k] at hu; omega
            funext j y; simp only [fB, fA, hun, false_and, ↓reduceIte]
        rw [hprev]
        have hi_le : (μ₀ / 2) * ‖alg (n + 1) fA k i‖ ^ 2 ≤
            ∑ j : Fin N, fA k j (alg (n + 1) fA k j) :=
          (hS_mu i hiS) ▸ Finset.single_le_sum (fun j _ ↦ hfA.2 k j _) (Finset.mem_univ i)
        have hk_le := Finset.single_le_sum (f := fun t ↦
          (∑ j : Fin N, fA t j (alg (n + 1) fA t j)) + (β / 2) * s (n + 1) t (alg (n + 1) fA t) +
            roundSwitchingCost (prevAction (alg (n + 1) fA) 0 t) (alg (n + 1) fA t))
          (fun t _ ↦ add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ ↦ hfA.2 t j _)
            (mul_nonneg (div_nonneg hβ (by norm_num)) (hs_nn (n + 1) t _)))
            (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ k)
        rw [genTotalCost_def] at hcostA_le; refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hμ₀).2 ?_)
        linarith [roundSwitchingCost_nonneg (prevAction (alg (n + 1) fA) 0 k) (alg (n + 1) fA k),
          mul_nonneg (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 2))
            (hs_nn (n + 1) k (alg (n + 1) fA k))]
  have halgB_ge : (S.card : ℝ) * (μ' / (2 * (1 + μ'))) *
        (1 - 2 * Real.sqrt (2 * err (n + 1) / μ₀)) ≤
      genTotalCost fB (s (n + 1)) β 0 (alg (n + 1) fB) := by
    set xB := alg (n + 1) fB
    have hlast_le := Finset.single_le_sum (f := fun t ↦
      (∑ i : Fin N, fB t i (xB t i)) + (β / 2) * s (n + 1) t (xB t) +
        roundSwitchingCost (prevAction xB 0 t) (xB t))
      (fun t _ ↦ add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ ↦ hfB.2 t j _)
        (mul_nonneg (div_nonneg hβ (by norm_num)) (hs_nn (n + 1) t _)))
        (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ (Fin.last n))
    have hsum_S := Finset.sum_le_sum fun i (hiS : i ∈ S) ↦ show
        (μ' / (2 * (1 + μ'))) * (1 - 2 * Real.sqrt (2 * err (n + 1) / μ₀)) ≤
          fB (Fin.last n) i (xB (Fin.last n) i) +
            (1 / 2 : ℝ) * ‖xB (Fin.last n) i - prevAction xB 0 (Fin.last n) i‖ ^ 2 by
      have hfB_last : fB (Fin.last n) i (xB (Fin.last n) i) =
          (μ' / 2) * ‖xB (Fin.last n) i - unitAxisVec d‖ ^ 2 := by
        simp only [fB, Fin.val_last, hiS, and_self, ↓reduceIte]
      rw [hfB_last]
      have h1 := one_sub_two_mul_le_norm_sub_sq (norm_unitAxisVec d) (hprev_norm i hiS)
      have hpos_m : 0 ≤ μ' / (2 * (1 + μ')) := by positivity
      linarith [quad_add_switching_ge hμ'_pos (unitAxisVec d) (prevAction xB 0 (Fin.last n) i)
        (xB (Fin.last n) i), mul_le_mul_of_nonneg_left h1 hpos_m]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum_S
    have hsub_hit := Finset.sum_le_univ_sum_of_nonneg
      (f := fun i ↦ fB (Fin.last n) i (xB (Fin.last n) i)) (s := S)
      fun i ↦ hfB.2 (Fin.last n) i (xB (Fin.last n) i)
    have hsub_sw : (∑ i ∈ S,
          (1 / 2 : ℝ) * ‖xB (Fin.last n) i - prevAction xB 0 (Fin.last n) i‖ ^ 2) ≤
        roundSwitchingCost (prevAction xB 0 (Fin.last n)) (xB (Fin.last n)) := by
      rw [roundSwitchingCost_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    rw [genTotalCost_def]
    linarith [mul_nonneg (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 2))
      (hs_nn (n + 1) (Fin.last n) (xB (Fin.last n)))]
  let xStar : Fin (n + 1) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun t i ↦ if i ∈ S then glwWitnessSeq μ₀ n (t.val + 1) • unitAxisVec d else 0
  have hprev_star : ∀ t : Fin (n + 1), prevAction xStar 0 t =
      fun i ↦ if i ∈ S then glwWitnessSeq μ₀ n t.val • unitAxisVec d else 0 := fun t ↦ by
    by_cases ht0 : t.val = 0
    · funext i; simp only [prevAction_def, ht0, ↓reduceIte, Pi.zero_apply, glwWitnessSeq_def,
        zero_smul, ite_self]
    · funext i; simp only [prevAction_def, ht0, ↓reduceIte, xStar]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
  have hxStar_cost : genTotalCost fB (s (n + 1)) β 0 xStar =
      (S.card : ℝ) * glwSeqCost μ₀ n (glwWitnessSeq μ₀ n) := by
    rw [genTotalCost_def]
    have hround : ∀ t : Fin (n + 1),
        (∑ i : Fin N, fB t i (xStar t i)) + (β / 2) * s (n + 1) t (xStar t) +
          roundSwitchingCost (prevAction xStar 0 t) (xStar t) =
        ∑ i : Fin N, (fB t i (xStar t i) + (1 / 2 : ℝ) *
          ‖xStar t i - (if i ∈ S then glwWitnessSeq μ₀ n t.val • unitAxisVec d else 0)‖ ^ 2) :=
      fun t ↦ by
        rw [hs_vanish (n + 1) t (glwWitnessSeq μ₀ n (t.val + 1)), mul_zero, add_zero,
          hprev_star t, roundSwitchingCost_def, Finset.sum_add_distrib]
    simp_rw [hround]; rw [Finset.sum_comm]
    have hagent : ∀ i : Fin N,
        (∑ t : Fin (n + 1), (fB t i (xStar t i) + (1 / 2 : ℝ) *
          ‖xStar t i - (if i ∈ S then glwWitnessSeq μ₀ n t.val • unitAxisVec d else 0)‖ ^ 2)) =
        if i ∈ S then glwSeqCost μ₀ n (glwWitnessSeq μ₀ n) else 0 := fun i ↦ by
      by_cases hiS : i ∈ S
      · dsimp only [xStar]; simp only [hiS, ↓reduceIte, norm_smul_sub_smul_unitAxisVec_sq]
        have hhit_i : ∀ t : Fin (n + 1), fB t i (glwWitnessSeq μ₀ n (t.val + 1) • unitAxisVec d) =
            if t.val = n then 0 else (μ₀ / 2) * (glwWitnessSeq μ₀ n (t.val + 1)) ^ 2 := fun t ↦ by
          by_cases htn : t.val = n
          · have hw1 : glwWitnessSeq μ₀ n (n + 1) = 1 := (isGlwFeasible_glwWitnessSeq hμ₀ n).2.1
            simp only [fB, htn, hiS, and_self, ↓reduceIte, hw1, one_smul, sub_self, norm_zero,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          · have hnrm : ‖glwWitnessSeq μ₀ n (t.val + 1) • unitAxisVec d‖ ^ 2 =
                (glwWitnessSeq μ₀ n (t.val + 1)) ^ 2 := by
              simpa only [zero_smul, sub_zero] using
                norm_smul_sub_smul_unitAxisVec_sq d (glwWitnessSeq μ₀ n (t.val + 1)) 0
            simp only [fB, htn, hiS, false_and, ↓reduceIte, hS_mu i hiS, hnrm]
        simp_rw [hhit_i]
        rw [Fin.sum_univ_eq_sum_range
          (fun k ↦ (if k = n then 0 else (μ₀ / 2) * (glwWitnessSeq μ₀ n (k + 1)) ^ 2) +
            (1 / 2) * (glwWitnessSeq μ₀ n (k + 1) - glwWitnessSeq μ₀ n k) ^ 2) (n + 1),
          Finset.sum_add_distrib, Finset.sum_range_succ _ n, glwSeqCost_def]
        simp only [↓reduceIte, add_zero]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ n := Nat.ne_of_lt (Finset.mem_range.1 hk)
        simp only [hne, ↓reduceIte]
      · dsimp only [xStar, fB]
        simp only [hiS, and_false, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, add_zero, Finset.sum_const_zero]
    simp_rw [hagent]
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i ∈ S) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  have hoptB_le : genOptTotalCost fB (s (n + 1)) β 0 ≤
      (S.card : ℝ) * glwSeqCost μ₀ n (glwWitnessSeq μ₀ n) :=
    hxStar_cost ▸ genOptTotalCost_le hfB.2 (hs_nn (n + 1)) hβ 0 xStar
  have hoptB_nn : 0 ≤ genOptTotalCost fB (s (n + 1)) β 0 :=
    genOptTotalCost_nonneg hfB.2 (hs_nn (n + 1)) hβ 0
  linarith [herr_le (Nat.succ_pos n) ⟨fB, hfB⟩,
    mul_le_mul_of_nonneg_right (le_max_right 0 cr) hoptB_nn,
    mul_le_mul_of_nonneg_left hoptB_le (le_max_left 0 cr)]

/-- Competitive-ratio lower bound under homogeneous strong convexity `μ > 0` and arbitrary
nonnegative consensus-degenerate spatial dissimilarity costs (`s T t (fun _ ↦ c) = 0`),
demonstrating that spatial dissimilarity gives zero competitive-ratio improvement. -/
theorem crStar_le_of_homog_consensus_dissim {N d : ℕ} [NeZero N] [NeZero d] {μ β cr : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) {s : ∀ T : ℕ, Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hs_nn : ∀ T t x, 0 ≤ s T t x)
    (hs_const : ∀ T t (c : EuclideanSpace ℝ (Fin d)), s T t (fun _ ↦ c) = 0)
    {alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)} (hcausal : IsCausalOnlineAlg alg)
    (hcr : HasAsymptoticCR
      (fun T (inst : { f // IsValidHittingCostSeq (fun _ : Fin N ↦ μ) f }) ↦
        genTotalCost inst.1 (s T) β 0 (alg T inst.1))
      (fun T (inst : { f // IsValidHittingCostSeq (fun _ : Fin N ↦ μ) f }) ↦
        genOptTotalCost inst.1 (s T) β 0) cr) : crStar μ ≤ cr :=
  crStar_le_of_active_subset (fun _ ↦ hμ) hμ hβ Finset.univ Finset.univ_nonempty (fun _ _ ↦ rfl)
    hs_nn (fun T t c ↦ by
      simpa only [Finset.mem_univ, ↓reduceIte] using hs_const T t (c • unitAxisVec d))
    hcausal hcr

/-- Specialization of `crStar_le_of_homog_consensus_dissim` to standard graph dissimilarity costs
`roundDissimCost` on any fixed sequence of graphs and matrices `(A, src, tgt)`. -/
theorem crStar_le_of_homog_fixed_graph {N d : ℕ} [NeZero N] [NeZero d] {μ β cr : ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) {r : ∀ T : ℕ, Fin T → ℕ}
    {E : ∀ T : ℕ, Fin T → Type*} [∀ T t, Fintype (E T t)]
    (A : ∀ (T : ℕ) (t : Fin T), E T t → Matrix (Fin (r T t)) (Fin d) ℝ)
    (src tgt : ∀ (T : ℕ) (t : Fin T), E T t → Fin N)
    {alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)} (hcausal : IsCausalOnlineAlg alg)
    (hcr : HasAsymptoticCR
      (fun T (inst : { f // IsValidHittingCostSeq (fun _ : Fin N ↦ μ) f }) ↦
        totalCost inst.1 (A T) (src T) (tgt T) β 0 (alg T inst.1))
      (fun T (inst : { f // IsValidHittingCostSeq (fun _ : Fin N ↦ μ) f }) ↦
        optTotalCost inst.1 (A T) (src T) (tgt T) β 0) cr) : crStar μ ≤ cr := by
  let s : ∀ T : ℕ, Fin T → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun T t x ↦
    ∑ e : E T t, ‖(A T t e).toEuclideanLin (x (src T t e)) -
      (A T t e).toEuclideanLin (x (tgt T t e))‖ ^ 2
  have hs_eq : ∀ T t x, (β / 2) * s T t x = roundDissimCost (A T t) (src T t) (tgt T t) β x :=
    fun _ _ _ ↦ by rw [roundDissimCost_def]
  refine crStar_le_of_homog_consensus_dissim hμ hβ (s := s)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by rw [sub_self, norm_zero, zero_pow two_ne_zero])
    hcausal ?_
  rw [hasAsymptoticCR_iff] at hcr ⊢; obtain ⟨err, herr, hle⟩ := hcr
  refine ⟨err, herr, fun T hT inst ↦ ?_⟩
  rw [genTotalCost_eq_totalCost _ _ _ _ _ _ (hs_eq T),
    genOptTotalCost_eq_optTotalCost _ _ _ _ _ _ (hs_eq T)]
  exact hle hT inst

/-- Competitive-ratio lower bound `crStar (minMu μ) ≤ cr` for arbitrary heterogeneous curvatures
`μ : Fin N → ℝ` (`∀ i, 0 < μ i`) in the absence of dissimilarity costs (`β = 0`). -/
theorem crStar_minMu_le_of_heterog_zero_dissim {N d : ℕ} [NeZero N] [NeZero d]
    {μ : Fin N → ℝ} {cr : ℝ} (hμ : ∀ i, 0 < μ i)
    {alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d)} (hcausal : IsCausalOnlineAlg alg)
    (hcr : HasAsymptoticCR
      (fun T (inst : { f // IsValidHittingCostSeq μ f }) ↦
        genTotalCost inst.1 0 0 0 (alg T inst.1))
      (fun _ inst ↦ genOptTotalCost inst.1 0 0 0) cr) : crStar (minMu μ) ≤ cr := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_minMu μ
  exact crStar_le_of_active_subset hμ (minMu_pos hμ) le_rfl {i₀} (Finset.singleton_nonempty i₀)
    (fun i hi ↦ (Finset.mem_singleton.1 hi).symm ▸ hi₀) (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ rfl) hcausal hcr

/-- Minimax competitive-ratio lower bound `crStar (minMu μ) ≤ cr` in the adaptive-graph
decentralized SOCO model (`AdaptiveSocoInst μ m l d`), valid for any heterogeneous curvatures
`μ : Fin N → ℝ` (`∀ i, 0 < μ i`) and any dissimilarity weight `β : ℝ`. -/
theorem crStar_minMu_le_of_adaptive_graph {N d : ℕ} [NeZero N] [NeZero d]
    {μ : Fin N → ℝ} {m l β cr : ℝ} (hμ : ∀ i, 0 < μ i)
    {alg : ∀ T : ℕ, AdaptiveSocoInst μ m l d T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hcausal : IsCausalGraphOnlineAlg alg)
    (hcr : HasAsymptoticCR
      (fun T (inst : AdaptiveSocoInst μ m l d T) ↦
        totalCost inst.f inst.A inst.src inst.tgt β 0 (alg T inst))
      (fun T (inst : AdaptiveSocoInst μ m l d T) ↦
        optTotalCost inst.f inst.A inst.src inst.tgt β 0) cr) : crStar (minMu μ) ≤ cr := by
  classical
  let sanFun (T : ℕ) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin T) (i : Fin N) :
      EuclideanSpace ℝ (Fin d) → ℝ :=
    if StrongConvexOn Set.univ (μ i) (f s i) ∧ ∀ y, 0 ≤ f s i y then f s i
    else fun y ↦ (μ i / 2) * ‖y‖ ^ 2
  let sanitize (T : ℕ) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
      { g : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ // IsValidHittingCostSeq μ g } :=
    ⟨sanFun T f,
      fun s i ↦ by
        dsimp only [sanFun]; split_ifs with h
        · exact h.1
        · simpa only [sub_zero] using strongConvexOn_quad_sub le_rfl 0,
      fun s i y ↦ by
        dsimp only [sanFun]; split_ifs with h
        · exact h.2 y
        · exact mul_nonneg (div_nonneg (hμ i).le (by norm_num)) (sq_nonneg _)⟩
  let mkEdgeless : ∀ T : ℕ, { g // IsValidHittingCostSeq μ g } → AdaptiveSocoInst μ m l d T :=
    fun _ inst ↦ {
      f := inst.1, G := fun _ ↦ ⊥, numEdges := fun _ ↦ 0, rowDim := fun _ ↦ d
      A := fun _ e ↦ Fin.elim0 e, src := fun _ e ↦ Fin.elim0 e, tgt := fun _ e ↦ Fin.elim0 e
      strongConvex := inst.2.1, nonneg := inst.2.2
      orientation := fun _ ↦ ⟨fun e ↦ Fin.elim0 e, fun e _ _ ↦ Fin.elim0 e,
        fun _ _ hadj ↦ False.elim hadj⟩
      dissim := fun _ e ↦ Fin.elim0 e }
  let algFlat : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
      Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun T f ↦ alg T (mkEdgeless T (sanitize T f))
  have hcausalFlat : IsCausalOnlineAlg algFlat := fun _ _ _ _ hagree ↦ by
    refine hcausal fun s hs ↦ ⟨?_, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    funext i; dsimp only [mkEdgeless, sanitize, sanFun]; rw [hagree s hs]
  have hsan_valid : ∀ (T : ℕ) (inst : { f // IsValidHittingCostSeq μ f }),
      sanitize T inst.1 = inst := fun _ inst ↦ by
    ext s i y; dsimp only [sanitize, sanFun]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨inst.2.1 s i, inst.2.2 s i⟩)
  refine crStar_minMu_le_of_heterog_zero_dissim hμ hcausalFlat ?_
  rw [hasAsymptoticCR_iff] at hcr ⊢; obtain ⟨err, herr, herr_le⟩ := hcr
  refine ⟨err, herr, fun T hT inst ↦ ?_⟩
  have hbound := herr_le hT (mkEdgeless T inst)
  have halg_eq : algFlat T inst.1 = alg T (mkEdgeless T inst) := by
    dsimp only [algFlat]; rw [hsan_valid]
  have htot_eq : ∀ x, totalCost (mkEdgeless T inst).f (mkEdgeless T inst).A
      (mkEdgeless T inst).src (mkEdgeless T inst).tgt β 0 x = genTotalCost inst.1 0 0 0 x :=
    fun x ↦ by
      simp only [totalCost_def, genTotalCost_def, roundHittingPlusDissim_def, roundDissimCost_def,
        Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Pi.zero_apply, mkEdgeless]
  have hopt_eq : optTotalCost (mkEdgeless T inst).f (mkEdgeless T inst).A
      (mkEdgeless T inst).src (mkEdgeless T inst).tgt β 0 = genOptTotalCost inst.1 0 0 0 := by
    rw [optTotalCost_def, genOptTotalCost_def]; congr 1; ext v; simp only [Set.mem_range]
    exact exists_congr fun x ↦ by rw [htot_eq x]
  rwa [halg_eq, ← htot_eq, ← hopt_eq]

private lemma heterog_k2_quad_ge (u₀ u₁ : ℝ) :
    ((5 - Real.sqrt 5) / 2) * (u₀ ^ 2 + u₁ ^ 2) ≤ u₀ ^ 2 + 2 * u₁ ^ 2 + (u₀ - u₁) ^ 2 := by
  set s5 : ℝ := Real.sqrt 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < s5 + 1 := by positivity
  have hident : (u₀ ^ 2 + 2 * u₁ ^ 2 + (u₀ - u₁) ^ 2) - ((5 - s5) / 2) * (u₀ ^ 2 + u₁ ^ 2) =
      (2 * u₀ - (s5 + 1) * u₁) ^ 2 / (2 * (s5 + 1)) := by
    field_simp [hs5_pos.ne']; linear_combination u₀ ^ 2 * hs5_sq
  linarith [div_nonneg (sq_nonneg (2 * u₀ - (s5 + 1) * u₁)) (by positivity : 0 ≤ 2 * (s5 + 1))]

/-- On the fixed connected graph `K₂` (`N = 2, d = 1`) with `A = 1`, `β = 1`, and heterogeneous
curvatures `μ = ![1, 2]`, spatial coupling boosts the joint strong-convexity modulus of
`roundHittingPlusDissim` to `μEff = (5 - √5) / 2 > 1 = minMu ![1, 2]`, and centralized ROBD with
uniform weight `robdLambda μEff` is a causal online algorithm achieving asymptotic competitive
ratio `crStar μEff < crStar (minMu ![1, 2])`. -/
theorem fixed_graph_heterog_strictly_beats_crStar_minMu :
    let G : SimpleGraph (Fin 2) := ⊤
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 1
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let μ : Fin 2 → ℝ := ![1, 2]
    let μEff : ℝ := (5 - Real.sqrt 5) / 2
    G.Connected ∧ G.IsGraphOrientation src tgt ∧
      (∀ e : Fin 1, IsDissimilarityMatrix 1 1 (A e)) ∧
      minMu μ < μEff ∧ crStar μEff < crStar (minMu μ) ∧
      (∀ f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ i, StrongConvexOn Set.univ (μ i) (f i)) → StrongConvexOn Set.univ μEff
          (fun x : AgentSpace 2 1 ↦ roundHittingPlusDissim f A src tgt 1 (fun i ↦ x i))) ∧
      ∃ alg : ∀ T : ℕ, (Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) →
          Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1), IsCausalOnlineAlg alg ∧
        HasAsymptoticCR
          (fun T (inst : { f // IsValidHittingCostSeq μ f }) ↦
            totalCost inst.1 (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 (alg T inst.1))
          (fun _ inst ↦ optTotalCost inst.1 (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0)
          (crStar μEff) := by
  intro G src tgt A μ μEff
  have hconn : G.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨0, fun v ↦ by
      fin_cases v; exacts [SimpleGraph.Reachable.refl 0, SimpleGraph.Adj.reachable (by decide)]⟩
  have hminMu : minMu μ = 1 := le_antisymm
    ((minMu_le μ 0).trans_eq (by norm_num [μ])) (le_minMu fun i ↦ by fin_cases i <;> norm_num [μ])
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hμEff_gt : minMu μ < μEff := by rw [hminMu]; dsimp only [μEff]; linarith
  have hcr_lt : crStar μEff < crStar (minMu μ) :=
    hminMu ▸ crStar_strictAnti zero_lt_one (by dsimp only [μEff]; linarith)
  have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hdissim_eq : ∀ z : Fin 2 → EuclideanSpace ℝ (Fin 1),
      roundDissimCost A src tgt 1 z = (1 / 2 : ℝ) * (z 0 0 - z 1 0) ^ 2 := fun z ↦ by
    have hA0 : ∀ w : EuclideanSpace ℝ (Fin 1), (A 0).toEuclideanLin w = w := fun w ↦ by
      ext j; fin_cases j
      simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec]
    rw [roundDissimCost_def, Fin.sum_univ_one, hA0, hA0, hnorm1]; rfl
  have hsc_joint : ∀ f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ i, StrongConvexOn Set.univ (μ i) (f i)) → StrongConvexOn Set.univ μEff
        (fun x : AgentSpace 2 1 ↦ roundHittingPlusDissim f A src tgt 1 (fun i ↦ x i)) :=
    fun f hf ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, roundHittingPlusDissim_def, Fin.sum_univ_two]
      have h0 := (hf 0).2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
      have h1 := (hf 1).2 (mem_univ (x 1)) (mem_univ (y 1)) ha hb hab
      simp only [smul_eq_mul, μ, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm1,
        PiLp.sub_apply] at h0 h1
      have hd_comb : roundDissimCost A src tgt 1 (fun i ↦ (a • x + b • y) i) =
          a * roundDissimCost A src tgt 1 (fun i ↦ x i) +
            b * roundDissimCost A src tgt 1 (fun i ↦ y i) -
            a * b * ((1 / 2 : ℝ) * ((x 0 0 - y 0 0) - (x 1 0 - y 1 0)) ^ 2) := by
        simp only [hdissim_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        obtain rfl := eq_sub_of_add_eq hab; ring
      have hnorm_xy : ‖x - y‖ ^ 2 = (x 0 0 - y 0 0) ^ 2 + (x 1 0 - y 1 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hnorm1, hnorm1]; rfl
      have hmul_ab := mul_le_mul_of_nonneg_left
        (heterog_k2_quad_ge (x 0 0 - y 0 0) (x 1 0 - y 1 0)) (mul_nonneg ha hb)
      dsimp only [μEff]
      change f 0 (a • x 0 + b • y 0) + f 1 (a • x 1 + b • y 1) +
        roundDissimCost A src tgt 1 (fun i ↦ (a • x + b • y) i) ≤ _
      rw [hd_comb, hnorm_xy]; linarith⟩
  let pack : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ WithLp.toLp 2 fun i ↦ x i 0
  let unpack : (Fin 1 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun w i ↦ WithLp.toLp 2 fun _ ↦ w 0 i
  have hunpack_pack : ∀ x, unpack (pack x) = x := fun x ↦ by funext i; ext j; fin_cases j; rfl
  have hpack_unpack : ∀ w, pack (unpack w) = w := fun w ↦ by funext k; ext i; fin_cases k; rfl
  have hpack0 : pack 0 = 0 := by funext k; ext i; rfl
  let packCost : ∀ T : ℕ, (Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) →
      Fin T → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ f t _ u ↦ roundHittingPlusDissim (f t) A src tgt 1 (fun i ↦ WithLp.toLp 2 fun _ ↦ u i)
  let r0 : ∀ T : ℕ, Fin T → ℕ := fun _ _ ↦ 1
  let E0 : ∀ T : ℕ, Fin T → Type := fun _ _ ↦ Fin 0
  let A0 : ∀ (T : ℕ) (t : Fin T), E0 T t → Matrix (Fin (r0 T t)) (Fin 2) ℝ := fun _ _ e ↦ e.elim0
  let s0 : ∀ (T : ℕ) (t : Fin T), E0 T t → Fin 1 := fun _ _ e ↦ e.elim0
  let alg1 := decoupledRobdOnlineAlg (fun _ : Fin 1 ↦ μEff) 0 r0 E0 A0 s0 s0 0
  let alg : ∀ T : ℕ, (Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) →
      Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun T f t ↦ unpack (alg1 T (packCost T f) t)
  have hcausal_alg : IsCausalOnlineAlg alg := fun _ _ _ _ hagree ↦
    congrArg unpack <| isCausalOnlineAlg_decoupledRobdOnlineAlg _ _ _ _ _ _ _ _ fun s hs ↦ by
      funext _ u; simp only [packCost, hagree s hs]
  have htot_eq : ∀ (T : ℕ) (f : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (w : Fin T → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      totalCost (packCost T f) (A0 T) (s0 T) (s0 T) 0 0 w =
        totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 (fun t ↦ unpack (w t)) :=
    fun T f w ↦ by
      rw [totalCost_def, totalCost_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hhit : roundHittingPlusDissim (packCost T f t) (A0 T t) (s0 T t) (s0 T t) 0 (w t) =
          roundHittingPlusDissim (f t) A src tgt 1 (unpack (w t)) := by
        simp only [roundHittingPlusDissim_def, roundDissimCost_def, E0, Fin.sum_univ_one,
          Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, packCost, unpack]
      have hprev : prevAction w 0 t = pack (prevAction (fun s ↦ unpack (w s)) 0 t) := by
        by_cases ht0 : t.val = 0 <;> simp only [prevAction_def, ht0, ↓reduceIte, hpack0,
          hpack_unpack]
      have hsw : ∀ x y, roundSwitchingCost (pack x) (pack y) = roundSwitchingCost x y :=
        fun x y ↦ by
          simp only [roundSwitchingCost_def, Fin.sum_univ_one, Fin.sum_univ_two, hnorm1]
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp only [pack, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hhit, hprev, ← hpack_unpack (w t), hsw]
  have hopt_eq : ∀ (T : ℕ) (f : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ),
      optTotalCost (packCost T f) (A0 T) (s0 T) (s0 T) 0 0 =
        optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 := fun T f ↦ by
    rw [optTotalCost_def, optTotalCost_def]; congr 1; ext v; simp only [Set.mem_range]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun t ↦ unpack (w t), (htot_eq T f w).symm.trans hw⟩,
      fun ⟨x, hx⟩ ↦ ⟨fun t ↦ pack (x t), ?_⟩⟩
    have hunp : (fun t ↦ unpack (pack (x t))) = x := funext fun t ↦ hunpack_pack (x t)
    exact (htot_eq T f (fun t ↦ pack (x t))).trans (hunp.symm ▸ hx)
  have hsc_pack : ∀ (T : ℕ) (inst : { f : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ //
      IsValidHittingCostSeq μ f }) (t : Fin T) (k : Fin 1),
      StrongConvexOn Set.univ μEff (packCost T inst.1 t k) := fun _ inst t _ ↦ by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    let ux : AgentSpace 2 1 := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ u i
    let vx : AgentSpace 2 1 := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ v i
    have hstep := (hsc_joint (inst.1 t) (inst.2.1 t)).2 (mem_univ ux) (mem_univ vx) ha hb hab
    have hnorm_eq : ‖ux - vx‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
        hnorm1, hnorm1]; simp only [ux, vx, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hcomb_eq : (fun i : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (a • u + b • v) i) =
        (fun i : Fin 2 ↦ (a • ux + b • vx) i) := by funext i; ext j; fin_cases j; rfl
    dsimp only [packCost]; rw [hcomb_eq]; simpa only [smul_eq_mul, hnorm_eq] using hstep
  have hμEff_pos : 0 < μEff := zero_lt_one.trans (hminMu ▸ hμEff_gt)
  have hminMu1 : minMu (fun _ : Fin 1 ↦ μEff) = μEff := by
    simp only [minMu_def, Finset.inf'_const]
  refine ⟨hconn, SimpleGraph.isGraphOrientation_top_fin_two, fun _ ↦ isDissimilarityMatrix_one 1,
    hμEff_gt, hcr_lt, hsc_joint, alg, hcausal_alg, hasAsymptoticCR_iff.2
      ⟨fun _ ↦ 0, tendsto_const_nhds, fun T _ inst ↦ ?_⟩⟩
  rw [add_zero]
  have hcr1 := totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq
    (fun _ : Fin 1 ↦ hμEff_pos) (hsc_pack T inst)
    (fun t _ _ ↦ roundHittingPlusDissim_nonneg (inst.2.2 t) zero_le_one _) le_rfl
    (isDecoupledRobdSeq_decoupledRobdOnlineAlg (fun _ : Fin 1 ↦ hμEff_pos) le_rfl r0 E0 A0 s0 s0 0
      (hsc_pack T inst))
  rwa [hminMu1, htot_eq T inst.1, hopt_eq T inst.1] at hcr1

end LowerBoundTheorems

/-! ### 4. Suboptimality of Naive Baselines -/

section NaiveBaselines

/-- Trajectory predicate for naive localized ROBD, where each agent `i` independently minimizes
its own hitting plus `robdLambda (μ i)`-weighted switching cost while ignoring spatial
dissimilarity costs. -/
def IsLocalizedRobdSeq {T N d : ℕ} (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin N → ℝ) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : Prop := ∀ (t : Fin T) (i : Fin N),
  IsMinOn (fun y ↦ f t i y + (robdLambda (μ i) / 2) * ‖y - prevAction x x0 t i‖ ^ 2)
    Set.univ (x t i)

/-- Definitional unfolding of `IsLocalizedRobdSeq`. -/
theorem isLocalizedRobdSeq_def {T N d : ℕ} (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin N → ℝ) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) : IsLocalizedRobdSeq f μ x0 x =
      (∀ (t : Fin T) (i : Fin N),
        IsMinOn (fun y ↦ f t i y + (robdLambda (μ i) / 2) * ‖y - prevAction x x0 t i‖ ^ 2)
          Set.univ (x t i)) := by rfl

/-- Characterization of `IsLocalizedRobdSeq`. -/
@[simp, grind =]
theorem isLocalizedRobdSeq_iff {T N d : ℕ} {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin N → ℝ} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)} : IsLocalizedRobdSeq f μ x0 x ↔
      ∀ (t : Fin T) (i : Fin N),
        IsMinOn (fun y ↦ f t i y + (robdLambda (μ i) / 2) * ‖y - prevAction x x0 t i‖ ^ 2)
          Set.univ (x t i) := by rfl

/-- Naive localized ROBD incurs `Ω(β)` competitive ratio on an uncountable family of `1`-strongly
convex nonnegative hitting-cost instances on `K₂` (`N = 2, d = 1`) for every horizon `T ≥ 1`. -/
theorem localized_robd_uncountable_omega_beta {T : ℕ} (hT : 1 ≤ T) :
    let G : SimpleGraph (Fin 2) := ⊤
    let src : ∀ _ : Fin T, Fin 1 → Fin 2 := fun _ _ ↦ 0
    let tgt : ∀ _ : Fin T, Fin 1 → Fin 2 := fun _ _ ↦ 1
    let A : ∀ _ : Fin T, Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let μ : Fin 2 → ℝ := ![1, 1]
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let fFam : ℝ → Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun α t i y ↦
      if i = 0 then (1 / 2) * ‖y - (α * (t.val + 1 : ℝ)) • e₀‖ ^ 2
      else (1 / 2) * ‖y - (-(α * (t.val + 1 : ℝ)) • e₀)‖ ^ 2
    let c : ℝ := 2 / ((1 + robdLambda 1) ^ 2 * ∑ t : Fin T, (t.val + 1 : ℝ) ^ 2)
    0 < c ∧ (∀ t : Fin T, G.IsGraphOrientation (src t) (tgt t)) ∧
      (∀ (t : Fin T) (e : Fin 1), IsDissimilarityMatrix 1 1 (A t e)) ∧
      Set.InjOn fFam (Set.Ioi (1 : ℝ)) ∧ ¬ (fFam '' Set.Ioi (1 : ℝ)).Countable ∧
      ∀ α ∈ Set.Ioi (1 : ℝ), IsValidHittingCostSeq μ (fFam α) ∧
        (∃! xLoc : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1),
          IsLocalizedRobdSeq (fFam α) μ 0 xLoc) ∧
        ∀ ⦃β : ℝ⦄, 0 < β →
          0 < optTotalCost (fFam α) A src tgt β 0 ∧
          optTotalCost (fFam α) A src tgt β 0 ≤ α ^ 2 * ∑ t : Fin T, (t.val + 1 : ℝ) ^ 2 ∧
          ∀ xLoc : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1),
            IsLocalizedRobdSeq (fFam α) μ 0 xLoc →
            c * β * optTotalCost (fFam α) A src tgt β 0 ≤
              totalCost (fFam α) A src tgt β 0 xLoc := by
  intro G src tgt A μ e₀ fFam c
  let t₀ : Fin T := ⟨0, hT⟩; have hlam_pos : 0 < robdLambda 1 := robdLambda_pos zero_lt_one
  have hsum_pos : 0 < ∑ t : Fin T, (t.val + 1 : ℝ) ^ 2 :=
    lt_of_lt_of_le (by positivity : 0 < (t₀.val + 1 : ℝ) ^ 2)
      (Finset.single_le_sum (f := fun t : Fin T ↦ (t.val + 1 : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t₀))
  have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos (by positivity) hsum_pos)
  have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hinj : Set.InjOn fFam (Set.Ioi (1 : ℝ)) := fun α₁ _ α₂ _ h12 ↦ by
    have hv0 := congrFun (congrFun (congrFun h12 t₀) 0) 0
    have hv1 := congrFun (congrFun (congrFun h12 t₀) 0) e₀
    simp only [fFam, t₀, ↓reduceIte, Nat.cast_zero, zero_add, mul_one, hnorm1] at hv0 hv1
    have h0 : ∀ α : ℝ, ((0 : EuclideanSpace ℝ (Fin 1)) - α • e₀) 0 = -α := fun α ↦ by
      change 0 - α * 1 = -α; ring
    have h1 : ∀ α : ℝ, (e₀ - α • e₀) 0 = 1 - α := fun α ↦ by change 1 - α * 1 = 1 - α; ring
    rw [h0, h0] at hv0; rw [h1, h1] at hv1; linarith
  have huncount : ¬ (fFam '' Set.Ioi (1 : ℝ)).Countable := fun hcnt ↦ by
    have hle := Cardinal.mk_le_of_injective
      (f := fun x : Set.Ioi (1 : ℝ) ↦ (⟨fFam x.1, x.1, x.2, rfl⟩ : fFam '' Set.Ioi (1 : ℝ)))
      fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (Subtype.mk.inj hab))
    rw [Cardinal.mk_Ioi_real] at hle
    exact not_le.2 Cardinal.aleph0_lt_continuum
      (hle.trans (Cardinal.le_aleph0_iff_set_countable.2 hcnt))
  have hmin_quad : ∀ (v p y : EuclideanSpace ℝ (Fin 1)),
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - v‖ ^ 2 + (robdLambda 1 / 2) * ‖z - p‖ ^ 2) Set.univ y ↔
        y = (1 / (1 + robdLambda 1)) • (v + robdLambda 1 • p) := fun v p y ↦ by
    set yStar : EuclideanSpace ℝ (Fin 1) := (1 / (1 + robdLambda 1)) • (v + robdLambda 1 • p)
    have h1l : 0 < 1 + robdLambda 1 := by linarith
    have hident : ∀ z : EuclideanSpace ℝ (Fin 1),
        (1 / 2 : ℝ) * ‖z - v‖ ^ 2 + (robdLambda 1 / 2) * ‖z - p‖ ^ 2 -
          ((1 / 2 : ℝ) * ‖yStar - v‖ ^ 2 + (robdLambda 1 / 2) * ‖yStar - p‖ ^ 2) =
          ((1 + robdLambda 1) / 2) * (z 0 - yStar 0) ^ 2 := fun z ↦ by
      rw [hnorm1, hnorm1, hnorm1, hnorm1]
      have hy0 : yStar 0 = (v 0 + robdLambda 1 * p 0) / (1 + robdLambda 1) := by
        simp only [yStar, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      change (1 / 2 : ℝ) * (z 0 - v 0) ^ 2 + (robdLambda 1 / 2) * (z 0 - p 0) ^ 2 -
        ((1 / 2 : ℝ) * (yStar 0 - v 0) ^ 2 + (robdLambda 1 / 2) * (yStar 0 - p 0) ^ 2) = _
      rw [hy0]; field_simp [h1l.ne']; ring
    refine ⟨fun hmin ↦ ?_, fun hy z _ ↦ ?_⟩
    · have hle : (1 / 2 : ℝ) * ‖y - v‖ ^ 2 + (robdLambda 1 / 2) * ‖y - p‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖yStar - v‖ ^ 2 + (robdLambda 1 / 2) * ‖yStar - p‖ ^ 2 :=
        hmin (mem_univ yStar)
      have hid := hident y; have hsq0 : (y 0 - yStar 0) ^ 2 ≤ 0 := by nlinarith
      ext j; fin_cases j; exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
    · subst hy
      change (1 / 2 : ℝ) * ‖yStar - v‖ ^ 2 + (robdLambda 1 / 2) * ‖yStar - p‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖z - v‖ ^ 2 + (robdLambda 1 / 2) * ‖z - p‖ ^ 2
      nlinarith [hident z, sq_nonneg (z 0 - yStar 0)]
  refine ⟨hc_pos, fun _ ↦ SimpleGraph.isGraphOrientation_top_fin_two,
    fun _ _ ↦ isDissimilarityMatrix_one 1, hinj, huncount, fun α _ ↦ ?_⟩
  have hvalid : IsValidHittingCostSeq μ (fFam α) := ⟨fun _ i ↦ by
      fin_cases i <;> simp only [μ, fFam, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte] <;>
        exact strongConvexOn_quad_sub le_rfl _,
    fun _ i _ ↦ by
      fin_cases i <;> simp only [fFam, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte] <;>
        positivity⟩
  let center : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun t i ↦
    if i = 0 then (α * (t.val + 1 : ℝ)) • e₀ else -((α * (t.val + 1 : ℝ)) • e₀)
  have hfFam_eq : ∀ t i y, fFam α t i y = (1 / 2 : ℝ) * ‖y - center t i‖ ^ 2 := fun t i y ↦ by
    by_cases hi : i = 0 <;> simp only [fFam, center, hi, ↓reduceIte, neg_smul]
  have hμ_eq : ∀ i : Fin 2, μ i = 1 := fun i ↦ by fin_cases i <;> rfl
  let stepLoc : Fin T → (Fin 2 → EuclideanSpace ℝ (Fin 1)) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t prev i ↦ (1 / (1 + robdLambda 1)) • (center t i + robdLambda 1 • prev i)
  let xCan := causalRecTraj (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) stepLoc
  have hxCan_seq : IsLocalizedRobdSeq (fFam α) μ 0 xCan := fun t i ↦ by
    simp_rw [hfFam_eq t i, hμ_eq i]; rw [hmin_quad]
    exact congrFun (causalRecTraj_eq_step 0 stepLoc t) i
  have hex_uniq : ∃! xLoc, IsLocalizedRobdSeq (fFam α) μ 0 xLoc := by
    refine ⟨xCan, hxCan_seq, fun x hx ↦ ?_⟩
    have hstep_eq : ∀ t : Fin T, x t = stepLoc t (prevAction x 0 t) := fun t ↦ by
      funext i; have h := hx t i; simp_rw [hfFam_eq t i, hμ_eq i, hmin_quad] at h; exact h
    suffices hall : ∀ k (hk : k < T), x ⟨k, hk⟩ = xCan ⟨k, hk⟩ by funext t; exact hall t.val t.isLt
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hprev_eq : prevAction x 0 ⟨k, hk⟩ = prevAction xCan 0 ⟨k, hk⟩ := by
        by_cases hk0 : k = 0 <;> simp only [prevAction_def, hk0, ↓reduceIte]
        exact ih (k - 1) (by omega) (by omega)
      rw [hstep_eq ⟨k, hk⟩, hprev_eq, ← causalRecTraj_eq_step 0 stepLoc ⟨k, hk⟩]
  refine ⟨hvalid, hex_uniq, fun β hβ ↦ ?_⟩
  have hα_pos : 0 < α := zero_lt_one.trans ‹α ∈ Set.Ioi 1›
  have hopt_pos : 0 < optTotalCost (fFam α) A src tgt β 0 := by
    rw [optTotalCost_def]; refine lt_of_lt_of_le (by positivity : 0 < (1 / 4 : ℝ) * α ^ 2)
      (le_csInf (Set.range_nonempty _) <| Set.forall_mem_range.2 fun x ↦ ?_)
    have ht0_le := Finset.single_le_sum (f := fun t ↦
      roundHittingPlusDissim (fFam α t) (A t) (src t) (tgt t) β (x t) +
        roundSwitchingCost (prevAction x 0 t) (x t))
      (fun t _ ↦ add_nonneg (roundHittingPlusDissim_nonneg (hvalid.2 t) hβ.le (x t))
        (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ t₀)
    have hprev0 : prevAction x 0 t₀ = 0 := by simp only [prevAction_def, t₀, ↓reduceIte]
    have hq0 := quad_add_switching_ge zero_lt_one (α • e₀) 0 (x t₀ 0)
    have he0_sq : ‖α • e₀ - 0‖ ^ 2 = α ^ 2 := by
      rw [sub_zero, hnorm1]; change (α * 1) ^ 2 = α ^ 2; ring
    have hf0_eq : fFam α t₀ 0 (x t₀ 0) = (1 / 2 : ℝ) * ‖x t₀ 0 - α • e₀‖ ^ 2 := by
      simp only [fFam, t₀, ↓reduceIte, Nat.cast_zero, zero_add, mul_one]
    have hhit_ge : fFam α t₀ 0 (x t₀ 0) ≤
        roundHittingPlusDissim (fFam α t₀) (A t₀) (src t₀) (tgt t₀) β (x t₀) := by
      rw [roundHittingPlusDissim_def, Fin.sum_univ_two]
      linarith [hvalid.2 t₀ 1 (x t₀ 1), roundDissimCost_nonneg hβ.le (x t₀) (A := A t₀)
        (src := src t₀) (tgt := tgt t₀)]
    have hsw_ge :
        (1 / 2 : ℝ) * ‖x t₀ 0 - 0‖ ^ 2 ≤ roundSwitchingCost (prevAction x 0 t₀) (x t₀) := by
      rw [hprev0, roundSwitchingCost_def, Fin.sum_univ_two]; simp only [Pi.zero_apply]
      linarith [sq_nonneg ‖x t₀ 1 - 0‖]
    rw [he0_sq] at hq0; rw [hf0_eq] at hhit_ge; rw [totalCost_def]; linarith
  have hopt_le :
      optTotalCost (fFam α) A src tgt β 0 ≤ α ^ 2 * ∑ t : Fin T, (t.val + 1 : ℝ) ^ 2 := by
    have h0cost : totalCost (fFam α) A src tgt β 0 0 =
        α ^ 2 * ∑ t : Fin T, (t.val + 1 : ℝ) ^ 2 := by
      rw [totalCost_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hprev0 : prevAction (0 : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1)) 0 t = 0 := by
        simp only [prevAction_def, Pi.zero_apply, ite_self]
      have h0t : (0 : Fin T → Fin 2 → EuclideanSpace ℝ (Fin 1)) t = 0 := rfl
      rw [hprev0, h0t, roundSwitchingCost_self, add_zero, roundHittingPlusDissim_def]
      have hd0 : roundDissimCost (A t) (src t) (tgt t) β 0 = 0 :=
        roundDissimCost_const (A t) (src t) (tgt t) β 0
      rw [hd0, add_zero, Fin.sum_univ_two]
      simp only [fFam, Pi.zero_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_sub,
        sub_neg_eq_add, zero_add, hnorm1, neg_smul, e₀, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    exact h0cost ▸
      optTotalCost_le_totalCost (bddBelow_range_totalCost hvalid.2 A src tgt hβ.le 0) 0
  refine ⟨hopt_pos, hopt_le, fun xLoc hxLoc ↦ ?_⟩
  have hprev0 : prevAction xLoc 0 t₀ = 0 := by simp only [prevAction_def, t₀, ↓reduceIte]
  have hx00 : xLoc t₀ 0 = (1 / (1 + robdLambda 1)) • (α • e₀) := by
    have h := hxLoc t₀ 0; simp_rw [hfFam_eq t₀ 0, hμ_eq 0, hprev0, Pi.zero_apply, hmin_quad] at h
    simpa only [center, t₀, ↓reduceIte, Nat.cast_zero, zero_add, mul_one, smul_zero, add_zero]
      using h
  have hx01 : xLoc t₀ 1 = (1 / (1 + robdLambda 1)) • (-(α • e₀)) := by
    have h := hxLoc t₀ 1; simp_rw [hfFam_eq t₀ 1, hμ_eq 1, hprev0, Pi.zero_apply, hmin_quad] at h
    simpa only [center, t₀, one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_add, mul_one, smul_zero,
      add_zero] using h
  have hd_t0 : roundDissimCost (A t₀) (src t₀) (tgt t₀) β (xLoc t₀) =
      (2 * β / (1 + robdLambda 1) ^ 2) * α ^ 2 := by
    have hA0 : ∀ w : EuclideanSpace ℝ (Fin 1), (A t₀ 0).toEuclideanLin w = w := fun w ↦ by
      ext j; fin_cases j
      simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec]
    rw [roundDissimCost_def, Fin.sum_univ_one, hA0, hA0]; dsimp only [src, tgt]; rw [hx00, hx01]
    rw [hnorm1]; change (β / 2) * ((1 / (1 + robdLambda 1)) * (α * 1) -
      (1 / (1 + robdLambda 1)) * (-(α * 1))) ^ 2 = _
    have h1l : 1 + robdLambda 1 ≠ 0 := by linarith
    field_simp [h1l]; ring
  have ht0_le := Finset.single_le_sum (f := fun t ↦
    roundHittingPlusDissim (fFam α t) (A t) (src t) (tgt t) β (xLoc t) +
      roundSwitchingCost (prevAction xLoc 0 t) (xLoc t))
    (fun t _ ↦ add_nonneg (roundHittingPlusDissim_nonneg (hvalid.2 t) hβ.le (xLoc t))
      (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ t₀)
  have hd_le_tot : roundDissimCost (A t₀) (src t₀) (tgt t₀) β (xLoc t₀) ≤
      totalCost (fFam α) A src tgt β 0 xLoc := by
    rw [totalCost_def]
    linarith [ht0_le, Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ hvalid.2 t₀ i (xLoc t₀ i)),
      roundSwitchingCost_nonneg (prevAction xLoc 0 t₀) (xLoc t₀),
      roundHittingPlusDissim_def (fFam α t₀) (A t₀) (src t₀) (tgt t₀) β (xLoc t₀)]
  have hcb_le : c * β * optTotalCost (fFam α) A src tgt β 0 ≤
      (2 * β / (1 + robdLambda 1) ^ 2) * α ^ 2 := calc
    c * β * optTotalCost (fFam α) A src tgt β 0 ≤
        c * β * (α ^ 2 * ∑ t : Fin T, (t.val + 1 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hopt_le (by positivity)
    _ = (2 * β / (1 + robdLambda 1) ^ 2) * α ^ 2 := by
      dsimp only [c]; have h1l : 1 + robdLambda 1 ≠ 0 := by linarith
      field_simp [h1l, hsum_pos.ne']
  linarith [hd_t0, hd_le_tot]

/-- Enforcing zero spatial dissimilarity (`x t i = x t j` for all `t, i, j`) yields arbitrarily
large competitive ratio: for any `N ≥ 2`, `d ≥ 1`, `T ≥ 1`, `0 ≤ β`, and `M : ℝ`, there exist
`μBig > 0` and `μBig`-strongly convex nonnegative quadratic hitting costs `f` with
`0 < optTotalCost` such that every consensus trajectory exceeds `M * optTotalCost`. -/
theorem consensus_alg_unbounded_cr {T N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hT : 1 ≤ T)
    {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]
    (A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ)
    (src tgt : ∀ t : Fin T, E t → Fin N) {β : ℝ} (hβ : 0 ≤ β) (M : ℝ) :
    ∃ (μBig : ℝ) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      0 < μBig ∧ IsValidHittingCostSeq (fun _ ↦ μBig) f ∧ 0 < optTotalCost f A src tgt β 0 ∧
      ∀ x : Fin T → Fin N → EuclideanSpace ℝ (Fin d), (∀ t i j, x t i = x t j) →
        M * optTotalCost f A src tgt β 0 < totalCost f A src tgt β 0 x := by
  have : NeZero d := ⟨by omega⟩; let e₀ := unitAxisVec d
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h); let t₀ : Fin T := ⟨0, hT⟩
  let v : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ if i = i₀ then e₀ else 0
  let xCand : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun _ ↦ v
  let Ccand : ℝ :=
    (∑ t : Fin T, roundDissimCost (A t) (src t) (tgt t) β v) + roundSwitchingCost 0 v
  let μBig : ℝ := max 1 (4 * (max 0 M * Ccand + 1))
  have hμBig_pos : 0 < μBig := zero_lt_one.trans_le (le_max_left _ _)
  let f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun _ i y ↦ (μBig / 2) * ‖y - v i‖ ^ 2
  have hvalid : IsValidHittingCostSeq (fun _ ↦ μBig) f :=
    ⟨fun _ _ ↦ strongConvexOn_quad_sub le_rfl _, fun _ _ _ ↦ by positivity⟩
  have hopt_pos : 0 < optTotalCost f A src tgt β 0 := by
    rw [optTotalCost_def]; refine lt_of_lt_of_le (by positivity : 0 < μBig / (2 * (1 + μBig)))
      (le_csInf (Set.range_nonempty _) <| Set.forall_mem_range.2 fun x ↦ ?_)
    have ht0_le := Finset.single_le_sum (f := fun t ↦
      roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (x t) +
        roundSwitchingCost (prevAction x 0 t) (x t))
      (fun t _ ↦ add_nonneg (roundHittingPlusDissim_nonneg (hvalid.2 t) hβ (x t))
        (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ t₀)
    have hprev0 : prevAction x 0 t₀ = 0 := by simp only [prevAction_def, t₀, ↓reduceIte]
    have hq := quad_add_switching_ge hμBig_pos e₀ 0 (x t₀ i₀)
    rw [sub_zero, norm_unitAxisVec, one_pow, mul_one] at hq
    have hhit_i0 : f t₀ i₀ (x t₀ i₀) ≤
        roundHittingPlusDissim (f t₀) (A t₀) (src t₀) (tgt t₀) β (x t₀) := by
      rw [roundHittingPlusDissim_def]
      exact (Finset.single_le_sum (fun j _ ↦ hvalid.2 t₀ j _) (Finset.mem_univ i₀)).trans
        (le_add_of_nonneg_right (roundDissimCost_nonneg hβ (x t₀)))
    have hsw_i0 :
        (1 / 2 : ℝ) * ‖x t₀ i₀ - 0‖ ^ 2 ≤ roundSwitchingCost (prevAction x 0 t₀) (x t₀) := by
      rw [hprev0, roundSwitchingCost_def]
      simpa only [Pi.zero_apply] using Finset.single_le_sum
        (f := fun i : Fin N ↦ (1 / 2 : ℝ) * ‖x t₀ i - 0‖ ^ 2)
        (fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.mem_univ i₀)
    have hvi0 : f t₀ i₀ (x t₀ i₀) = (μBig / 2) * ‖x t₀ i₀ - e₀‖ ^ 2 := by
      simp only [f, v, ↓reduceIte]
    rw [hvi0] at hhit_i0; rw [totalCost_def]; linarith
  have hcand_le : optTotalCost f A src tgt β 0 ≤ Ccand := by
    have hcand_eq : totalCost f A src tgt β 0 xCand = Ccand := by
      rw [totalCost_def]
      have hhit0 : ∀ t : Fin T, roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β v =
          roundDissimCost (A t) (src t) (tgt t) β v := fun _ ↦ by
        simp only [roundHittingPlusDissim_def, f, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero,
          zero_add]
      simp only [xCand, hhit0, Finset.sum_add_distrib]
      have hsw_sum : (∑ t : Fin T, roundSwitchingCost (prevAction xCand 0 t) v) =
          roundSwitchingCost 0 v := by
        rw [Finset.sum_eq_single t₀]
        · simp only [prevAction_def, t₀, ↓reduceIte]
        · intro t _ ht; have ht0 : t.val ≠ 0 := fun hv ↦ ht (Fin.ext hv)
          simp only [prevAction_def, ht0, ↓reduceIte, xCand, roundSwitchingCost_self]
        · intro h0; exact False.elim (h0 (Finset.mem_univ t₀))
      rw [hsw_sum]
    exact hcand_eq ▸
      optTotalCost_le_totalCost (bddBelow_range_totalCost hvalid.2 A src tgt hβ 0) xCand
  refine ⟨μBig, f, hμBig_pos, hvalid, hopt_pos, fun x hcons ↦ ?_⟩
  have hhit_pair : f t₀ i₀ (x t₀ i₀) + f t₀ i₁ (x t₀ i₁) ≤ ∑ i : Fin N, f t₀ i (x t₀ i) := by
    rw [← Finset.sum_pair (f := fun i ↦ f t₀ i (x t₀ i)) hi01]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ hvalid.2 t₀ i _
  have hc_eq : x t₀ i₁ = x t₀ i₀ := hcons t₀ i₁ i₀
  have htri : 1 ≤ ‖x t₀ i₀ - e₀‖ + ‖x t₀ i₀‖ := by
    have h := norm_le_norm_sub_add e₀ (x t₀ i₀)
    rw [norm_unitAxisVec, norm_sub_rev e₀ (x t₀ i₀)] at h; exact h
  have hsq_half : (1 / 2 : ℝ) ≤ ‖x t₀ i₀ - e₀‖ ^ 2 + ‖x t₀ i₀‖ ^ 2 := by
    have h1 : 1 ≤ (‖x t₀ i₀ - e₀‖ + ‖x t₀ i₀‖) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (‖x t₀ i₀ - e₀‖ - ‖x t₀ i₀‖)]
  have hquarter : μBig / 4 ≤ f t₀ i₀ (x t₀ i₀) + f t₀ i₁ (x t₀ i₁) := by
    simp only [f, v, ↓reduceIte, hi01.symm, hc_eq, sub_zero]; nlinarith
  have ht0_le := Finset.single_le_sum (f := fun t ↦
    roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (x t) +
      roundSwitchingCost (prevAction x 0 t) (x t))
    (fun t _ ↦ add_nonneg (roundHittingPlusDissim_nonneg (hvalid.2 t) hβ (x t))
      (roundSwitchingCost_nonneg _ _)) (Finset.mem_univ t₀)
  have htot_ge : μBig / 4 ≤ totalCost f A src tgt β 0 x := by
    rw [totalCost_def]
    linarith [ht0_le, hhit_pair, hquarter, roundDissimCost_nonneg hβ (x t₀) (A := A t₀)
      (src := src t₀) (tgt := tgt t₀), roundSwitchingCost_nonneg (prevAction x 0 t₀) (x t₀),
      roundHittingPlusDissim_def (f t₀) (A t₀) (src t₀) (tgt t₀) β (x t₀)]
  have hM_le : M * optTotalCost f A src tgt β 0 ≤ max 0 M * Ccand := calc
    M * optTotalCost f A src tgt β 0 ≤ max 0 M * optTotalCost f A src tgt β 0 :=
      mul_le_mul_of_nonneg_right (le_max_right 0 M) hopt_pos.le
    _ ≤ max 0 M * Ccand := mul_le_mul_of_nonneg_left hcand_le (le_max_left 0 M)
  linarith [le_max_right 1 (4 * (max 0 M * Ccand + 1))]

end NaiveBaselines

end Papers.arxiv_2411_08355

end
