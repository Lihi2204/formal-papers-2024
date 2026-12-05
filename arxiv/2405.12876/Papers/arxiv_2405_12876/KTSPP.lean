module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2405_12876.Defs
public import Papers.arxiv_2405_12876.OTSP

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_12876.BridgeLemma
import Papers.arxiv_2405_12876.EulerianTours
import Papers.arxiv_2405_12876.LPRelaxation
import Papers.arxiv_2405_12876.PreflowDecomposition
import Papers.arxiv_2405_12876.RootedForest

/-!
# Approximating `k`-Person TSP Path (`k`-TSPP)

Formalizes Section 4 (Warmup Algorithm 2, Lemmas 7–9, Final Algorithm 3, Lemmas 10–11, and
analytic/numerical bounds) and **Theorem 1 (`thm:ktspp`)** of Böhm–Friggstad–Mömke–Spoerhase
(`arXiv:2405.12876`), achieving a randomized `(1 + 2 e^{-1/2})`-approximation (`< 2.2131 < 2.214`)
for both distinct and arbitrary terminal endpoints.

## Main definitions

- `ktsppGamma`: the coin-flip bias `γ = min 1 (-Real.log τ)` (`1` when `τ ≤ 0`, `main.tex:436`).
- `coinFlipWeights`: weights `(1 - γ)` on `none` and `γ * λ_j` on `some j` for Algorithm 3.

## Main results

- `ktspp_warmup_expected_path_cost_le` (**Lemma 7**, `lem:pathcost1`, `main.tex:383-395`),
  `ktspp_warmup_expected_forest_cost_le` (**Lemma 8**, `main.tex:399-401`), `ktspp_warmup_approx`
  (`(1 + τ + 2 e⁻¹) * OPT_LP`, `ktspp_warmup_ratio_lt`: `< 2.7358`), `ktspp_simple_approx`
  (**Lemma 9**, `lem:simple`, `(3 - τ) * OPT_LP`), and `ktspp_better_of_two_approx`
  (`(2 + e⁻¹) * OPT_LP`, `ktspp_better_of_two_ratio_lt`: `< 2.368`).
- `ktspp_final_expected_path_cost_le` (**Lemma 10**, `lem:pathcost2`, `main.tex:445-460`) and
  `ktspp_final_expected_forest_cost_le` (**Lemma 11**, repaired `≤ e^{-γ} * OPT_LP`,
  `main.tex:463-470`).
- `ktspp_final_small_tau_le`, `ktspp_small_tau_ratio_lt` (`< 2.104`), `ktspp_final_ratio_le`,
  `ktspp_approx_ratio_lt`: exact analytic optimization
  `1 - τ + 2 γ τ + 2 e^{-γ} ≤ 1 + 2 e^{-1/2} < 2.2131 < 2.214`.
- `ktspp_randomized_approx_distinct`, `ktspp_deterministic_approx_distinct`,
  `ktspp_randomized_approx`, `ktspp_deterministic_approx`: **Theorem 1 (`thm:ktspp`,
  `main.tex:141-143`)** for both distinct and arbitrary endpoints.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators ENNReal

section AnalyticBounds

/-- Coin-flip bias `γ = min {1, ln (τ⁻¹)}` (`1` when `τ ≤ 0`) in Algorithm 3 (`main.tex:436`). -/
noncomputable def ktsppGamma (τ : ℝ) : ℝ :=
  if τ ≤ 0 then 1 else min 1 (-Real.log τ)

/-- For `0 < τ`, `ktsppGamma τ = min 1 (-Real.log τ)`. -/
theorem ktsppGamma_of_pos {τ : ℝ} (hτ : 0 < τ) :
    ktsppGamma τ = min 1 (-Real.log τ) := by
  simp [ktsppGamma, not_le.2 hτ]

/-- For `τ ≤ 1`, `ktsppGamma τ ∈ [0, 1]`. -/
theorem ktsppGamma_mem_Icc {τ : ℝ} (hτ1 : τ ≤ 1) :
    0 ≤ ktsppGamma τ ∧ ktsppGamma τ ≤ 1 := by
  dsimp only [ktsppGamma]
  split_ifs with h0
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0
    have hlog : Real.log τ ≤ 0 := Real.log_nonpos h0.le hτ1
    exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩

/-- Warmup numerical ratio (`main.tex:411`): `2 + 2 e⁻¹ < 2.7358`. -/
theorem ktspp_warmup_ratio_lt : (2 : ℝ) + 2 * Real.exp (-1) < 2.7358 := by
  linarith [exp_neg_one_le_rat]

/-- Better-of-two analysis (`main.tex:421-422`): `min (1 + τ + 2 e⁻¹) (3 - τ) ≤ 2 + e⁻¹`. -/
theorem ktspp_better_of_two_le (τ : ℝ) :
    min (1 + τ + 2 * Real.exp (-1)) (3 - τ) ≤ 2 + Real.exp (-1) := by
  by_cases h : 1 + τ + 2 * Real.exp (-1) ≤ 3 - τ
  · rw [min_eq_left h]; linarith
  · push Not at h; rw [min_eq_right h.le]; linarith

/-- Better-of-two numerical ratio (`main.tex:422`): `2 + e⁻¹ < 2.368`. -/
theorem ktspp_better_of_two_ratio_lt : (2 : ℝ) + Real.exp (-1) < 2.368 := by
  linarith [exp_neg_one_le_rat]

/-- Small-`τ` branch of Algorithm 3 (`main.tex:472-473`): for `τ ≤ e⁻¹`, `γ = 1` and
`1 - τ + 2 γ τ + 2 e^{-γ} ≤ 1 + 3 e⁻¹ < 2.104`. -/
theorem ktspp_final_small_tau_le {τ : ℝ} (hτe : τ ≤ Real.exp (-1)) :
    1 - τ + 2 * ktsppGamma τ * τ + 2 * Real.exp (-ktsppGamma τ) ≤ 1 + 3 * Real.exp (-1) := by
  have hγ : ktsppGamma τ = 1 := by
    dsimp only [ktsppGamma]
    split_ifs with h0
    · rfl
    · push Not at h0
      have hlog : Real.log τ ≤ -1 := by
        have h := Real.log_le_log h0 hτe
        rwa [Real.log_exp] at h
      exact min_eq_left (by linarith)
  rw [hγ]
  linarith

/-- Small-`τ` numerical bound (`main.tex:473`): `1 + 3 e⁻¹ < 2.104`. -/
theorem ktspp_small_tau_ratio_lt : (1 : ℝ) + 3 * Real.exp (-1) < 2.104 := by
  linarith [exp_neg_one_le_rat]

/-- Exact analytic bound for Algorithm 3 across all `τ ≤ 1` (`main.tex:472-474`):
`1 - τ + 2 γ τ + 2 e^{-γ} ≤ 1 + 2 e^{-1/2}`. -/
theorem ktspp_final_ratio_le {τ : ℝ} :
    1 - τ + 2 * ktsppGamma τ * τ + 2 * Real.exp (-ktsppGamma τ) ≤
      1 + 2 * Real.exp (-(1 / 2 : ℝ)) := by
  by_cases hsmall : τ ≤ Real.exp (-1)
  · have h1 := ktspp_final_small_tau_le hsmall
    have hexp_half : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hmul : 3 * Real.exp (-1) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
      have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have hprod := mul_le_mul_of_nonneg_right hexp_half (by linarith : (0 : ℝ) ≤ 2 * Real.exp (-1))
      have hEq : Real.exp (1 / 2) * (2 * Real.exp (-1)) = 2 * Real.exp (-(1 / 2 : ℝ)) := by
        have hadd : Real.exp (1 / 2) * Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) := by
          rw [← Real.exp_add]; congr 1; norm_num
        linarith
      linarith
    linarith
  · push Not at hsmall
    have hτpos : 0 < τ := (Real.exp_pos (-1)).trans hsmall
    have hlog_gt : -1 < Real.log τ := by
      have h := Real.log_lt_log (Real.exp_pos (-1)) hsmall
      rwa [Real.log_exp] at h
    have hγ : ktsppGamma τ = -Real.log τ := by
      simp only [ktsppGamma, not_le.2 hτpos, ↓reduceIte]
      exact min_eq_right (by linarith)
    rw [hγ, neg_neg, Real.exp_log hτpos]
    let u : ℝ := τ * Real.exp (1 / 2)
    have hu_pos : 0 < u := mul_pos hτpos (Real.exp_pos (1 / 2))
    have hlog_u : Real.log u = Real.log τ + 1 / 2 := by
      dsimp only [u]
      rw [Real.log_mul hτpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hineq_u : u * (1 - Real.log u) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hu_pos)
      rw [Real.log_inv] at h
      have h1 : 1 - Real.log u ≤ u⁻¹ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
      rwa [mul_inv_cancel₀ hu_pos.ne'] at h2
    have hrew : τ - 2 * τ * Real.log τ = 2 * Real.exp (-(1 / 2 : ℝ)) * (u * (1 - Real.log u)) := by
      have hcancel : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hτlog : Real.log τ = Real.log u - 1 / 2 := by linarith
      rw [hτlog]
      dsimp only [u]
      have : 2 * Real.exp (-(1 / 2 : ℝ)) * (τ * Real.exp (1 / 2) * (1 - Real.log u)) =
          2 * (Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2)) * (τ * (1 - Real.log u)) := by ring
      rw [this, hcancel]
      ring
    have hstep := mul_le_mul_of_nonneg_left hineq_u
      (by linarith [Real.exp_pos (-(1 / 2 : ℝ))] : (0 : ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ)))
    linarith

/-- Elementary Taylor lower bound on `Real.exp (1 / 2)` giving `e^{-1/2} ≤ 3840 / 6331`. -/
theorem exp_neg_half_le_rat : Real.exp (-(1 / 2 : ℝ)) ≤ 3840 / 6331 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 6
  have hval : (∑ i ∈ Finset.range 6, (1 / 2 : ℝ) ^ i / (i.factorial : ℝ)) = 6331 / 3840 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at hsum
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 6331 / 3840 := by norm_num
  calc
    (Real.exp (1 / 2))⁻¹ ≤ (6331 / 3840 : ℝ)⁻¹ := inv_anti₀ hpos hsum
    _ = 3840 / 6331 := by norm_num

/-- Numerical approximation ratio for `k`-TSPP (`main.tex:82, 142, 474`):
`1 + 2 e^{-1/2} < 2.2131` (hence `< 2.214`). -/
theorem ktspp_approx_ratio_lt : 1 + 2 * Real.exp (-(1 / 2 : ℝ)) < 2.2131 := by
  linarith [exp_neg_half_le_rat]

end AnalyticBounds

section WarmupAndSimpleAlgorithms

/-- Every `k`-TSPP instance (`k > 0`) admits at least one feasible `k`-TSPP solution. -/
theorem exists_isKTSPPSolution {V : Type*} [Fintype V] {k : ℕ} (I : KTSPPInstance V k) :
    ∃ paths : Fin k → List V, IsKTSPPSolution I.src I.dst paths := by
  classical
  let i0 : Fin k := ⟨0, I.hk⟩
  let paths : Fin k → List V := fun i ↦
    if i = i0 then I.src i :: (Finset.univ.toList ++ [I.dst i]) else [I.src i, I.dst i]
  refine ⟨paths, fun i ↦ ?_, fun i ↦ ?_, fun v ↦ ?_⟩
  · dsimp only [paths]; split_ifs <;> rfl
  · dsimp only [paths]; split_ifs
    · rw [List.getLast?_cons_of_ne_nil
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    · simp
  · refine ⟨i0, ?_⟩
    simp only [paths, ↓reduceIte, List.mem_cons, List.mem_append, Finset.mem_toList,
      Finset.mem_univ, true_or, or_true]

private theorem expected_branching_arcCost_single {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) {s : V} {x : V × V → ℝ} {q : ℕ} {B : Fin q → Digraph V}
    {lam : Fin q → ℝ}
    (hB : ∀ j, IsRootedBranching (bidirectedComplete V) s (B j))
    (hlam_arc : ∀ u v,
      ∑ j ∈ @Finset.filter _ (fun j ↦ (B j).Adj u v) (Classical.decPred _)
        (Finset.univ : Finset (Fin q)), lam j ≤ x (u, v)) :
    ∑ j : Fin q, lam j * digraphArcCost c (B j) ≤ arcVecCost (bidirectedComplete V) c x := by
  classical
  rw [arcVecCost_eq_sum]
  have hL : ∑ j : Fin q, lam j * digraphArcCost c (B j) =
      ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e ↦ (bidirectedComplete V).Adj e.1 e.2),
        c e.1 e.2 * ∑ j ∈ (Finset.univ : Finset (Fin q)).filter (fun j ↦ (B j).Adj e.1 e.2),
          lam j := by
    calc
      ∑ j : Fin q, lam j * digraphArcCost c (B j)
        = ∑ j : Fin q, ∑ e ∈ (Finset.univ : Finset (V × V)).filter
              (fun e ↦ (bidirectedComplete V).Adj e.1 e.2),
            if (B j).Adj e.1 e.2 then lam j * c e.1 e.2 else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [digraphArcCost_eq_sum, Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ ⟨(hB j).le h, h⟩, fun h ↦ h.2⟩
      _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hL]
  exact Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (hlam_arc e.1 e.2) (hc e.1 e.2)

/-- **Lemma 7 (`lem:pathcost1`, `main.tex:383-395`)**: for each commodity `i`, the expected cost
of the `s_i`-`t_i` path `P_i` obtained from the sampled branching `B_i` is at most
`2 * c(x_i) - c(s_i, t_i)`. -/
theorem ktspp_warmup_expected_path_cost_le {V : Type*} [Fintype V] {c : V → V → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) {s t : V} {x : V × V → ℝ} {q : ℕ} {B : Fin q → Digraph V}
    {lam : Fin q → ℝ} {P : Fin q → List V}
    (hB : ∀ j, IsRootedBranching (bidirectedComplete V) s (B j))
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : Fin q, lam j = 1)
    (hlam_arc : ∀ u v,
      ∑ j ∈ @Finset.filter _ (fun j ↦ (B j).Adj u v) (Classical.decPred _)
        (Finset.univ : Finset (Fin q)), lam j ≤ x (u, v))
    (hP_cost : ∀ j, 0 < lam j → pathCost c (P j) ≤ 2 * digraphArcCost c (B j) - c s t) :
    ∑ j : Fin q, lam j * pathCost c (P j) ≤ 2 * arcVecCost (bidirectedComplete V) c x - c s t := by
  have h1 : ∑ j : Fin q, lam j * pathCost c (P j) ≤
      ∑ j : Fin q, lam j * (2 * digraphArcCost c (B j) - c s t) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hpos : 0 < lam j
    · exact mul_le_mul_of_nonneg_left (hP_cost j hpos) hpos.le
    · have h0 : lam j = 0 := le_antisymm (not_lt.1 hpos) (hlam_nn j)
      rw [h0, zero_mul, zero_mul]
  have h2 : ∑ j : Fin q, lam j * (2 * digraphArcCost c (B j) - c s t) =
      2 * (∑ j : Fin q, lam j * digraphArcCost c (B j)) - c s t := by
    calc
      ∑ j : Fin q, lam j * (2 * digraphArcCost c (B j) - c s t)
        = (∑ j : Fin q, 2 * (lam j * digraphArcCost c (B j))) -
            ∑ j : Fin q, lam j * c s t := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * (∑ j : Fin q, lam j * digraphArcCost c (B j)) - (∑ j : Fin q, lam j) * c s t := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * (∑ j : Fin q, lam j * digraphArcCost c (B j)) - c s t := by
            rw [hlam_sum, one_mul]
  have h3 := expected_branching_arcCost_single hc hB hlam_arc
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 8 (`main.tex:399-401`)**: under independent branching sampling in Algorithm 2, the
expected minimum `T'`-rooted spanning forest cost is at most `e⁻¹ * OPT_LP`. -/
theorem ktspp_warmup_expected_forest_cost_le {k : ℕ} (hk : 0 < k) {c : V → V → ℝ}
    (hc : IsPseudometric c) {s t : Fin k → V} {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ}
    (hLP : IsLPFeasible s t x z)
    {q : Fin k → ℕ} {B : ∀ i : Fin k, Fin (q i) → Digraph V} {lam : ∀ i : Fin k, Fin (q i) → ℝ}
    (hlam_nn : ∀ i j, 0 ≤ lam i j) (hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1)
    (hlam_cov : ∀ i v,
      rootConnectivity (bidirectedComplete V) (s i) (x i) v ≤
        ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter
          (fun j ↦ v ∈ branchingVerts (s i) (B i j)), lam i j) :
    (∑ ω : ∀ i : Fin k, Fin (q i),
        (Cslib.Probability.PMF.pi (fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)) ω).toReal
          * minRootedForestCost ⊤ (edgeCostOfMetric c hc)
              (terminalSet s t ∪ Finset.univ.biUnion fun i ↦ branchingVerts (s i) (B i (ω i)))) ≤
      Real.exp (-1) * lpObj c x := by
  classical
  let T := terminalSet s t
  have hT_ne : T.Nonempty := ⟨s ⟨0, hk⟩, mem_terminalSet.2 (Or.inl ⟨⟨0, hk⟩, rfl⟩)⟩
  let p : ∀ i : Fin k, PMF (Fin (q i)) := fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)
  let S : ∀ i : Fin k, Fin (q i) → Finset V := fun i j ↦ branchingVerts (s i) (B i j)
  have hbr := expected_minRootedForestCost_of_pi hk (edgeCostOfMetric_nonneg c hc) hT_ne p S
    (γ := 1) (by
      intro v hvT
      rw [← hLP.cover_nonterm v hvT]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hz := (z_le_rootConnectivity hLP i hvT).trans (hlam_cov i v)
      have heq : ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ v ∈ S i j),
            (p i j).toReal =
          ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ v ∈ S i j), lam i j :=
        Finset.sum_congr rfl fun j _ ↦ pmfOfWeights_toReal (lam i) (hlam_nn i) (hlam_sum i) j
      linarith)
  have hcT_le := minRootedForestCost_le_lpObj hk hc hLP
  exact hbr.trans (mul_le_mul_of_nonneg_left hcT_le (Real.exp_pos (-1)).le)

/-- **Warmup Algorithm 2 guarantee (`main.tex:370-411`)**: given a feasible `(LP-kTSPP)` solution
`(x, z)` with `(1 - τ) * lpObj c x = Δ`, Algorithm 2 yields a finitely-supported `PMF` over
feasible `k`-TSPP solutions of expected cost at most `(1 + τ + 2 e⁻¹) * lpObj c x`. -/
theorem ktspp_warmup_approx {k : ℕ} (I : KTSPPInstance V k)
    (hdist : DistinctEndpoints I.src I.dst)
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible I.src I.dst x z)
    {τ : ℝ} (hτ : (1 - τ) * lpObj I.cost x = directCost I.cost I.src I.dst) :
    ∃ μ : PMF (Fin k → List V),
      μ.support.Finite ∧
      (∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol) ∧
      (∑' sol : Fin k → List V, (μ sol).toReal * ktsppCost I.cost sol) ≤
        (1 + τ + 2 * Real.exp (-1)) * lpObj I.cost x := by
  classical
  have hc := I.isPseudometric
  obtain ⟨sol₀, hsol₀⟩ := exists_isKTSPPSolution I
  have hdecomp : ∀ i : Fin k,
      ∃ (q : ℕ) (B : Fin q → Digraph V) (lam : Fin q → ℝ),
        (∀ j, IsRootedBranching (bidirectedComplete V) (I.src i) (B j)) ∧
        (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin q, lam j = 1) ∧
        (∀ u v, ∑ j ∈ Finset.univ.filter (fun j ↦ (B j).Adj u v), lam j ≤ x i (u, v)) ∧
        (∀ v, rootConnectivity (bidirectedComplete V) (I.src i) (x i) v ≤
          ∑ j ∈ Finset.univ.filter (fun j ↦ v ∈ branchingVerts (I.src i) (B j)), lam j) :=
    fun i ↦ exists_branching_decomposition_of_preflow (isPreflow_of_isLPFeasible hLP i)
      (fun v _ ↦ rootConnectivity_le_one hLP i v)
  let q : Fin k → ℕ := fun i ↦ (hdecomp i).choose
  let B : ∀ i : Fin k, Fin (q i) → Digraph V := fun i ↦ (hdecomp i).choose_spec.choose
  let lam : ∀ i : Fin k, Fin (q i) → ℝ := fun i ↦ (hdecomp i).choose_spec.choose_spec.choose
  have hB : ∀ i j, IsRootedBranching (bidirectedComplete V) (I.src i) (B i j) :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.1
  have hlam_nn : ∀ i j, 0 ≤ lam i j :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.1
  have hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1 :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.1
  have hlam_arc : ∀ i u v,
      ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ (B i j).Adj u v), lam i j ≤
        x i (u, v) :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hlam_cov : ∀ i v,
      rootConnectivity (bidirectedComplete V) (I.src i) (x i) v ≤
        ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter
          (fun j ↦ v ∈ branchingVerts (I.src i) (B i j)), lam i j :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.2.2
  have hpos_reach : ∀ (i : Fin k) (j : Fin (q i)), 0 < lam i j →
      I.dst i ∈ branchingVerts (I.src i) (B i j) := by
    intro i j hj
    by_contra hnot
    have hcov_t : 1 ≤ ∑ l ∈ (Finset.univ : Finset (Fin (q i))).filter
        (fun l ↦ I.dst i ∈ branchingVerts (I.src i) (B i l)), lam i l := by
      rw [← rootConnectivity_dst_eq_one hdist hLP i]
      exact hlam_cov i (I.dst i)
    have hsub : (Finset.univ : Finset (Fin (q i))).filter
        (fun l ↦ I.dst i ∈ branchingVerts (I.src i) (B i l)) ⊆ Finset.univ.erase j := by
      intro l hl
      exact Finset.mem_erase.2 ⟨fun hEq ↦ hnot (hEq ▸ (Finset.mem_filter.1 hl).2),
        Finset.mem_univ _⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ ↦ hlam_nn i l)
    have her : ∑ l ∈ (Finset.univ : Finset (Fin (q i))).erase j, lam i l = 1 - lam i j := by
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (q i))) (lam i) (Finset.mem_univ j),
        hlam_sum i]
    linarith
  have hP_ex : ∀ (i : Fin k) (j : Fin (q i)), 0 < lam i j →
      ∃ P : List V, P.head? = some (I.src i) ∧ P.getLast? = some (I.dst i) ∧
        (∀ v, v ∈ P ↔ v ∈ branchingVerts (I.src i) (B i j)) ∧
        pathCost I.cost P ≤ 2 * digraphArcCost I.cost (B i j) - I.cost (I.src i) (I.dst i) :=
    fun i j hj ↦ branching_to_path hc (hB i j) (hpos_reach i j hj)
  let P : ∀ i : Fin k, Fin (q i) → List V := fun i j ↦
    if h : 0 < lam i j then (hP_ex i j h).choose else [I.src i, I.dst i]
  have hP_head : ∀ i j, (P i j).head? = some (I.src i) := by
    intro i j; dsimp only [P]; split_ifs with h
    · exact (hP_ex i j h).choose_spec.1
    · rfl
  have hP_last : ∀ i j, (P i j).getLast? = some (I.dst i) := by
    intro i j; dsimp only [P]; split_ifs with h
    · exact (hP_ex i j h).choose_spec.2.1
    · simp
  have hP_verts : ∀ i j, 0 < lam i j →
      ∀ v, v ∈ P i j ↔ v ∈ branchingVerts (I.src i) (B i j) := fun i j h ↦ by
    have hEq : P i j = (hP_ex i j h).choose := by simp [P, h]
    rw [hEq]; exact (hP_ex i j h).choose_spec.2.2.1
  have hP_cost : ∀ i j, 0 < lam i j →
      pathCost I.cost (P i j) ≤ 2 * digraphArcCost I.cost (B i j) - I.cost (I.src i) (I.dst i) :=
    fun i j h ↦ by
      have hEq : P i j = (hP_ex i j h).choose := by simp [P, h]
      rw [hEq]; exact (hP_ex i j h).choose_spec.2.2.2
  let p : ∀ i : Fin k, PMF (Fin (q i)) := fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)
  let piP : PMF (∀ i : Fin k, Fin (q i)) := Cslib.Probability.PMF.pi p
  let T' : (∀ i : Fin k, Fin (q i)) → Finset V := fun ω ↦
    terminalSet I.src I.dst ∪ Finset.univ.biUnion fun i ↦ branchingVerts (I.src i) (B i (ω i))
  have hT'_ne : ∀ ω, (T' ω).Nonempty := fun ω ↦
    ⟨I.src ⟨0, I.hk⟩, Finset.mem_union_left _ (mem_terminalSet.2 (Or.inl ⟨⟨0, I.hk⟩, rfl⟩))⟩
  have hsol_ex : ∀ ω : ∀ i : Fin k, Fin (q i), (∀ i, 0 < lam i (ω i)) →
      ∃ sol : Fin k → List V, IsKTSPPSolution I.src I.dst sol ∧
        ktsppCost I.cost sol ≤
          (∑ i : Fin k, pathCost I.cost (P i (ω i))) +
          2 * minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω) := by
    intro ω hω
    have : Nonempty V := ⟨I.src ⟨0, I.hk⟩⟩
    obtain ⟨F, hFmin⟩ := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph V))
      (edgeCostOfMetric I.cost hc)
      (exists_isRootedSpanningForest_of_connected SimpleGraph.connected_top (hT'_ne ω))
    have hT'_eq : T' ω = Finset.univ.filter (fun v : V ↦ ∃ i : Fin k, v ∈ P i (ω i)) := by
      ext v
      simp only [T', Finset.mem_union, mem_terminalSet, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_filter]
      constructor
      · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hi⟩)
        · exact ⟨i, List.mem_of_mem_head? (hP_head i (ω i))⟩
        · exact ⟨i, List.mem_of_mem_getLast? (hP_last i (ω i))⟩
        · exact ⟨i, (hP_verts i (ω i) (hω i) v).2 hi⟩
      · rintro ⟨i, hi⟩
        exact Or.inr ⟨i, (hP_verts i (ω i) (hω i) v).1 hi⟩
    have hF' : IsRootedSpanningForest ⊤
        (Finset.univ.filter fun v : V ↦ ∃ i : Fin k, v ∈ P i (ω i)) F := hT'_eq ▸ hFmin.isForest
    obtain ⟨sol, hsol, hcost⟩ := graft_forest_into_paths hc (fun i ↦ hP_head i (ω i))
      (fun i ↦ hP_last i (ω i)) hF'
    rw [ktsppCost_eq_sum I.cost (fun i ↦ P i (ω i)), hFmin.forestCost_eq] at hcost
    exact ⟨sol, hsol, hcost⟩
  let solOf : (∀ i : Fin k, Fin (q i)) → (Fin k → List V) := fun ω ↦
    if h : ∀ i, 0 < lam i (ω i) then (hsol_ex ω h).choose else sol₀
  have hsolOf_feas : ∀ ω, IsKTSPPSolution I.src I.dst (solOf ω) := by
    intro ω; dsimp only [solOf]; split_ifs with h
    · exact (hsol_ex ω h).choose_spec.1
    · exact hsol₀
  have hpi_pos : ∀ ω, piP ω ≠ 0 → ∀ i, 0 < lam i (ω i) := by
    intro ω hne i
    have hpi_eq : piP ω = ∏ j : Fin k, p j (ω j) := Cslib.Probability.PMF.pi_apply p ω
    have hpi_i : p i (ω i) ≠ 0 := fun h0 ↦
      hne (by rw [hpi_eq]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hlam_ne : lam i (ω i) ≠ 0 := by
      intro h0
      have htr : (p i (ω i)).toReal = 0 := by
        dsimp only [p]; rw [pmfOfWeights_toReal, h0]
      rcases (ENNReal.toReal_eq_zero_iff (p i (ω i))).1 htr with h | h
      · exact hpi_i h
      · exact (p i).apply_ne_top (ω i) h
    exact lt_of_le_of_ne (hlam_nn i (ω i)) (Ne.symm hlam_ne)
  let μ : PMF (Fin k → List V) := piP.map solOf
  have hsupp_fin : μ.support.Finite := by
    refine (Set.finite_range solOf).subset fun sol hsol ↦ ?_
    rw [PMF.mem_support_iff] at hsol
    by_contra hnot
    apply hsol
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun ω _ ↦ by
      have hne : sol ≠ solOf ω := fun h ↦ hnot ⟨ω, h.symm⟩
      simp [hne]
  have hsupp_feas : ∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol := by
    intro sol hsol
    rw [PMF.mem_support_iff] at hsol
    by_contra hnot
    apply hsol
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun ω _ ↦ by
      have hne : sol ≠ solOf ω := fun h ↦ hnot (h ▸ hsolOf_feas ω)
      simp [hne]
  refine ⟨μ, hsupp_fin, hsupp_feas, ?_⟩
  rw [tsum_map_mul_eq_sum piP solOf (ktsppCost I.cost)]
  have hpoint : ∀ ω : ∀ i : Fin k, Fin (q i),
      (piP ω).toReal * ktsppCost I.cost (solOf ω) ≤
      (piP ω).toReal * ((∑ i : Fin k, pathCost I.cost (P i (ω i))) +
        2 * minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω)) := by
    intro ω
    by_cases h0 : piP ω = 0
    · simp [h0]
    · have hpos := hpi_pos ω h0
      have hEq : solOf ω = (hsol_ex ω hpos).choose := by simp [solOf, hpos]
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (hsol_ex ω hpos).choose_spec.2 ENNReal.toReal_nonneg
  have hpath_exp : (∑ ω, (piP ω).toReal * ∑ i : Fin k, pathCost I.cost (P i (ω i))) ≤
      2 * lpObj I.cost x - directCost I.cost I.src I.dst := by
    rw [Cslib.Probability.PMF.sum_pi_mul_sum p (fun i j ↦ pathCost I.cost (P i j)),
      lpObj_eq_sum, directCost_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hEq : ∑ j : Fin (q i), (p i j).toReal * pathCost I.cost (P i j) =
        ∑ j : Fin (q i), lam i j * pathCost I.cost (P i j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pmfOfWeights_toReal]
    rw [hEq]
    exact ktspp_warmup_expected_path_cost_le hc.nonneg (hB i) (hlam_nn i) (hlam_sum i)
      (hlam_arc i) (hP_cost i)
  have hfor_exp := ktspp_warmup_expected_forest_cost_le I.hk hc hLP hlam_nn hlam_sum hlam_cov
  calc
    ∑ ω, (piP ω).toReal * ktsppCost I.cost (solOf ω)
      ≤ ∑ ω, (piP ω).toReal * ((∑ i : Fin k, pathCost I.cost (P i (ω i))) +
          2 * minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω)) :=
          Finset.sum_le_sum fun ω _ ↦ hpoint ω
    _ = (∑ ω, (piP ω).toReal * ∑ i : Fin k, pathCost I.cost (P i (ω i))) +
        2 * (∑ ω, (piP ω).toReal *
          minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 : ℝ),
            mul_assoc, ← Finset.mul_sum]
    _ ≤ (2 * lpObj I.cost x - directCost I.cost I.src I.dst) +
        2 * (Real.exp (-1) * lpObj I.cost x) := by linarith [hpath_exp, hfor_exp]
    _ = (1 + τ + 2 * Real.exp (-1)) * lpObj I.cost x := by linarith [hτ]

/-- **Lemma 9 (`lem:simple`, `main.tex:414-419`)**: doubling a minimum-cost `T`-rooted spanning
forest and grafting into the direct edges `[s_i, t_i]` produces a feasible `k`-TSPP solution of
cost at most `(3 - τ) * lpObj c x`. -/
theorem ktspp_simple_approx {k : ℕ} (I : KTSPPInstance V k)
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible I.src I.dst x z)
    {τ : ℝ} (hτ : (1 - τ) * lpObj I.cost x = directCost I.cost I.src I.dst) :
    ∃ sol : Fin k → List V, IsKTSPPSolution I.src I.dst sol ∧
      ktsppCost I.cost sol ≤ (3 - τ) * lpObj I.cost x := by
  classical
  have hc := I.isPseudometric
  let T := terminalSet I.src I.dst
  have hT_ne : T.Nonempty := ⟨I.src ⟨0, I.hk⟩, mem_terminalSet.2 (Or.inl ⟨⟨0, I.hk⟩, rfl⟩)⟩
  have : Nonempty V := ⟨I.src ⟨0, I.hk⟩⟩
  obtain ⟨F, hFmin⟩ := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph V))
    (edgeCostOfMetric I.cost hc)
    (exists_isRootedSpanningForest_of_connected SimpleGraph.connected_top hT_ne)
  let basePaths : Fin k → List V := fun i ↦ [I.src i, I.dst i]
  have hT_eq : T = Finset.univ.filter (fun v : V ↦ ∃ i : Fin k, v ∈ basePaths i) := by
    ext v
    simp only [T, mem_terminalSet, Finset.mem_filter, Finset.mem_univ, true_and, basePaths,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  have hF' : IsRootedSpanningForest ⊤
      (Finset.univ.filter fun v : V ↦ ∃ i : Fin k, v ∈ basePaths i) F := hT_eq ▸ hFmin.isForest
  obtain ⟨sol, hsol, hcost⟩ := graft_forest_into_paths hc (s := I.src) (t := I.dst) (P := basePaths)
    (fun _ ↦ rfl) (fun _ ↦ by simp [basePaths]) hF'
  have hbase_cost : ktsppCost I.cost basePaths = directCost I.cost I.src I.dst := by
    rw [ktsppCost_eq_sum, directCost_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [basePaths]
  have hcT_le := minRootedForestCost_le_lpObj I.hk hc hLP
  rw [hbase_cost, hFmin.forestCost_eq] at hcost
  refine ⟨sol, hsol, ?_⟩
  linarith

/-- **Better-of-two warmup guarantee (`main.tex:421-422`)**: choosing the better of Algorithm 2
and the simple algorithm of Lemma 9 yields expected cost at most `(2 + e⁻¹) * lpObj c x`
(`< 2.368 * lpObj c x`). -/
theorem ktspp_better_of_two_approx {k : ℕ} (I : KTSPPInstance V k)
    (hdist : DistinctEndpoints I.src I.dst)
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible I.src I.dst x z) :
    ∃ μ : PMF (Fin k → List V),
      μ.support.Finite ∧
      (∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol) ∧
      (∑' sol : Fin k → List V, (μ sol).toReal * ktsppCost I.cost sol) ≤
        (2 + Real.exp (-1)) * lpObj I.cost x := by
  classical
  obtain ⟨τ, _, _, hτ⟩ := exists_tau_of_lp I.isPseudometric hdist hLP
  have hobj_nn : 0 ≤ lpObj I.cost x := lpObj_nonneg I.isPseudometric.nonneg hLP.x_nonneg
  by_cases hcase : 1 + τ + 2 * Real.exp (-1) ≤ 3 - τ
  · obtain ⟨μ, hfin, hsupp, hexp⟩ := ktspp_warmup_approx I hdist hLP hτ
    refine ⟨μ, hfin, hsupp, hexp.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hobj_nn
  · push Not at hcase
    obtain ⟨sol, hsol, hcost⟩ := ktspp_simple_approx I hLP hτ
    refine ⟨PMF.pure sol, by simp, fun s hs ↦ by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hs; rwa [hs], ?_⟩
    rw [tsum_eq_single sol (fun s hs ↦ by simp [PMF.pure_apply, hs])]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    exact hcost.trans (mul_le_mul_of_nonneg_right (by linarith) hobj_nn)

end WarmupAndSimpleAlgorithms

section FinalKTSPPAlgorithm

/-- Coin-flip probability weights on `Option (Fin q)` in Algorithm 3 (`main.tex:438`):
`some j` has weight `γ * lam j` (use branching `j`), and `none` has weight `1 - γ` (direct edge). -/
@[expose] def coinFlipWeights {q : ℕ} (γ : ℝ) (lam : Fin q → ℝ) : Option (Fin q) → ℝ
  | none => 1 - γ
  | some j => γ * lam j

theorem coinFlipWeights_nonneg {q : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {lam : Fin q → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (a : Option (Fin q)) :
    0 ≤ coinFlipWeights γ lam a := by
  cases a with
  | none => dsimp [coinFlipWeights]; linarith
  | some j => exact mul_nonneg hγ0 (hlam_nn j)

theorem coinFlipWeights_sum {q : ℕ} (γ : ℝ) {lam : Fin q → ℝ}
    (hlam_sum : ∑ j : Fin q, lam j = 1) :
    ∑ a : Option (Fin q), coinFlipWeights γ lam a = 1 := by
  rw [Fintype.sum_option]
  dsimp [coinFlipWeights]
  rw [← Finset.mul_sum, hlam_sum]
  ring

/-- **Lemma 10 (`lem:pathcost2`, `main.tex:445-460`)**: under Algorithm 3's coin-flip sampling
with bias `γ ∈ [0, 1]`, the expected total path cost `E[∑ i, c(P_i)]` is at most
`(1 - τ + 2 γ τ) * OPT_LP`. -/
theorem ktspp_final_expected_path_cost_le {V : Type*} [Fintype V] {k : ℕ} {c : V → V → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) {s t : Fin k → V} {x : Fin k → V × V → ℝ}
    {q : Fin k → ℕ} {B : ∀ i : Fin k, Fin (q i) → Digraph V} {lam : ∀ i : Fin k, Fin (q i) → ℝ}
    {P : ∀ i : Fin k, Option (Fin (q i)) → List V}
    {γ τ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hτ : (1 - τ) * lpObj c x = directCost c s t)
    (hB : ∀ i j, IsRootedBranching (bidirectedComplete V) (s i) (B i j))
    (hlam_nn : ∀ i j, 0 ≤ lam i j) (hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1)
    (hlam_arc : ∀ i u v,
      ∑ j ∈ @Finset.filter _ (fun j ↦ (B i j).Adj u v) (Classical.decPred _)
        (Finset.univ : Finset (Fin (q i))), lam i j ≤ x i (u, v))
    (hP_some : ∀ i j, 0 < lam i j →
      pathCost c (P i (some j)) ≤ 2 * digraphArcCost c (B i j) - c (s i) (t i))
    (hP_none : ∀ i, pathCost c (P i none) = c (s i) (t i)) :
    (∑ ω : ∀ i : Fin k, Option (Fin (q i)),
        (Cslib.Probability.PMF.pi (fun i ↦ pmfOfWeights (coinFlipWeights γ (lam i))
          (coinFlipWeights_nonneg hγ0 hγ1 (hlam_nn i))
          (coinFlipWeights_sum γ (hlam_sum i))) ω).toReal *
          ∑ i : Fin k, pathCost c (P i (ω i))) ≤
      (1 - τ + 2 * γ * τ) * lpObj c x := by
  classical
  let p : ∀ i : Fin k, PMF (Option (Fin (q i))) := fun i ↦
    pmfOfWeights (coinFlipWeights γ (lam i))
      (coinFlipWeights_nonneg hγ0 hγ1 (hlam_nn i)) (coinFlipWeights_sum γ (hlam_sum i))
  rw [Cslib.Probability.PMF.sum_pi_mul_sum p (fun i a ↦ pathCost c (P i a))]
  have hsingle : ∀ i : Fin k,
      ∑ a : Option (Fin (q i)), (p i a).toReal * pathCost c (P i a) ≤
        2 * γ * arcVecCost (bidirectedComplete V) c (x i) + (1 - 2 * γ) * c (s i) (t i) := by
    intro i
    rw [Fintype.sum_option]
    have hnone : (p i none).toReal * pathCost c (P i none) = (1 - γ) * c (s i) (t i) := by
      rw [pmfOfWeights_toReal, hP_none i]; rfl
    have hsome : ∑ j : Fin (q i), (p i (some j)).toReal * pathCost c (P i (some j)) =
        γ * ∑ j : Fin (q i), lam i j * pathCost c (P i (some j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pmfOfWeights_toReal]; dsimp [coinFlipWeights]; ring
    have hlem7 := ktspp_warmup_expected_path_cost_le hc (hB i) (hlam_nn i) (hlam_sum i)
      (hlam_arc i) (hP_some i)
    have hmul := mul_le_mul_of_nonneg_left hlem7 hγ0
    linarith
  calc
    ∑ i : Fin k, ∑ a : Option (Fin (q i)), (p i a).toReal * pathCost c (P i a)
      ≤ ∑ i : Fin k, (2 * γ * arcVecCost (bidirectedComplete V) c (x i) +
          (1 - 2 * γ) * c (s i) (t i)) := Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = 2 * γ * lpObj c x + (1 - 2 * γ) * directCost c s t := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, lpObj_eq_sum,
            directCost_eq_sum]
    _ = (1 - τ + 2 * γ * τ) * lpObj c x := by
          rw [← hτ]; ring

/-- **Lemma 11 (repaired, `main.tex:463-470`)**: under Algorithm 3's coin-flip sampling with bias
`γ ∈ [0, 1]`, the expected minimum `T'`-rooted spanning forest cost is at most
`e^{-γ} * OPT_LP` (restoring the omitted `OPT_LP` factor in `main.tex:464`). -/
theorem ktspp_final_expected_forest_cost_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 0 < k) {c : V → V → ℝ} (hc : IsPseudometric c) {s t : Fin k → V}
    {x : Fin k → V × V → ℝ} {z : Fin k → V → ℝ} (hLP : IsLPFeasible s t x z)
    {q : Fin k → ℕ} {B : ∀ i : Fin k, Fin (q i) → Digraph V} {lam : ∀ i : Fin k, Fin (q i) → ℝ}
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlam_nn : ∀ i j, 0 ≤ lam i j) (hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1)
    (hlam_cov : ∀ i v,
      rootConnectivity (bidirectedComplete V) (s i) (x i) v ≤
        ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter
          (fun j ↦ v ∈ branchingVerts (s i) (B i j)), lam i j) :
    (∑ ω : ∀ i : Fin k, Option (Fin (q i)),
        (Cslib.Probability.PMF.pi (fun i ↦ pmfOfWeights (coinFlipWeights γ (lam i))
          (coinFlipWeights_nonneg hγ0 hγ1 (hlam_nn i))
          (coinFlipWeights_sum γ (hlam_sum i))) ω).toReal *
          minRootedForestCost ⊤ (edgeCostOfMetric c hc)
            (terminalSet s t ∪ Finset.univ.biUnion fun i ↦
              match ω i with
              | none => ({s i, t i} : Finset V)
              | some j => branchingVerts (s i) (B i j))) ≤
      Real.exp (-γ) * lpObj c x := by
  classical
  let T := terminalSet s t
  have hT_ne : T.Nonempty := ⟨s ⟨0, hk⟩, mem_terminalSet.2 (Or.inl ⟨⟨0, hk⟩, rfl⟩)⟩
  let p : ∀ i : Fin k, PMF (Option (Fin (q i))) := fun i ↦
    pmfOfWeights (coinFlipWeights γ (lam i))
      (coinFlipWeights_nonneg hγ0 hγ1 (hlam_nn i)) (coinFlipWeights_sum γ (hlam_sum i))
  let S : ∀ i : Fin k, Option (Fin (q i)) → Finset V := fun i a ↦
    match a with | none => {s i, t i} | some j => branchingVerts (s i) (B i j)
  have hbr := expected_minRootedForestCost_of_pi hk (edgeCostOfMetric_nonneg c hc) hT_ne p S
    (γ := γ) (by
      intro v hvT
      have hsum_z : ∑ i : Fin k, γ * z i v = γ := by
        rw [← Finset.mul_sum, hLP.cover_nonterm v hvT, mul_one]
      rw [← hsum_z]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hv_not_none : v ∉ ({s i, t i} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hvT (mem_terminalSet.2 (Or.inl ⟨i, h.symm⟩)),
          fun h ↦ hvT (mem_terminalSet.2 (Or.inr ⟨i, h.symm⟩))⟩
      have hcov_i : ∑ a ∈ (Finset.univ : Finset (Option (Fin (q i)))).filter (fun a ↦ v ∈ S i a),
            (p i a).toReal =
          γ * ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter
            (fun j ↦ v ∈ branchingVerts (s i) (B i j)), lam i j := by
        rw [Finset.sum_filter, Fintype.sum_option]
        simp only [S, hv_not_none, ↓reduceIte, zero_add]
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [pmfOfWeights_toReal]; rfl
        · ring
      rw [hcov_i]
      exact mul_le_mul_of_nonneg_left ((z_le_rootConnectivity hLP i hvT).trans (hlam_cov i v)) hγ0)
  have hcT_le := minRootedForestCost_le_lpObj hk hc hLP
  exact hbr.trans (mul_le_mul_of_nonneg_left hcT_le (Real.exp_pos (-γ)).le)

/-- **Theorem 1 (`thm:ktspp`, distinct endpoints, randomized `PMF` form, `main.tex:141-143`)**:
for any `k`-TSPP instance with distinct endpoints, Algorithm 3 produces a finitely-supported
`PMF (Fin k → List V)` supported entirely on feasible `k`-TSPP solutions whose expected cost is at
most `(1 + 2 e^{-1/2}) * ktsppCost I.cost solOpt` for every feasible solution `solOpt`. -/
theorem ktspp_randomized_approx_distinct {V : Type*} [Fintype V] {k : ℕ} (I : KTSPPInstance V k)
    (hdist : DistinctEndpoints I.src I.dst) :
    ∃ μ : PMF (Fin k → List V),
      μ.support.Finite ∧
      (∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol) ∧
      ∀ solOpt : Fin k → List V, IsKTSPPSolution I.src I.dst solOpt →
        (∑' sol : Fin k → List V, (μ sol).toReal * ktsppCost I.cost sol) ≤
          (1 + 2 * Real.exp (-(1 / 2 : ℝ))) * ktsppCost I.cost solOpt := by
  classical
  have hc := I.isPseudometric
  obtain ⟨sol₀, hsol₀⟩ := exists_isKTSPPSolution I
  obtain ⟨x₀, z₀, hLP₀, _⟩ := exists_lpFeasible_of_ktspp hc hdist hsol₀
  obtain ⟨xStar, zStar, hLP, hopt⟩ := exists_opt_lp_solution hc.nonneg ⟨x₀, z₀, hLP₀⟩
  obtain ⟨τ, _, hτ1, hτ⟩ := exists_tau_of_lp hc hdist hLP
  let γ : ℝ := ktsppGamma τ
  obtain ⟨hγ0, hγ1⟩ := ktsppGamma_mem_Icc hτ1
  have hdecomp : ∀ i : Fin k,
      ∃ (q : ℕ) (B : Fin q → Digraph V) (lam : Fin q → ℝ),
        (∀ j, IsRootedBranching (bidirectedComplete V) (I.src i) (B j)) ∧
        (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin q, lam j = 1) ∧
        (∀ u v, ∑ j ∈ Finset.univ.filter (fun j ↦ (B j).Adj u v), lam j ≤ xStar i (u, v)) ∧
        (∀ v, rootConnectivity (bidirectedComplete V) (I.src i) (xStar i) v ≤
          ∑ j ∈ Finset.univ.filter (fun j ↦ v ∈ branchingVerts (I.src i) (B j)), lam j) :=
    fun i ↦ exists_branching_decomposition_of_preflow (isPreflow_of_isLPFeasible hLP i)
      (fun v _ ↦ rootConnectivity_le_one hLP i v)
  let q : Fin k → ℕ := fun i ↦ (hdecomp i).choose
  let B : ∀ i : Fin k, Fin (q i) → Digraph V := fun i ↦ (hdecomp i).choose_spec.choose
  let lam : ∀ i : Fin k, Fin (q i) → ℝ := fun i ↦ (hdecomp i).choose_spec.choose_spec.choose
  have hB : ∀ i j, IsRootedBranching (bidirectedComplete V) (I.src i) (B i j) :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.1
  have hlam_nn : ∀ i j, 0 ≤ lam i j :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.1
  have hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1 :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.1
  have hlam_arc : ∀ i u v,
      ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ (B i j).Adj u v), lam i j ≤
        xStar i (u, v) :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hlam_cov : ∀ i v,
      rootConnectivity (bidirectedComplete V) (I.src i) (xStar i) v ≤
        ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter
          (fun j ↦ v ∈ branchingVerts (I.src i) (B i j)), lam i j :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.2.2
  have hpos_reach : ∀ (i : Fin k) (j : Fin (q i)), 0 < lam i j →
      I.dst i ∈ branchingVerts (I.src i) (B i j) := by
    intro i j hj
    by_contra hnot
    have hcov_t : 1 ≤ ∑ l ∈ (Finset.univ : Finset (Fin (q i))).filter
        (fun l ↦ I.dst i ∈ branchingVerts (I.src i) (B i l)), lam i l := by
      rw [← rootConnectivity_dst_eq_one hdist hLP i]
      exact hlam_cov i (I.dst i)
    have hsub : (Finset.univ : Finset (Fin (q i))).filter
        (fun l ↦ I.dst i ∈ branchingVerts (I.src i) (B i l)) ⊆ Finset.univ.erase j := by
      intro l hl
      exact Finset.mem_erase.2 ⟨fun hEq ↦ hnot (hEq ▸ (Finset.mem_filter.1 hl).2),
        Finset.mem_univ _⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ ↦ hlam_nn i l)
    have her : ∑ l ∈ (Finset.univ : Finset (Fin (q i))).erase j, lam i l = 1 - lam i j := by
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (q i))) (lam i) (Finset.mem_univ j),
        hlam_sum i]
    linarith
  have hP_ex : ∀ (i : Fin k) (j : Fin (q i)), 0 < lam i j →
      ∃ P : List V, P.head? = some (I.src i) ∧ P.getLast? = some (I.dst i) ∧
        (∀ v, v ∈ P ↔ v ∈ branchingVerts (I.src i) (B i j)) ∧
        pathCost I.cost P ≤ 2 * digraphArcCost I.cost (B i j) - I.cost (I.src i) (I.dst i) :=
    fun i j hj ↦ branching_to_path hc (hB i j) (hpos_reach i j hj)
  let P : ∀ i : Fin k, Option (Fin (q i)) → List V := fun i a ↦
    match a with
    | none => [I.src i, I.dst i]
    | some j => if h : 0 < lam i j then (hP_ex i j h).choose else [I.src i, I.dst i]
  have hP_head : ∀ i a, (P i a).head? = some (I.src i) := by
    intro i a; cases a with
    | none => rfl
    | some j =>
      dsimp only [P]; split_ifs with h
      · exact (hP_ex i j h).choose_spec.1
      · rfl
  have hP_last : ∀ i a, (P i a).getLast? = some (I.dst i) := by
    intro i a; cases a with
    | none => simp [P]
    | some j =>
      dsimp only [P]; split_ifs with h
      · exact (hP_ex i j h).choose_spec.2.1
      · simp
  have hP_some_cost : ∀ i j, 0 < lam i j →
      pathCost I.cost (P i (some j)) ≤
        2 * digraphArcCost I.cost (B i j) - I.cost (I.src i) (I.dst i) := fun i j h ↦ by
    have hEq : P i (some j) = (hP_ex i j h).choose := by simp [P, h]
    rw [hEq]; exact (hP_ex i j h).choose_spec.2.2.2
  have hP_none_cost : ∀ i, pathCost I.cost (P i none) = I.cost (I.src i) (I.dst i) := fun i ↦ by
    simp [P]
  let p : ∀ i : Fin k, PMF (Option (Fin (q i))) := fun i ↦
    pmfOfWeights (coinFlipWeights γ (lam i))
      (coinFlipWeights_nonneg hγ0 hγ1 (hlam_nn i)) (coinFlipWeights_sum γ (hlam_sum i))
  let piP : PMF (∀ i : Fin k, Option (Fin (q i))) := Cslib.Probability.PMF.pi p
  let T' : (∀ i : Fin k, Option (Fin (q i))) → Finset V := fun ω ↦
    terminalSet I.src I.dst ∪ Finset.univ.biUnion fun i ↦
      match ω i with
      | none => ({I.src i, I.dst i} : Finset V)
      | some j => branchingVerts (I.src i) (B i j)
  have hT'_ne : ∀ ω, (T' ω).Nonempty := fun ω ↦
    ⟨I.src ⟨0, I.hk⟩, Finset.mem_union_left _ (mem_terminalSet.2 (Or.inl ⟨⟨0, I.hk⟩, rfl⟩))⟩
  let validOutcome (ω : ∀ i : Fin k, Option (Fin (q i))) : Prop :=
    ∀ i, match ω i with | none => True | some j => 0 < lam i j
  have hsol_ex : ∀ ω, validOutcome ω →
      ∃ sol : Fin k → List V, IsKTSPPSolution I.src I.dst sol ∧
        ktsppCost I.cost sol ≤
          (∑ i : Fin k, pathCost I.cost (P i (ω i))) +
          2 * minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω) := by
    intro ω hω
    have : Nonempty V := ⟨I.src ⟨0, I.hk⟩⟩
    obtain ⟨F, hFmin⟩ := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph V))
      (edgeCostOfMetric I.cost hc)
      (exists_isRootedSpanningForest_of_connected SimpleGraph.connected_top (hT'_ne ω))
    have hT'_eq : T' ω = Finset.univ.filter (fun v : V ↦ ∃ i : Fin k, v ∈ P i (ω i)) := by
      ext v
      simp only [T', Finset.mem_union, mem_terminalSet, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_filter]
      constructor
      · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hi⟩)
        · exact ⟨i, List.mem_of_mem_head? (hP_head i (ω i))⟩
        · exact ⟨i, List.mem_of_mem_getLast? (hP_last i (ω i))⟩
        · refine ⟨i, ?_⟩
          have hωi := hω i
          cases hopt_i : ω i with
          | none =>
            rw [hopt_i] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp [P]
          | some j =>
            rw [hopt_i] at hi hωi
            have hEq : P i (some j) = (hP_ex i j hωi).choose := by simp [P, hωi]
            rw [hEq]; exact ((hP_ex i j hωi).choose_spec.2.2.1 v).2 hi
      · rintro ⟨i, hi⟩
        refine Or.inr ⟨i, ?_⟩
        have hωi := hω i
        cases hopt_i : ω i with
        | none =>
          rw [hopt_i] at hi
          simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> simp
        | some j =>
          rw [hopt_i] at hi hωi
          have hEq : P i (some j) = (hP_ex i j hωi).choose := by simp [P, hωi]
          rw [hEq] at hi
          exact ((hP_ex i j hωi).choose_spec.2.2.1 v).1 hi
    have hF' : IsRootedSpanningForest ⊤
        (Finset.univ.filter fun v : V ↦ ∃ i : Fin k, v ∈ P i (ω i)) F := hT'_eq ▸ hFmin.isForest
    obtain ⟨sol, hsol, hcost⟩ := graft_forest_into_paths hc (fun i ↦ hP_head i (ω i))
      (fun i ↦ hP_last i (ω i)) hF'
    rw [ktsppCost_eq_sum I.cost (fun i ↦ P i (ω i)), hFmin.forestCost_eq] at hcost
    exact ⟨sol, hsol, hcost⟩
  let solOf : (∀ i : Fin k, Option (Fin (q i))) → (Fin k → List V) := fun ω ↦
    if h : validOutcome ω then (hsol_ex ω h).choose else sol₀
  have hsolOf_feas : ∀ ω, IsKTSPPSolution I.src I.dst (solOf ω) := by
    intro ω; dsimp only [solOf]; split_ifs with h
    · exact (hsol_ex ω h).choose_spec.1
    · exact hsol₀
  have hpi_valid : ∀ ω, piP ω ≠ 0 → validOutcome ω := by
    intro ω hne i
    have hpi_eq : piP ω = ∏ j : Fin k, p j (ω j) := Cslib.Probability.PMF.pi_apply p ω
    have hpi_i : p i (ω i) ≠ 0 := fun h0 ↦
      hne (by rw [hpi_eq]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    cases hopt_i : ω i with
    | none => trivial
    | some j =>
      have hlam_ne : lam i j ≠ 0 := by
        intro h0
        have htr : (p i (some j)).toReal = 0 := by
          dsimp only [p]; rw [pmfOfWeights_toReal]; simp [coinFlipWeights, h0]
        rcases (ENNReal.toReal_eq_zero_iff (p i (some j))).1 htr with h | h
        · exact hpi_i (hopt_i.symm ▸ h)
        · exact (p i).apply_ne_top (some j) h
      exact lt_of_le_of_ne (hlam_nn i j) (Ne.symm hlam_ne)
  let μ : PMF (Fin k → List V) := piP.map solOf
  have hsupp_fin : μ.support.Finite := by
    refine (Set.finite_range solOf).subset fun sol hsol ↦ ?_
    rw [PMF.mem_support_iff] at hsol
    by_contra hnot
    apply hsol
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun ω _ ↦ by
      have hne : sol ≠ solOf ω := fun h ↦ hnot ⟨ω, h.symm⟩
      simp [hne]
  have hsupp_feas : ∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol := by
    intro sol hsol
    rw [PMF.mem_support_iff] at hsol
    by_contra hnot
    apply hsol
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun ω _ ↦ by
      have hne : sol ≠ solOf ω := fun h ↦ hnot (h ▸ hsolOf_feas ω)
      simp [hne]
  have hExp_lp : (∑' sol : Fin k → List V, (μ sol).toReal * ktsppCost I.cost sol) ≤
      (1 + 2 * Real.exp (-(1 / 2 : ℝ))) * lpObj I.cost xStar := by
    rw [tsum_map_mul_eq_sum piP solOf (ktsppCost I.cost)]
    have hpoint : ∀ ω, (piP ω).toReal * ktsppCost I.cost (solOf ω) ≤
        (piP ω).toReal * ((∑ i : Fin k, pathCost I.cost (P i (ω i))) +
          2 * minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω)) := by
      intro ω
      by_cases h0 : piP ω = 0
      · simp [h0]
      · have hv := hpi_valid ω h0
        have hEq : solOf ω = (hsol_ex ω hv).choose := by simp [solOf, hv]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (hsol_ex ω hv).choose_spec.2 ENNReal.toReal_nonneg
    have hlem10 := ktspp_final_expected_path_cost_le hc.nonneg hγ0 hγ1 hτ hB hlam_nn hlam_sum
      hlam_arc hP_some_cost hP_none_cost
    have hlem11 := ktspp_final_expected_forest_cost_le I.hk hc hLP hγ0 hγ1 hlam_nn hlam_sum hlam_cov
    have hratio := ktspp_final_ratio_le (τ := τ)
    have hobj_nn : 0 ≤ lpObj I.cost xStar := lpObj_nonneg hc.nonneg hLP.x_nonneg
    calc
      ∑ ω, (piP ω).toReal * ktsppCost I.cost (solOf ω)
        ≤ ∑ ω, (piP ω).toReal * ((∑ i : Fin k, pathCost I.cost (P i (ω i))) +
            2 * minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω)) :=
            Finset.sum_le_sum fun ω _ ↦ hpoint ω
      _ = (∑ ω, (piP ω).toReal * ∑ i : Fin k, pathCost I.cost (P i (ω i))) +
          2 * (∑ ω, (piP ω).toReal *
            minRootedForestCost ⊤ (edgeCostOfMetric I.cost hc) (T' ω)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 : ℝ),
              mul_assoc, ← Finset.mul_sum]
      _ ≤ (1 - τ + 2 * γ * τ) * lpObj I.cost xStar + 2 * (Real.exp (-γ) * lpObj I.cost xStar) := by
            linarith [hlem10, hlem11]
      _ = (1 - τ + 2 * γ * τ + 2 * Real.exp (-γ)) * lpObj I.cost xStar := by ring
      _ ≤ (1 + 2 * Real.exp (-(1 / 2 : ℝ))) * lpObj I.cost xStar :=
            mul_le_mul_of_nonneg_right hratio hobj_nn
  refine ⟨μ, hsupp_fin, hsupp_feas, fun solOpt hoptSol ↦ ?_⟩
  obtain ⟨xOpt, zOpt, hLPopt, hcostOpt⟩ := exists_lpFeasible_of_ktspp hc hdist hoptSol
  have hle_opt : lpObj I.cost xStar ≤ ktsppCost I.cost solOpt :=
    (hopt xOpt zOpt hLPopt).trans hcostOpt
  have hratio_nn : 0 ≤ 1 + 2 * Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.exp_pos (-(1 / 2 : ℝ))]
  exact hExp_lp.trans (mul_le_mul_of_nonneg_left hle_opt hratio_nn)

/-- **Theorem 1 (`thm:ktspp`, arbitrary endpoints, randomized form, `main.tex:100, 141-143`)**:
handles arbitrary (possibly coinciding) endpoints `(s_i, t_i)` via colocated vertex copies on
`V ⊕ Fin k ⊕ Fin k`. -/
theorem ktspp_randomized_approx {V : Type*} [Fintype V] {k : ℕ} (I : KTSPPInstance V k) :
    ∃ μ : PMF (Fin k → List V),
      μ.support.Finite ∧
      (∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol) ∧
      ∀ solOpt : Fin k → List V, IsKTSPPSolution I.src I.dst solOpt →
        (∑' sol : Fin k → List V, (μ sol).toReal * ktsppCost I.cost sol) ≤
          (1 + 2 * Real.exp (-(1 / 2 : ℝ))) * ktsppCost I.cost solOpt := by
  classical
  let W := V ⊕ Fin k ⊕ Fin k
  let π : W → V := fun w ↦ match w with
    | Sum.inl v => v
    | Sum.inr (Sum.inl i) => I.src i
    | Sum.inr (Sum.inr i) => I.dst i
  let I' : KTSPPInstance W k :=
    { cost := fun u v ↦ I.cost (π u) (π v)
      isPseudometric := I.isPseudometric.comp π
      hk := I.hk
      src := fun i ↦ Sum.inr (Sum.inl i)
      dst := fun i ↦ Sum.inr (Sum.inr i) }
  have hdist' : DistinctEndpoints I'.src I'.dst := by
    refine ⟨fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h),
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h),
      fun _ _ h ↦ by cases Sum.inr.inj h⟩
  obtain ⟨μW, hfinW, hsuppW, hexpW⟩ := ktspp_randomized_approx_distinct I' hdist'
  let proj : (Fin k → List W) → (Fin k → List V) := fun P i ↦ (P i).map π
  have hpathCost_map : ∀ L : List W, pathCost I'.cost L = pathCost I.cost (L.map π) := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b bs =>
        rw [List.map_cons, List.map_cons, pathCost_cons_cons, pathCost_cons_cons,
          ← List.map_cons, ih]
  have hproj_cost : ∀ P : Fin k → List W, ktsppCost I.cost (proj P) = ktsppCost I'.cost P := by
    intro P
    rw [ktsppCost_eq_sum, ktsppCost_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hpathCost_map (P i)).symm
  have hproj_feas : ∀ P : Fin k → List W, IsKTSPPSolution I'.src I'.dst P →
      IsKTSPPSolution I.src I.dst (proj P) := by
    intro P hP
    refine ⟨fun i ↦ by dsimp [proj]; rw [List.head?_map, hP.head i]; rfl,
      fun i ↦ by dsimp [proj]; rw [List.getLast?_map, hP.last i]; rfl,
      fun v ↦ ?_⟩
    obtain ⟨i, hi⟩ := hP.covers (Sum.inl v)
    exact ⟨i, List.mem_map.2 ⟨Sum.inl v, hi, rfl⟩⟩
  let μ : PMF (Fin k → List V) := μW.map proj
  let SW : Finset (Fin k → List W) := hfinW.toFinset
  have hmap_sum : ∀ sol : Fin k → List V, μ sol = ∑ P ∈ SW, if sol = proj P then μW P else 0 := by
    intro sol
    rw [PMF.map_apply]
    have hcongr : (∑' a : Fin k → List W, @ite _ (sol = proj a) (Classical.propDecidable _)
        (μW a) 0) = ∑' P : Fin k → List W, if sol = proj P then μW P else 0 := by
      congr 1; funext P; split_ifs <;> rfl
    rw [hcongr]
    exact tsum_eq_sum fun P hP ↦ by
      have hP0 : μW P = 0 := by
        have : P ∉ μW.support := fun h ↦ hP (hfinW.mem_toFinset.2 h)
        rwa [PMF.mem_support_iff, not_not] at this
      rw [hP0]
      split_ifs <;> rfl
  have hsupp_fin : μ.support.Finite := by
    refine (hfinW.image proj).subset fun sol hsol ↦ ?_
    rw [PMF.mem_support_iff] at hsol
    by_contra hnot
    apply hsol
    rw [hmap_sum]
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    have hne : sol ≠ proj P := fun h ↦ hnot ⟨P, hfinW.mem_toFinset.1 hP, h.symm⟩
    simp [hne]
  have hsupp_feas : ∀ sol ∈ μ.support, IsKTSPPSolution I.src I.dst sol := by
    intro sol hsol
    rw [PMF.mem_support_iff] at hsol
    by_contra hnot
    apply hsol
    rw [hmap_sum]
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    have hne : sol ≠ proj P := fun h ↦ hnot (h ▸ hproj_feas P (hsuppW P (hfinW.mem_toFinset.1 hP)))
    simp [hne]
  have htsum_push : (∑' sol : Fin k → List V, (μ sol).toReal * ktsppCost I.cost sol) =
      ∑' P : Fin k → List W, (μW P).toReal * ktsppCost I'.cost P := by
    let SV : Finset (Fin k → List V) := SW.image proj
    have hzeroV : ∀ sol, sol ∉ SV → (μ sol).toReal * ktsppCost I.cost sol = 0 := by
      intro sol hsol
      have h0 : μ sol = 0 := by
        rw [hmap_sum]
        refine Finset.sum_eq_zero fun P hP ↦ ?_
        have hne : sol ≠ proj P := fun h ↦ hsol (Finset.mem_image.2 ⟨P, hP, h.symm⟩)
        simp [hne]
      simp [h0]
    have hzeroW : ∀ P, P ∉ SW → (μW P).toReal * ktsppCost I'.cost P = 0 := by
      intro P hP
      have hP0 : μW P = 0 := by
        have : P ∉ μW.support := fun h ↦ hP (hfinW.mem_toFinset.2 h)
        rwa [PMF.mem_support_iff, not_not] at this
      simp [hP0]
    rw [tsum_eq_sum hzeroV, tsum_eq_sum hzeroW]
    have hterm : ∀ sol ∈ SV, (μ sol).toReal * ktsppCost I.cost sol =
        ∑ P ∈ SW.filter (fun P ↦ proj P = sol), (μW P).toReal * ktsppCost I'.cost P := by
      intro sol _
      rw [hmap_sum, ENNReal.toReal_sum (fun P _ ↦ by split_ifs <;> simp [μW.apply_ne_top]),
        Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      by_cases h : proj P = sol
      · rw [← h, hproj_cost P]; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_fiberwise_of_maps_to (fun P hP ↦ Finset.mem_image.2 ⟨P, hP, rfl⟩) _
  refine ⟨μ, hsupp_fin, hsupp_feas, fun solOpt hoptSol ↦ ?_⟩
  let solOptW : Fin k → List W := fun i ↦
    I'.src i :: ((solOpt i).map Sum.inl ++ [I'.dst i])
  have hoptW_feas : IsKTSPPSolution I'.src I'.dst solOptW := by
    refine ⟨fun _ ↦ rfl, fun i ↦ ?_, fun w ↦ ?_⟩
    · dsimp only [solOptW]
      rw [List.getLast?_cons_of_ne_nil
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    · rcases w with v | i | i
      · obtain ⟨j, hj⟩ := hoptSol.covers v
        exact ⟨j, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨v, hj, rfl⟩))⟩
      · exact ⟨i, List.mem_cons_self⟩
      · exact ⟨i, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)⟩
  have hoptW_cost : ktsppCost I'.cost solOptW = ktsppCost I.cost solOpt := by
    rw [ktsppCost_eq_sum, ktsppCost_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpathCost_map]
    have hmap : (solOptW i).map π = I.src i :: (solOpt i ++ [I.dst i]) := by
      simp [solOptW, π, I', List.map_map, Function.comp_def]
    rw [hmap]
    obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.1 (hoptSol.head i)
    obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.1 (hoptSol.last i)
    rw [htail, List.cons_append, pathCost_cons_cons, I.isPseudometric.self_eq_zero, zero_add,
      ← List.cons_append, ← htail, hinit]
    have hne : init ++ [I.dst i] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hne
    rw [ha, pathCost_append_singleton]
    have hlast_eq : (a :: as).getLast (List.cons_ne_nil a as) = I.dst i := by
      have hl : (a :: as).getLast? = some (I.dst i) := by rw [← ha, ← hinit]; exact hoptSol.last i
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a as), Option.some.injEq] at hl
      exact hl
    rw [hlast_eq, I.isPseudometric.self_eq_zero, add_zero]
  rw [htsum_push, ← hoptW_cost]
  exact hexpW solOptW hoptW_feas

/-- **Theorem 1 (`thm:ktspp`, deterministic existence corollary, arbitrary endpoints)**: every
`k`-TSPP instance admits a feasible `k`-TSPP solution of cost at most
`(1 + 2 e^{-1/2}) * ktsppCost I.cost solOpt` for every feasible solution `solOpt`. -/
theorem ktspp_deterministic_approx {V : Type*} [Fintype V] {k : ℕ} (I : KTSPPInstance V k) :
    ∃ sol : Fin k → List V, IsKTSPPSolution I.src I.dst sol ∧
      ∀ solOpt : Fin k → List V, IsKTSPPSolution I.src I.dst solOpt →
        ktsppCost I.cost sol ≤ (1 + 2 * Real.exp (-(1 / 2 : ℝ))) * ktsppCost I.cost solOpt := by
  classical
  obtain ⟨μ, hfin, hsupp, hexp⟩ := ktspp_randomized_approx I
  let S : Finset (Fin k → List V) := hfin.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨sol, hsol⟩ := μ.support_nonempty
    exact ⟨sol, hfin.mem_toFinset.2 hsol⟩
  obtain ⟨solMin, hmemMin, hmin⟩ := S.exists_min_image (ktsppCost I.cost) hS_ne
  refine ⟨solMin, hsupp solMin (hfin.mem_toFinset.1 hmemMin), fun solOpt hoptSol ↦ ?_⟩
  have hsum1 : ∑ s ∈ S, (μ s).toReal = 1 := by
    have henn : ∑ s ∈ S, μ s = 1 := by
      rw [← μ.tsum_coe]; symm
      exact tsum_eq_sum fun s hs ↦ by
        have hnot : s ∉ μ.support := fun h ↦ hs (hfin.mem_toFinset.2 h)
        rwa [PMF.mem_support_iff, not_not] at hnot
    rw [← ENNReal.toReal_sum (fun s _ ↦ μ.apply_ne_top s), henn, ENNReal.toReal_one]
  have htsum_eq : ∑' s : Fin k → List V, (μ s).toReal * ktsppCost I.cost s =
      ∑ s ∈ S, (μ s).toReal * ktsppCost I.cost s := by
    refine tsum_eq_sum fun s hs ↦ ?_
    have hnot : s ∉ μ.support := fun h ↦ hs (hfin.mem_toFinset.2 h)
    rw [PMF.mem_support_iff, not_not] at hnot
    simp [hnot]
  have hle_exp : ktsppCost I.cost solMin ≤ ∑ s ∈ S, (μ s).toReal * ktsppCost I.cost s := by
    calc
      ktsppCost I.cost solMin = (∑ s ∈ S, (μ s).toReal) * ktsppCost I.cost solMin := by
        rw [hsum1, one_mul]
      _ = ∑ s ∈ S, (μ s).toReal * ktsppCost I.cost solMin := Finset.sum_mul _ _ _
      _ ≤ ∑ s ∈ S, (μ s).toReal * ktsppCost I.cost s :=
        Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (hmin s hs) ENNReal.toReal_nonneg
  linarith [hexp solOpt hoptSol, htsum_eq]

/-- **Theorem 1 (`thm:ktspp`, distinct endpoints, deterministic existence corollary)**. -/
theorem ktspp_deterministic_approx_distinct {V : Type*} [Fintype V] {k : ℕ}
    (I : KTSPPInstance V k) (_ : DistinctEndpoints I.src I.dst) :
    ∃ sol : Fin k → List V, IsKTSPPSolution I.src I.dst sol ∧
      ∀ solOpt : Fin k → List V, IsKTSPPSolution I.src I.dst solOpt →
        ktsppCost I.cost sol ≤ (1 + 2 * Real.exp (-(1 / 2 : ℝ))) * ktsppCost I.cost solOpt :=
  ktspp_deterministic_approx I

end FinalKTSPPAlgorithm

end Papers.arxiv_2405_12876
