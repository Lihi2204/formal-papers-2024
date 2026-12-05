module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Kai Jin, Zelin Ye, "Simple
   $k$-crashing Plan with a Good Approximation Ratio", arXiv:2404.10514,
   https://arxiv.org/abs/2404.10514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2404_10514.Crashing.Cuts
public import Papers.arxiv_2404_10514.Crashing.Decomposition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio and Counterexample for the $k$-Crashing Problem

This module formalizes the main theorems and counterexample of Section 2
of Luo, Jin, and Ye, *Simple $k$-crashing Plan with a Good Approximation Ratio*
(`arXiv:2404.10514`), including the convex-cost extension (Sections 1.1 and 2.2).

## Main results

- `ConvexProject.mul_optOneCost_le_of_isCrashing` and `Project.mul_optOneCost_le_of_isCrashing`:
  Lemma 1 (`\label{lemma:k-cost}`, `main.tex:269-271, 424-437`): any $k$-crashing plan costs at
  least `k` times the optimum 1-crashing cost.
- `ConvexProject.exists_isGreedyCrashingPlan` and `Project.exists_isGreedyCrashingPlan`:
  Algorithm 1 (`\label{alg:greedy-crashing}`, `main.tex:245-260`) succeeds whenever `k ≤ kMax` and
  produces an exact $k$-crashing plan; failure at an intermediate step implies `k > kMax`.
- `ConvexProject.greedy_planCost_le_harmonic_mul`, `Project.greedy_planCost_le_harmonic_mul`, and
  `Project.greedy_planCost_le_harmonic_mul_of_pos_cost`: Theorem 1 (`\label{thm:upper bound}`,
  `main.tex:262-264, 273-297`): `\cost(G) ≤ (\sum_{i=1}^k 1/i) \cost(\OPT)`.
- `counterexampleProject`, `counterexample_greedy_cost`, `counterexample_opt_cost`, and
  `counterexample_greedy_suboptimal`: Section 2.3 (`\label{subsect:counter-example}`,
  `main.tex:659-679`): explicit 4-vertex, 5-job network with `k = 2`, duration `9`, greedy cost
  `28`, and optimal cost `20`.
-/

public section

namespace Papers.arxiv_2404_10514

open scoped NNReal

universe u v

namespace ConvexProject

variable {V : Type u} {E : Type v}

/-- Lemma 1 (`\label{lemma:k-cost}`, `main.tex:269-271, 424-437`) for convex projects: any
$k$-crashing plan `X` costs at least `k` times the cost of an optimal 1-crashing plan `A₁`. -/
theorem mul_optOneCost_le_of_isCrashing [Finite V] [Fintype E] (N : ConvexProject V E)
    {k : ℕ} {X A₁ : E → ℕ} (hX : N.IsCrashingPlan k X)
    (hA₁ : ∀ Y, N.IsCrashingPlan 1 Y → N.planCost A₁ ≤ N.planCost Y) :
    (k : ℝ≥0) * N.planCost A₁ ≤ N.planCost X := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨D⟩ := N.exists_crashingDecomposition N.margCost N.margCost_mono hX
    let i0 : Fin k := ⟨0, hpos⟩
    have hused0 : D.usedCount i0 = 0 := D.usedCount_zero hpos
    have hcrit0 : D.crit i0 = N.criticalGraph := by
      rw [D.crit_eq i0, D.edges_zero hpos, AOENetwork.criticalGraph_eq_critEdges]
      congr 1
      funext e
      rw [D.len_eq i0 e, hused0, Pi.zero_apply, Nat.sub_zero]
    have hcut0_isCut : N.IsCut N.criticalGraph (D.cut i0) := by
      rw [← hcrit0]
      exact (D.cut_isMinCut i0).isMinCost.isCut
    have hcut0_supp : D.cut i0 ⊆ AOENetwork.planSupport N.fullPlan := by
      intro e he
      have h1 := (D.cut_isMinCut i0).isMinCost.subset he
      rw [AOENetwork.mem_planSupport_iff, D.remPlan_eq i0 e, hused0, Pi.zero_apply,
        Nat.sub_zero] at h1
      rw [AOENetwork.mem_planSupport_iff, AOENetwork.fullPlan_apply]
      exact lt_of_lt_of_le h1 (hX.isValid.le e)
    have hcr1 : N.IsCrashingPlan 1 (AOENetwork.indicatorPlan (D.cut i0)) :=
      N.isCrashingPlan_one_indicatorPlan_of_cut hcut0_isCut hcut0_supp
    have hA1_le_C0 : N.planCost A₁ ≤
        AOENetwork.edgeSetCost (fun e ↦ N.margCost e (D.usedCount i0 e)) (D.cut i0) := by
      have h1 := hA₁ (AOENetwork.indicatorPlan (D.cut i0)) hcr1
      rw [N.planCost_indicatorPlan] at h1
      simpa only [hused0, Pi.zero_apply] using h1
    calc
      (k : ℝ≥0) * N.planCost A₁
        = ∑ _i : Fin k, N.planCost A₁ := by simp
      _ ≤ ∑ i : Fin k,
            AOENetwork.edgeSetCost (fun e ↦ N.margCost e (D.usedCount i e)) (D.cut i) := by
          apply Finset.sum_le_sum
          intro i _
          exact hA1_le_C0.trans (D.cutCost_le_of_le (show i0 ≤ i from Nat.zero_le i.val))
      _ ≤ N.planCost X := by
          rw [N.planCost_eq_sum]
          exact D.sum_cutCost_le

/-- Exact prefix invariant of Algorithm 1: after `m ≤ k` iterations, the accumulated plan
`∑ j < m, A j` is an exact `m`-crashing plan of `N`. -/
theorem isExactCrashingPlan_prefix_of_greedy [Fintype E] (N : ConvexProject V E) {k : ℕ}
    {A : Fin k → E → ℕ} {G : E → ℕ} (hG : N.IsGreedyCrashingPlan k A G) (m : ℕ) (hm : m ≤ k) :
    N.IsExactCrashingPlan m (∑ j : Fin k with j.val < m, A j) := by
  induction m with
  | zero =>
    have h0 : (∑ j : Fin k with j.val < 0, A j) = 0 := by simp
    rw [h0]
    exact ⟨N.isValidPlan_zero, by simp [AOENetwork.applyPlan_zero]⟩
  | succ m ih =>
    have hmlt : m < k := Nat.lt_of_succ_le hm
    have hprev := ih (Nat.le_of_succ_le hm)
    let im : Fin k := ⟨m, hmlt⟩
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ j < im) =
        (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
      ext j; simp [im, Fin.lt_def]
    have hsplit : (∑ j : Fin k with j.val < m + 1, A j) =
        (∑ j : Fin k with j.val < m, A j) + A im := by
      have hset : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
          insert im (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, im]
        omega
      have hnotmem : im ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by simp [im]
      rw [hset, Finset.sum_insert hnotmem, add_comm]
    have hstep := (hG.step im).isExact
    rw [hfilt] at hstep
    rw [hsplit]
    have hvalid : N.IsValidPlan ((∑ j : Fin k with j.val < m, A j) + A im) := by
      rw [AOENetwork.isValidPlan_iff]
      intro e
      have h1 := hprev.isValid.le e
      have h2 := hstep.isValid.le e
      rw [applyPlan_toAOENetwork, AOENetwork.applyPlan_normLen_of_valid _ hprev.isValid e,
        AOENetwork.applyPlan_minLen] at h2
      simp only [Pi.add_apply]
      omega
    refine ⟨hvalid, ?_⟩
    have hstep_val : (N.toAOENetwork.applyPlan (∑ j : Fin k with j.val < m, A j)).IsValidPlan
        (A im) := by
      simpa only [applyPlan_toAOENetwork] using hstep.isValid
    have hstep_dur : ((N.toAOENetwork.applyPlan (∑ j : Fin k with j.val < m, A j)).applyPlan
        (A im)).duration + 1 =
        (N.toAOENetwork.applyPlan (∑ j : Fin k with j.val < m, A j)).duration := by
      simpa only [applyPlan_toAOENetwork] using hstep.duration_eq
    have happ : (N.toAOENetwork.applyPlan (∑ j : Fin k with j.val < m, A j)).applyPlan (A im) =
        N.toAOENetwork.applyPlan ((∑ j : Fin k with j.val < m, A j) + A im) :=
      N.toAOENetwork.applyPlan_applyPlan hprev.isValid hstep_val
    have hdur1 :
        (N.toAOENetwork.applyPlan ((∑ j : Fin k with j.val < m, A j) + A im)).duration + 1 =
        (N.toAOENetwork.applyPlan (∑ j : Fin k with j.val < m, A j)).duration := by
      rw [← happ]
      exact hstep_dur
    have hdur2 := hprev.duration_eq
    omega

/-- Correctness of Algorithm 1 (`main.tex:258`): the output `G` of a greedy `k`-crashing execution
is an exact `k`-crashing plan of `N`. -/
theorem isExactCrashingPlan_of_greedy [Fintype E] (N : ConvexProject V E) {k : ℕ}
    {A : Fin k → E → ℕ} {G : E → ℕ} (hG : N.IsGreedyCrashingPlan k A G) :
    N.IsExactCrashingPlan k G := by
  have h := N.isExactCrashingPlan_prefix_of_greedy hG k le_rfl
  have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < k) = Finset.univ := by
    ext j; simp
  rw [hfilt] at h
  rwa [hG.eq_sum]

/-- Prefix cost decomposition for a greedy execution in a convex project:
`\cost(G) = \sum_i \cost_{N_{i-1}}(A_i)`. -/
theorem planCost_prefix_of_greedy [Fintype E] (N : ConvexProject V E) {k : ℕ}
    {A : Fin k → E → ℕ} (m : ℕ) (hm : m ≤ k) :
    N.planCost (∑ j : Fin k with j.val < m, A j) =
      ∑ i : Fin k with i.val < m, (N.applyPlan (∑ j : Fin k with j < i, A j)).planCost (A i) := by
  induction m with
  | zero =>
    rw [planCost_eq_sum]
    simp
  | succ m ih =>
    have hmlt : m < k := Nat.lt_of_succ_le hm
    let im : Fin k := ⟨m, hmlt⟩
    have hset : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
        insert im (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, im]
      omega
    have hnotmem : im ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by simp [im]
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ j < im) =
        (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
      ext j; simp [im, Fin.lt_def]
    rw [hset, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, add_comm (A im),
      N.planCost_add, ih (Nat.le_of_succ_le hm), hfilt, add_comm]

/-- If `Y` is an exact `i`-crashing plan of `N` and `i < k ≤ N.kMax`, then `N(Y)` admits a
1-crashing plan (contrapositively, failure at step `i + 1 ≤ k` implies `k > kMax`, `main.tex:260`).
-/
theorem exists_oneCrashing_of_exact_lt_kMax (N : ConvexProject V E)
    {k i : ℕ} (hik : i < k) (hk : k ≤ N.kMax) {Y : E → ℕ} (hY : N.IsExactCrashingPlan i Y) :
    ∃ Z, (N.applyPlan Y).IsCrashingPlan 1 Z := by
  let Z : E → ℕ := fun e ↦ N.fullPlan e - Y e
  have hZval : (N.applyPlan Y).IsValidPlan Z := by
    rw [AOENetwork.isValidPlan_iff]
    intro e
    rw [applyPlan_toAOENetwork, AOENetwork.applyPlan_normLen_of_valid _ hY.isValid e,
      AOENetwork.applyPlan_minLen]
    have hy := hY.isValid.le e
    dsimp only [Z]
    rw [AOENetwork.fullPlan_apply]
    omega
  have hYZ : Y + Z = N.fullPlan := by
    funext e
    simp only [Pi.add_apply, Z]
    have hy := hY.isValid.le e
    rw [AOENetwork.fullPlan_apply]
    omega
  have hZval' : (N.toAOENetwork.applyPlan Y).IsValidPlan Z := by
    simpa only [applyPlan_toAOENetwork] using hZval
  refine ⟨Z, hZval, ?_⟩
  have happ : (N.toAOENetwork.applyPlan Y).applyPlan Z = N.toAOENetwork.applyPlan N.fullPlan := by
    rw [N.toAOENetwork.applyPlan_applyPlan hY.isValid hZval', hYZ]
  rw [applyPlan_toAOENetwork, happ]
  have hd := hY.duration_eq
  rw [AOENetwork.kMax_eq] at hk
  omega

/-- Existence of Algorithm 1's greedy execution (`\label{alg:greedy-crashing}`, `main.tex:245-260`)
for every `k ≤ N.kMax` in a convex project. -/
theorem exists_isGreedyCrashingPlan [Finite V] [Fintype E] (N : ConvexProject V E)
    {k : ℕ} (hk : k ≤ N.kMax) :
    ∃ (A : Fin k → E → ℕ) (G : E → ℕ), N.IsGreedyCrashingPlan k A G := by
  have hbuild : ∀ m, m ≤ N.kMax →
      ∃ A : Fin m → E → ℕ, N.IsGreedyCrashingPlan m A (∑ i : Fin m, A i) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun i ↦ Fin.elim0 i, rfl, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨Aprev, hprev⟩ := ih (Nat.le_of_succ_le hm)
      have hGprev : N.IsExactCrashingPlan m (∑ i : Fin m, Aprev i) :=
        N.isExactCrashingPlan_of_greedy hprev
      obtain ⟨Z, hZ⟩ :=
        N.exists_oneCrashing_of_exact_lt_kMax (Nat.lt_succ_self m) hm hGprev
      let Nprev := N.applyPlan (∑ i : Fin m, Aprev i)
      obtain ⟨C, hC, hCsupp⟩ :=
        Nprev.exists_cut_subset_support_of_isCrashing (le_rfl : 1 ≤ 1) hZ
      have hCav : C ⊆ AOENetwork.planSupport Nprev.fullPlan := by
        intro e he
        rw [AOENetwork.mem_planSupport_iff, AOENetwork.fullPlan_apply]
        exact lt_of_lt_of_le ((AOENetwork.mem_planSupport_iff _ _).mp (hCsupp he))
          (hZ.isValid.le e)
      obtain ⟨Cmin, hCmin⟩ :=
        Nprev.exists_isMinCut Nprev.criticalGraph (AOENetwork.planSupport Nprev.fullPlan)
          (fun e ↦ Nprev.margCost e 0) ⟨C, hC, hCav⟩
      let Alast : E → ℕ := AOENetwork.indicatorPlan Cmin
      have hAlast : Nprev.IsOptimalOneCrashingPlan Alast :=
        Nprev.isOptimalOneCrashingPlan_of_isMinCut hCmin
      let A : Fin (m + 1) → E → ℕ := Fin.snoc Aprev Alast
      refine ⟨A, rfl, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · have hsum_eq : (∑ j : Fin (m + 1) with j < Fin.last m, A j) = ∑ j : Fin m, Aprev j := by
          apply Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          · intro j _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
          · intro j _
            refine ⟨j.castSucc, ?_, Fin.ext rfl⟩
            simp [Fin.lt_def, j.isLt]
          · intro j hj
            have hlt : j.val < m := (Finset.mem_filter.mp hj).2
            simp [A, Fin.snoc, hlt]
            rfl
        rw [hsum_eq]
        simpa [A, Nprev] using hAlast
      · have hsum_eq : (∑ j : Fin (m + 1) with j < i'.castSucc, A j) =
            ∑ j : Fin m with j < i', Aprev j := by
          apply Finset.sum_bij (fun j hj ↦ ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2 i'.isLt⟩)
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j₁ _ j₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
          · intro j hj
            rw [Finset.mem_filter] at hj
            refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, Fin.ext rfl⟩
          · intro j hj
            have hlt : j.val < m := lt_trans (Finset.mem_filter.mp hj).2 i'.isLt
            simp [A, Fin.snoc, hlt]
            rfl
        rw [hsum_eq]
        simpa [A] using hprev.step i'
  obtain ⟨A, hA⟩ := hbuild k hk
  exact ⟨A, ∑ i : Fin k, A i, hA⟩

/-- Theorem 1 (`\label{thm:upper bound}`, `main.tex:262-264, 273-297`) generalized to convex
crashing costs (`main.tex:154-158, 651-657`): for any greedy $k$-crashing plan `G` and any
$k$-crashing plan `OPT`, `\cost(G) ≤ (\sum_{i=1}^k 1/i) \cost(\OPT)`. -/
theorem greedy_planCost_le_harmonic_mul [Finite V] [Fintype E] (N : ConvexProject V E)
    {k : ℕ} {A : Fin k → E → ℕ} {G OPT : E → ℕ}
    (hG : N.IsGreedyCrashingPlan k A G) (hOPT : N.IsCrashingPlan k OPT) :
    (N.planCost G : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) * (N.planCost OPT : ℝ) := by
  have hcost_G : N.planCost G =
      ∑ i : Fin k, (N.applyPlan (∑ j : Fin k with j < i, A j)).planCost (A i) := by
    have h := N.planCost_prefix_of_greedy (A := A) k le_rfl
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < k) = Finset.univ := by
      ext j; simp
    rw [hfilt] at h
    rwa [hG.eq_sum]
  have hstep_bound : ∀ i : Fin k,
      ((N.applyPlan (∑ j : Fin k with j < i, A j)).planCost (A i) : ℝ) ≤
        ((1 : ℝ) / ((k - i.val : ℕ) : ℝ)) * (N.planCost OPT : ℝ) := by
    intro i
    let Y : E → ℕ := ∑ j : Fin k with j < i, A j
    have hY_filt : Y = ∑ j : Fin k with j.val < i.val, A j := rfl
    have hY_exact : N.IsExactCrashingPlan i.val Y := by
      rw [hY_filt]
      exact N.isExactCrashingPlan_prefix_of_greedy hG i.val i.isLt.le
    let X : E → ℕ := fun e ↦ OPT e - Y e
    have hX_val : (N.applyPlan Y).IsValidPlan X := by
      rw [AOENetwork.isValidPlan_iff]
      intro e
      rw [applyPlan_toAOENetwork, AOENetwork.applyPlan_normLen_of_valid _ hY_exact.isValid e,
        AOENetwork.applyPlan_minLen]
      have hopt := hOPT.isValid.le e
      have hy := hY_exact.isValid.le e
      dsimp only [X]
      omega
    have hYX_val : N.IsValidPlan (Y + X) := by
      rw [AOENetwork.isValidPlan_iff]
      intro e
      have h1 := hY_exact.isValid.le e
      have h2 := hOPT.isValid.le e
      simp only [Pi.add_apply, X]
      omega
    have hX_cr : (N.applyPlan Y).IsCrashingPlan (k - i.val) X := by
      refine ⟨hX_val, ?_⟩
      have hX_val' : (N.toAOENetwork.applyPlan Y).IsValidPlan X := by
        simpa only [applyPlan_toAOENetwork] using hX_val
      have happ : (N.toAOENetwork.applyPlan Y).applyPlan X = N.toAOENetwork.applyPlan (Y + X) :=
        N.toAOENetwork.applyPlan_applyPlan hY_exact.isValid hX_val'
      have hanti : (N.toAOENetwork.applyPlan (Y + X)).duration ≤
          (N.toAOENetwork.applyPlan OPT).duration :=
        N.toAOENetwork.duration_applyPlan_anti hOPT.isValid hYX_val fun e ↦ by
          simp only [Pi.add_apply, X]; omega
      rw [applyPlan_toAOENetwork, happ]
      have h1 := hY_exact.duration_eq
      have h2 := hOPT.duration_le
      have h3 := i.isLt
      omega
    have hkey := (N.applyPlan Y).mul_optOneCost_le_of_isCrashing hX_cr (hG.step i).le_cost
    have hX_cost_le : (N.applyPlan Y).planCost X ≤ N.planCost OPT := by
      rw [planCost_eq_sum, planCost_eq_sum]
      apply Finset.sum_le_sum
      intro e _
      by_cases hle : OPT e ≤ Y e
      · have h0 : X e = 0 := Nat.sub_eq_zero_of_le hle
        rw [h0, Finset.range_zero, Finset.sum_empty]
        exact zero_le
      · have hsum_shift :
            (∑ m ∈ Finset.range (X e), (N.applyPlan Y).margCost e m) =
            ∑ u ∈ Finset.Ico (Y e) (OPT e), N.margCost e u := by
          apply Finset.sum_bij (fun m _ ↦ m + Y e)
          · intro m hm
            rw [Finset.mem_range] at hm
            rw [Finset.mem_Ico]
            dsimp only [X] at hm
            omega
          · intro m₁ _ m₂ _ h; omega
          · intro u hu
            rw [Finset.mem_Ico] at hu
            refine ⟨u - Y e, ?_, by omega⟩
            rw [Finset.mem_range]
            dsimp only [X]
            omega
          · intro m _
            rw [applyPlan_margCost]
        rw [hsum_shift]
        apply Finset.sum_le_sum_of_subset
        intro u hu
        rw [Finset.mem_Ico] at hu
        exact Finset.mem_range.mpr hu.2
    have hcomb : ((k - i.val : ℕ) : ℝ≥0) * (N.applyPlan Y).planCost (A i) ≤ N.planCost OPT :=
      hkey.trans hX_cost_le
    have hcombR : ((k - i.val : ℕ) : ℝ) * ((N.applyPlan Y).planCost (A i) : ℝ) ≤
        (N.planCost OPT : ℝ) := by
      exact_mod_cast hcomb
    have hpos : (0 : ℝ) < ((k - i.val : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt i.isLt
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hpos).mpr (by linarith)
  rw [hcost_G, NNReal.coe_sum]
  calc
    ∑ i : Fin k, ((N.applyPlan (∑ j : Fin k with j < i, A j)).planCost (A i) : ℝ)
      ≤ ∑ i : Fin k, ((1 : ℝ) / ((k - i.val : ℕ) : ℝ)) * (N.planCost OPT : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hstep_bound i
    _ = (∑ i : Fin k, (1 : ℝ) / ((k - i.val : ℕ) : ℝ)) * (N.planCost OPT : ℝ) := by
        rw [← Finset.sum_mul]
    _ = (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) * (N.planCost OPT : ℝ) := by
        congr 1
        apply Finset.sum_bij (fun i _ ↦ k - i.val)
        · intro i _
          rw [Finset.mem_Icc]
          have := i.isLt
          omega
        · intro i₁ _ i₂ _ h
          have h1 := i₁.isLt; have h2 := i₂.isLt
          exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_Icc] at hj
          refine ⟨⟨k - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro i _
          rfl

end ConvexProject

namespace Project

variable {V : Type u} {E : Type v}

/-- Lemma 1 (`\label{lemma:k-cost}`, `main.tex:269-271, 424-437`) for linear projects: any
$k$-crashing plan `X` costs at least `k` times the cost of any optimal 1-crashing plan `A₁`. -/
theorem mul_optOneCost_le_of_isCrashing [Finite V] [Fintype E] (N : Project V E)
    {k : ℕ} {X A₁ : E → ℕ} (hX : N.IsCrashingPlan k X) (hA₁ : N.IsOptimalCrashingPlan 1 A₁) :
    (k : ℝ≥0) * N.planCost A₁ ≤ N.planCost X := by
  have hX' : N.toConvexProject.IsCrashingPlan k X := by
    simpa only [Project.toConvexProject_toAOENetwork] using hX
  have h := N.toConvexProject.mul_optOneCost_le_of_isCrashing hX' (fun Y hY ↦ by
    rw [ConvexProject.planCost_toConvexProject, ConvexProject.planCost_toConvexProject]
    exact hA₁.le_cost Y (by simpa only [Project.toConvexProject_toAOENetwork] using hY))
  simpa only [ConvexProject.planCost_toConvexProject] using h

/-- Existence of Algorithm 1's greedy execution (`\label{alg:greedy-crashing}`, `main.tex:245-260`)
for every `k ≤ N.kMax` in a linear project. -/
theorem exists_isGreedyCrashingPlan [Finite V] [Fintype E] (N : Project V E)
    {k : ℕ} (hk : k ≤ N.kMax) :
    ∃ (A : Fin k → E → ℕ) (G : E → ℕ), N.IsGreedyCrashingPlan k A G := by
  have hk' : k ≤ N.toConvexProject.kMax := by
    simpa only [Project.toConvexProject_toAOENetwork] using hk
  obtain ⟨A, G, hG⟩ := N.toConvexProject.exists_isGreedyCrashingPlan hk'
  refine ⟨A, G, hG.eq_sum, fun i ↦ ?_⟩
  have hi := hG.step i
  rw [ConvexProject.applyPlan_toConvexProject] at hi
  refine ⟨by simpa only [Project.toConvexProject_toAOENetwork] using hi.isExact, fun Y hY ↦ ?_⟩
  have h := hi.le_cost Y (by simpa only [Project.toConvexProject_toAOENetwork] using hY)
  simpa only [ConvexProject.planCost_toConvexProject] using h

/-- Correctness of Algorithm 1 (`main.tex:258`): the output `G` of a greedy `k`-crashing execution
is an exact `k`-crashing plan of `N`. -/
theorem isExactCrashingPlan_of_greedy [Fintype E] (N : Project V E) {k : ℕ}
    {A : Fin k → E → ℕ} {G : E → ℕ} (hG : N.IsGreedyCrashingPlan k A G) :
    N.IsExactCrashingPlan k G := by
  have h := N.toConvexProject.isExactCrashingPlan_of_greedy
    (ConvexProject.isGreedyCrashingPlan_toConvexProject N hG)
  simpa only [Project.toConvexProject_toAOENetwork] using h

/-- Theorem 1 (`\label{thm:upper bound}`, `main.tex:262-264, 273-297`): for any linear project `N`,
any greedy $k$-crashing plan `G = A_1 ∪ ... ∪ A_k` found by Algorithm 1, and any $k$-crashing plan
`OPT` (in particular an optimal one), `\cost(G) ≤ (\sum_{i=1}^k 1/i) \cost(\OPT)`. -/
theorem greedy_planCost_le_harmonic_mul [Finite V] [Fintype E] (N : Project V E)
    {k : ℕ} {A : Fin k → E → ℕ} {G OPT : E → ℕ}
    (hG : N.IsGreedyCrashingPlan k A G) (hOPT : N.IsCrashingPlan k OPT) :
    (N.planCost G : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) * (N.planCost OPT : ℝ) := by
  have hOPT' : N.toConvexProject.IsCrashingPlan k OPT := by
    simpa only [Project.toConvexProject_toAOENetwork] using hOPT
  have h := N.toConvexProject.greedy_planCost_le_harmonic_mul
    (ConvexProject.isGreedyCrashingPlan_toConvexProject N hG) hOPT'
  simpa only [ConvexProject.planCost_toConvexProject] using h

/-- Theorem 1 stated in terms of Mathlib's `harmonic k`. -/
theorem greedy_planCost_le_mathlib_harmonic_mul [Finite V] [Fintype E] (N : Project V E)
    {k : ℕ} {A : Fin k → E → ℕ} {G OPT : E → ℕ}
    (hG : N.IsGreedyCrashingPlan k A G) (hOPT : N.IsCrashingPlan k OPT) :
    (N.planCost G : ℝ) ≤ (harmonic k : ℝ) * (N.planCost OPT : ℝ) := by
  have hharm : (harmonic k : ℝ) = ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  rw [hharm]
  exact N.greedy_planCost_le_harmonic_mul hG hOPT

/-- Theorem 1 for strictly positive slopes (`∀ e, 0 < N.cost e`): each greedy step need only be an
optimal 1-crashing plan (`IsOptimalCrashingPlan 1`), as exactness holds automatically. -/
theorem greedy_planCost_le_harmonic_mul_of_pos_cost [Finite V] [Fintype E] (N : Project V E)
    (hpos : ∀ e, 0 < N.cost e) {k : ℕ} {A : Fin k → E → ℕ} {G OPT : E → ℕ}
    (hGsum : G = ∑ i : Fin k, A i)
    (hGstep : ∀ i : Fin k,
      (N.applyPlan (∑ j : Fin k with j < i, A j)).IsOptimalCrashingPlan 1 (A i))
    (hOPT : N.IsCrashingPlan k OPT) :
    (N.planCost G : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (i : ℝ)) * (N.planCost OPT : ℝ) := by
  have hG : N.IsGreedyCrashingPlan k A G :=
    ⟨hGsum, fun i ↦ (N.applyPlan _).isOptimalOneCrashingPlan_of_pos_cost
      (fun e ↦ by simpa only [Project.applyPlan_cost] using hpos e) (hGstep i)⟩
  exact N.greedy_planCost_le_harmonic_mul hG hOPT

end Project

/-!
## Section 2.3 Counterexample (`\label{subsect:counter-example}`, `main.tex:659-679`)

We construct the 4-vertex (`1, 2, 3, 4` indexed by `Fin 4`), 5-job (`j_1, ..., j_5` indexed by
`Fin 5`) network of Figure 2 with `k = 2`:
- `j_1` (`0`): `1 → 2`, `a = 2, b = 3, c = 10`
- `j_2` (`1`): `1 → 3`, `a = 4, b = 5, c = 9`
- `j_3` (`2`): `2 → 3`, `a = 2, b = 3, c = 9`
- `j_4` (`3`): `2 → 4`, `a = 4, b = 5, c = 10`
- `j_5` (`4`): `3 → 4`, `a = 2, b = 3, c = 10`

The unique critical path `(j_1, j_3, j_5)` has length `9`. Algorithm 1 selects `{j_3}` (cost `9`)
in round 1 and `{j_1, j_2}` (cost `10 + 9 = 19`) in round 2 for total cost `28`, whereas
`{j_1, j_5}` is an optimal 2-crashing plan of cost `20`.
-/

section Counterexample

private def ceSrc : Fin 5 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2

private def ceTgt : Fin 5 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 3

private theorem ce_src_lt_tgt (e : Fin 5) : ceSrc e < ceTgt e := by
  fin_cases e <;> decide

private def ceMinLen : Fin 5 → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 2
  | 3 => 4
  | 4 => 2

private def ceNormLen : Fin 5 → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 3
  | 3 => 5
  | 4 => 3

private def ceCost : Fin 5 → ℝ≥0
  | 0 => 10
  | 1 => 9
  | 2 => 9
  | 3 => 10
  | 4 => 10

private theorem ce_acyclic :
    @TauCeti.Quiver.IsAcyclic (Fin 4)
      ⟨fun x y ↦ { e : Fin 5 // ceSrc e = x ∧ ceTgt e = y }⟩ := by
  let _ : Quiver (Fin 4) := ⟨fun u v ↦ { e : Fin 5 // ceSrc e = u ∧ ceTgt e = v }⟩
  rw [TauCeti.Quiver.isAcyclic_def]
  intro a p
  have hle : ∀ {x y : Fin 4} (q : Quiver.Path x y), x ≤ y := by
    intro x y q
    induction q with
    | nil => exact le_rfl
    | cons q e ih =>
      have he : ceSrc e.val < ceTgt e.val := ce_src_lt_tgt e.val
      rw [e.property.1, e.property.2] at he
      exact le_trans ih (le_of_lt he)
  cases p with
  | nil => rfl
  | cons q e =>
    have he : ceSrc e.val < ceTgt e.val := ce_src_lt_tgt e.val
    rw [e.property.1, e.property.2] at he
    exact absurd (lt_of_le_of_lt (hle q) he) (lt_irrefl a)

/-- The 4-vertex, 5-job counterexample project network from Section 2.3
(`\label{subsect:counter-example}`, `main.tex:659-679`). -/
def counterexampleProject : Project (Fin 4) (Fin 5) where
  src := ceSrc
  tgt := ceTgt
  source := 0
  sink := 3
  acyclic := ce_acyclic
  source_unique := fun v ↦ by
    fin_cases v
    · constructor
      · intro _; rfl
      · intro _ e; fin_cases e <;> decide
    · constructor
      · intro h; exact absurd (by rfl : ceTgt 0 = 1) (h 0)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro h; exact absurd (by rfl : ceTgt 1 = 2) (h 1)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro h; exact absurd (by rfl : ceTgt 3 = 3) (h 3)
      · intro h; exact absurd h (by decide)
  sink_unique := fun v ↦ by
    fin_cases v
    · constructor
      · intro h; exact absurd (by rfl : ceSrc 0 = 0) (h 0)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro h; exact absurd (by rfl : ceSrc 2 = 1) (h 2)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro h; exact absurd (by rfl : ceSrc 4 = 2) (h 4)
      · intro h; exact absurd h (by decide)
    · constructor
      · intro _; rfl
      · intro _ e; fin_cases e <;> decide
  minLen := ceMinLen
  normLen := ceNormLen
  minLen_le_normLen := fun e ↦ by fin_cases e <;> decide
  cost := ceCost

private def cePathNil :
    counterexampleProject.DPath counterexampleProject.source counterexampleProject.source :=
  TauCeti.ArrowWalk.nil counterexampleProject.source

private def cePath0 : counterexampleProject.DPath counterexampleProject.source 1 :=
  TauCeti.ArrowWalk.cons cePathNil ⟨0, rfl, rfl⟩

private def cePath1 : counterexampleProject.DPath counterexampleProject.source 2 :=
  TauCeti.ArrowWalk.cons cePathNil ⟨1, rfl, rfl⟩

private def cePath02 : counterexampleProject.DPath counterexampleProject.source 2 :=
  TauCeti.ArrowWalk.cons cePath0 ⟨2, rfl, rfl⟩

private def cePath135 : counterexampleProject.STPath :=
  TauCeti.ArrowWalk.cons cePath02 ⟨4, rfl, rfl⟩

private def cePath25 : counterexampleProject.STPath :=
  TauCeti.ArrowWalk.cons cePath1 ⟨4, rfl, rfl⟩

private def cePath14 : counterexampleProject.STPath :=
  TauCeti.ArrowWalk.cons cePath0 ⟨3, rfl, rfl⟩

/-- Exhaustive classification of the three $s$-$t$ paths in `counterexampleProject`:
`[j_1, j_3, j_5]`, `[j_2, j_5]`, and `[j_1, j_4]`. -/
private theorem ce_path_cases (p : counterexampleProject.STPath) :
    counterexampleProject.edgeList p = [0, 2, 4] ∨
    counterexampleProject.edgeList p = [1, 4] ∨
    counterexampleProject.edgeList p = [0, 3] := by
  have aux : ∀ (y : Fin 4) (q : counterexampleProject.DPath 0 y),
      (y = 0 → counterexampleProject.edgeList q = []) ∧
      (y = 1 → counterexampleProject.edgeList q = [0]) ∧
      (y = 2 → counterexampleProject.edgeList q = [1] ∨
        counterexampleProject.edgeList q = [0, 2]) ∧
      (y = 3 → counterexampleProject.edgeList q = [0, 2, 4] ∨
        counterexampleProject.edgeList q = [1, 4] ∨
        counterexampleProject.edgeList q = [0, 3]) := by
    intro y q
    induction q with
    | nil =>
      refine ⟨fun _ ↦ by simp, fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    | cons q e ih =>
      rcases e with ⟨e, he1, he2⟩
      change ceSrc e = _ at he1
      change ceTgt e = _ at he2
      fin_cases e
      · dsimp only [ceSrc, ceTgt] at he1 he2
        subst he2
        have hq := ih.1 he1.symm
        refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_,
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        change counterexampleProject.edgeList
          (TauCeti.ArrowWalk.cons q ⟨0, he1, rfl⟩) = [0]
        rw [AOENetwork.edgeList_cons, hq]; rfl
      · dsimp only [ceSrc, ceTgt] at he1 he2
        subst he2
        have hq := ih.1 he1.symm
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ Or.inl ?_, fun h ↦ absurd h (by decide)⟩
        change counterexampleProject.edgeList
          (TauCeti.ArrowWalk.cons q ⟨1, he1, rfl⟩) = [1]
        rw [AOENetwork.edgeList_cons, hq]; rfl
      · dsimp only [ceSrc, ceTgt] at he1 he2
        subst he2
        have hq := ih.2.1 he1.symm
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun _ ↦ Or.inr ?_, fun h ↦ absurd h (by decide)⟩
        change counterexampleProject.edgeList
          (TauCeti.ArrowWalk.cons q ⟨2, he1, rfl⟩) = [0, 2]
        rw [AOENetwork.edgeList_cons, hq]; rfl
      · dsimp only [ceSrc, ceTgt] at he1 he2
        subst he2
        have hq := ih.2.1 he1.symm
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun _ ↦ Or.inr (Or.inr ?_)⟩
        change counterexampleProject.edgeList
          (TauCeti.ArrowWalk.cons q ⟨3, he1, rfl⟩) = [0, 3]
        rw [AOENetwork.edgeList_cons, hq]; rfl
      · dsimp only [ceSrc, ceTgt] at he1 he2
        subst he2
        have hq := ih.2.2.1 he1.symm
        refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
        change counterexampleProject.edgeList
            (TauCeti.ArrowWalk.cons q ⟨4, he1, rfl⟩) = [0, 2, 4] ∨
          counterexampleProject.edgeList
            (TauCeti.ArrowWalk.cons q ⟨4, he1, rfl⟩) = [1, 4] ∨ _
        rw [AOENetwork.edgeList_cons]
        rcases hq with hq | hq
        · exact Or.inr (Or.inl (by rw [hq]; rfl))
        · exact Or.inl (by rw [hq]; rfl)
  exact (aux 3 p).2.2.2 rfl

private theorem ce_subDuration_eq (len : Fin 5 → ℕ) :
    counterexampleProject.subDuration Set.univ len =
      max (len 0 + len 2 + len 4) (max (len 1 + len 4) (len 0 + len 3)) := by
  apply le_antisymm
  · apply counterexampleProject.subDuration_le_of_forall Set.univ len
      counterexampleProject.hasSTPath_univ
    intro p _
    rw [AOENetwork.pathLen_eq_sum_edgeList]
    rcases ce_path_cases p with h | h | h
    · rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  · have h1 := counterexampleProject.pathLen_le_subDuration Set.univ len cePath135
      (counterexampleProject.usesOnly_univ _)
    have h2 := counterexampleProject.pathLen_le_subDuration Set.univ len cePath25
      (counterexampleProject.usesOnly_univ _)
    have h3 := counterexampleProject.pathLen_le_subDuration Set.univ len cePath14
      (counterexampleProject.usesOnly_univ _)
    have hp1 : counterexampleProject.pathLen len cePath135 = len 0 + len 2 + len 4 := by
      rw [cePath135, AOENetwork.pathLen_cons, cePath02, AOENetwork.pathLen_cons, cePath0,
        AOENetwork.pathLen_cons, cePathNil, AOENetwork.pathLen_nil, Nat.zero_add]
    have hp2 : counterexampleProject.pathLen len cePath25 = len 1 + len 4 := by
      rw [cePath25, AOENetwork.pathLen_cons, cePath1, AOENetwork.pathLen_cons, cePathNil,
        AOENetwork.pathLen_nil, Nat.zero_add]
    have hp3 : counterexampleProject.pathLen len cePath14 = len 0 + len 3 := by
      rw [cePath14, AOENetwork.pathLen_cons, cePath0, AOENetwork.pathLen_cons, cePathNil,
        AOENetwork.pathLen_nil, Nat.zero_add]
    omega

/-- The normal duration of `counterexampleProject` is `9` (`main.tex:672`). -/
theorem counterexample_duration : counterexampleProject.duration = 9 := by
  rw [AOENetwork.duration_eq_subDuration, ce_subDuration_eq]
  rfl

/-- Round-1 greedy step `A_1 = {j_3}` in Section 2.3 (`main.tex:675`). -/
def counterexampleGreedyStep0 : Fin 5 → ℕ
  | 2 => 1
  | _ => 0

/-- Round-2 greedy step `A_2 = {j_1, j_2}` in Section 2.3 (`main.tex:676`). -/
def counterexampleGreedyStep1 : Fin 5 → ℕ
  | 0 => 1
  | 1 => 1
  | _ => 0

/-- The two-step greedy sequence `(A_1, A_2)` of Algorithm 1 on `counterexampleProject`. -/
def counterexampleGreedySteps : Fin 2 → Fin 5 → ℕ
  | 0 => counterexampleGreedyStep0
  | 1 => counterexampleGreedyStep1

/-- The greedy 2-crashing plan `G = {j_1, j_2, j_3}` (`main.tex:675-676`). -/
def counterexampleGreedyPlan : Fin 5 → ℕ :=
  ∑ i : Fin 2, counterexampleGreedySteps i

/-- The optimal 2-crashing plan `\OPT = {j_1, j_5}` (`main.tex:678`). -/
def counterexampleOptPlan : Fin 5 → ℕ
  | 0 => 1
  | 4 => 1
  | _ => 0

private theorem ce_planCost_applyPlan_eq (X Y : Fin 5 → ℕ) :
    (counterexampleProject.applyPlan X).planCost Y = counterexampleProject.planCost Y := by
  rw [Project.planCost_eq_sum, Project.applyPlan_cost, Project.planCost_eq_sum]

private theorem ce_planCost_eq (X : Fin 5 → ℕ) :
    counterexampleProject.planCost X =
      (X 0 : ℝ≥0) * 10 + (X 1 : ℝ≥0) * 9 + (X 2 : ℝ≥0) * 9 +
        (X 3 : ℝ≥0) * 10 + (X 4 : ℝ≥0) * 10 := by
  rw [Project.planCost_eq_sum, Fin.sum_univ_five]
  rfl

/-- `counterexampleGreedyPlan` is a valid greedy 2-crashing execution (`main.tex:675-676`). -/
theorem counterexample_isGreedy :
    counterexampleProject.IsGreedyCrashingPlan 2
      counterexampleGreedySteps counterexampleGreedyPlan := by
  refine ⟨rfl, fun i ↦ ?_⟩
  fin_cases i
  · change (counterexampleProject.applyPlan
      (∑ j : Fin 2 with j < 0, counterexampleGreedySteps j)).IsOptimalOneCrashingPlan
      counterexampleGreedyStep0
    have hsum0 : (∑ j : Fin 2 with j < 0, counterexampleGreedySteps j) = 0 := by
      simp
    rw [hsum0]
    have hval0 : (counterexampleProject.applyPlan 0).IsValidPlan counterexampleGreedyStep0 := by
      rw [AOENetwork.isValidPlan_iff]
      intro e
      rw [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_zero]
      fin_cases e <;> decide
    refine ⟨⟨hval0, ?_⟩, ?_⟩
    · rw [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_zero,
        AOENetwork.applyPlan_duration_eq, ce_subDuration_eq, counterexample_duration]
      have hlen : ∀ e, (counterexampleProject.toAOENetwork.applyPlan
          counterexampleGreedyStep0).normLen e =
          counterexampleProject.normLen e - counterexampleGreedyStep0 e := fun e ↦
        counterexampleProject.toAOENetwork.applyPlan_normLen_of_valid
          (by simpa only [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_zero] using hval0) e
      simp only [hlen]
      rfl
    · intro Y hY
      rw [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_zero] at hY
      have hdur := hY.duration_le
      rw [AOENetwork.applyPlan_duration_eq, ce_subDuration_eq, counterexample_duration] at hdur
      have hlen := fun e ↦ counterexampleProject.toAOENetwork.applyPlan_normLen_of_valid
        hY.isValid e
      simp only [hlen] at hdur
      have h135 : (3 - Y 0) + (3 - Y 2) + (3 - Y 4) ≤ 8 := by
        have := le_trans (le_max_left _ _) (Nat.le_sub_of_add_le hdur)
        simpa [counterexampleProject, ceNormLen] using this
      have hhit : 1 ≤ Y 0 + Y 2 + Y 4 := by omega
      rw [ce_planCost_applyPlan_eq, ce_planCost_applyPlan_eq]
      have hc0 : counterexampleProject.planCost counterexampleGreedyStep0 = 9 := by
        rw [ce_planCost_eq]
        norm_num [counterexampleGreedyStep0]
      rw [hc0, ce_planCost_eq, ← NNReal.coe_le_coe]
      push_cast
      have hhitR : (1 : ℝ) ≤ (Y 0 : ℝ) + (Y 2 : ℝ) + (Y 4 : ℝ) := by exact_mod_cast hhit
      have hy0 : (0 : ℝ) ≤ Y 0 := Nat.cast_nonneg _
      have hy1 : (0 : ℝ) ≤ Y 1 := Nat.cast_nonneg _
      have hy2 : (0 : ℝ) ≤ Y 2 := Nat.cast_nonneg _
      have hy3 : (0 : ℝ) ≤ Y 3 := Nat.cast_nonneg _
      have hy4 : (0 : ℝ) ≤ Y 4 := Nat.cast_nonneg _
      linarith
  · change (counterexampleProject.applyPlan
      (∑ j : Fin 2 with j < 1, counterexampleGreedySteps j)).IsOptimalOneCrashingPlan
      counterexampleGreedyStep1
    have hsum1 : (∑ j : Fin 2 with j < 1, counterexampleGreedySteps j) =
        counterexampleGreedyStep0 := by
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j < 1) = {0} := by
        ext j; fin_cases j <;> simp
      rw [hfilt, Finset.sum_singleton]; rfl
    rw [hsum1]
    have hval0 : counterexampleProject.IsValidPlan counterexampleGreedyStep0 := by
      rw [AOENetwork.isValidPlan_iff]; intro e; fin_cases e <;> decide
    have hval1 : (counterexampleProject.applyPlan counterexampleGreedyStep0).IsValidPlan
        counterexampleGreedyStep1 := by
      rw [AOENetwork.isValidPlan_iff]
      intro e
      rw [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_normLen_of_valid _ hval0 e,
        AOENetwork.applyPlan_minLen]
      fin_cases e <;> decide
    have hdur1 : (counterexampleProject.applyPlan counterexampleGreedyStep0).duration = 8 := by
      rw [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_duration_eq, ce_subDuration_eq]
      simp only [counterexampleProject.toAOENetwork.applyPlan_normLen_of_valid hval0]
      rfl
    refine ⟨⟨hval1, ?_⟩, ?_⟩
    · have hval1' : (counterexampleProject.toAOENetwork.applyPlan
          counterexampleGreedyStep0).IsValidPlan counterexampleGreedyStep1 := by
        simpa only [Project.applyPlan_toAOENetwork] using hval1
      rw [hdur1, Project.applyPlan_toAOENetwork,
        counterexampleProject.toAOENetwork.applyPlan_applyPlan hval0 hval1',
        AOENetwork.applyPlan_duration_eq, ce_subDuration_eq]
      have hval01 : counterexampleProject.IsValidPlan
          (counterexampleGreedyStep0 + counterexampleGreedyStep1) := by
        rw [AOENetwork.isValidPlan_iff]; intro e; fin_cases e <;> decide
      simp only [counterexampleProject.toAOENetwork.applyPlan_normLen_of_valid hval01]
      rfl
    · intro Y hY
      have hdur := hY.duration_le
      have hY_val' : (counterexampleProject.toAOENetwork.applyPlan
          counterexampleGreedyStep0).IsValidPlan Y := by
        simpa only [Project.applyPlan_toAOENetwork] using hY.isValid
      rw [hdur1, Project.applyPlan_toAOENetwork,
        counterexampleProject.toAOENetwork.applyPlan_applyPlan hval0 hY_val',
        AOENetwork.applyPlan_duration_eq, ce_subDuration_eq] at hdur
      have hvalY : counterexampleProject.IsValidPlan (counterexampleGreedyStep0 + Y) := by
        rw [AOENetwork.isValidPlan_iff]
        intro e
        have h1 := hval0.le e
        have h2 := hY.isValid.le e
        rw [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_normLen_of_valid _ hval0 e,
          AOENetwork.applyPlan_minLen] at h2
        simp only [Pi.add_apply]; omega
      simp only [counterexampleProject.toAOENetwork.applyPlan_normLen_of_valid hvalY] at hdur
      have hY2_zero : Y 2 = 0 := by
        have h2 := hY.isValid.le 2
        rw [Project.applyPlan_toAOENetwork, AOENetwork.applyPlan_normLen_of_valid _ hval0 2,
          AOENetwork.applyPlan_minLen] at h2
        change Y 2 ≤ (3 - 1) - 2 at h2
        omega
      have h135 : 1 ≤ Y 0 + Y 4 := by
        have hle : (3 - (0 + Y 0)) + (3 - (1 + Y 2)) + (3 - (0 + Y 4)) ≤ 7 := by
          have := le_trans (le_max_left _ _) (Nat.le_sub_of_add_le hdur)
          simpa [counterexampleGreedyStep0, counterexampleProject, ceNormLen] using this
        omega
      have h25 : 1 ≤ Y 1 + Y 4 := by
        have hle : (5 - (0 + Y 1)) + (3 - (0 + Y 4)) ≤ 7 := by
          have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
            (Nat.le_sub_of_add_le hdur)
          simpa [counterexampleGreedyStep0, counterexampleProject, ceNormLen] using this
        omega
      have h14 : 1 ≤ Y 0 + Y 3 := by
        have hle : (3 - (0 + Y 0)) + (5 - (0 + Y 3)) ≤ 7 := by
          have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
            (Nat.le_sub_of_add_le hdur)
          simpa [counterexampleGreedyStep0, counterexampleProject, ceNormLen] using this
        omega
      rw [ce_planCost_applyPlan_eq, ce_planCost_applyPlan_eq]
      have hc1 : counterexampleProject.planCost counterexampleGreedyStep1 = 19 := by
        rw [ce_planCost_eq]
        norm_num [counterexampleGreedyStep1]
      rw [hc1, ce_planCost_eq, ← NNReal.coe_le_coe]
      push_cast
      have h135R : (1 : ℝ) ≤ (Y 0 : ℝ) + (Y 4 : ℝ) := by exact_mod_cast h135
      have h25R : (1 : ℝ) ≤ (Y 1 : ℝ) + (Y 4 : ℝ) := by exact_mod_cast h25
      have h14R : (1 : ℝ) ≤ (Y 0 : ℝ) + (Y 3 : ℝ) := by exact_mod_cast h14
      have hy0 : (0 : ℝ) ≤ Y 0 := Nat.cast_nonneg _
      have hy1 : (0 : ℝ) ≤ Y 1 := Nat.cast_nonneg _
      have hy2 : (0 : ℝ) ≤ Y 2 := Nat.cast_nonneg _
      have hy3 : (0 : ℝ) ≤ Y 3 := Nat.cast_nonneg _
      have hy4 : (0 : ℝ) ≤ Y 4 := Nat.cast_nonneg _
      linarith

/-- The greedy plan on `counterexampleProject` has total cost `9 + 9 + 10 = 28` (`main.tex:676`). -/
theorem counterexample_greedy_cost :
    counterexampleProject.planCost counterexampleGreedyPlan = 28 := by
  rw [ce_planCost_eq]
  have h0 : counterexampleGreedyPlan 0 = 1 := by
    simp [counterexampleGreedyPlan, Fin.sum_univ_two, counterexampleGreedySteps,
      counterexampleGreedyStep0, counterexampleGreedyStep1]
  have h1 : counterexampleGreedyPlan 1 = 1 := by
    simp [counterexampleGreedyPlan, Fin.sum_univ_two, counterexampleGreedySteps,
      counterexampleGreedyStep0, counterexampleGreedyStep1]
  have h2 : counterexampleGreedyPlan 2 = 1 := by
    simp [counterexampleGreedyPlan, Fin.sum_univ_two, counterexampleGreedySteps,
      counterexampleGreedyStep0, counterexampleGreedyStep1]
  have h3 : counterexampleGreedyPlan 3 = 0 := by
    simp [counterexampleGreedyPlan, Fin.sum_univ_two, counterexampleGreedySteps,
      counterexampleGreedyStep0, counterexampleGreedyStep1]
  have h4 : counterexampleGreedyPlan 4 = 0 := by
    simp [counterexampleGreedyPlan, Fin.sum_univ_two, counterexampleGreedySteps,
      counterexampleGreedyStep0, counterexampleGreedyStep1]
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- `counterexampleOptPlan = {j_1, j_5}` is an optimal 2-crashing plan (`main.tex:678`). -/
theorem counterexample_isOpt :
    counterexampleProject.IsOptimalCrashingPlan 2 counterexampleOptPlan := by
  have hval : counterexampleProject.IsValidPlan counterexampleOptPlan := by
    rw [AOENetwork.isValidPlan_iff]; intro e; fin_cases e <;> decide
  refine ⟨⟨hval, ?_⟩, ?_⟩
  · rw [AOENetwork.applyPlan_duration_eq, ce_subDuration_eq, counterexample_duration]
    simp only [counterexampleProject.toAOENetwork.applyPlan_normLen_of_valid hval]
    rfl
  · intro Y hY
    have hdur := hY.duration_le
    rw [AOENetwork.applyPlan_duration_eq, ce_subDuration_eq, counterexample_duration] at hdur
    simp only [counterexampleProject.toAOENetwork.applyPlan_normLen_of_valid hY.isValid] at hdur
    have h135 : 2 ≤ Y 0 + Y 2 + Y 4 := by
      have hle : (3 - Y 0) + (3 - Y 2) + (3 - Y 4) ≤ 7 := by
        have := le_trans (le_max_left _ _) (Nat.le_sub_of_add_le hdur)
        simpa [counterexampleProject, ceNormLen] using this
      have hb0 := hY.isValid.le 0
      have hb2 := hY.isValid.le 2
      have hb4 := hY.isValid.le 4
      change Y 0 ≤ 3 - 2 at hb0
      change Y 2 ≤ 3 - 2 at hb2
      change Y 4 ≤ 3 - 2 at hb4
      omega
    have h25 : 1 ≤ Y 1 + Y 4 := by
      have hle : (5 - Y 1) + (3 - Y 4) ≤ 7 := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (Nat.le_sub_of_add_le hdur)
        simpa [counterexampleProject, ceNormLen] using this
      omega
    have h14 : 1 ≤ Y 0 + Y 3 := by
      have hle : (3 - Y 0) + (5 - Y 3) ≤ 7 := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (Nat.le_sub_of_add_le hdur)
        simpa [counterexampleProject, ceNormLen] using this
      omega
    have hcopt : counterexampleProject.planCost counterexampleOptPlan = 20 := by
      rw [ce_planCost_eq]; norm_num [counterexampleOptPlan]
    rw [hcopt, ce_planCost_eq, ← NNReal.coe_le_coe]
    push_cast
    have h135R : (2 : ℝ) ≤ (Y 0 : ℝ) + (Y 2 : ℝ) + (Y 4 : ℝ) := by exact_mod_cast h135
    have h25R : (1 : ℝ) ≤ (Y 1 : ℝ) + (Y 4 : ℝ) := by exact_mod_cast h25
    have h14R : (1 : ℝ) ≤ (Y 0 : ℝ) + (Y 3 : ℝ) := by exact_mod_cast h14
    have hy0 : (0 : ℝ) ≤ Y 0 := Nat.cast_nonneg _
    have hy1 : (0 : ℝ) ≤ Y 1 := Nat.cast_nonneg _
    have hy2 : (0 : ℝ) ≤ Y 2 := Nat.cast_nonneg _
    have hy3 : (0 : ℝ) ≤ Y 3 := Nat.cast_nonneg _
    have hy4 : (0 : ℝ) ≤ Y 4 := Nat.cast_nonneg _
    linarith

/-- The optimal 2-crashing plan on `counterexampleProject` has cost `10 + 10 = 20`
(`main.tex:678`). -/
theorem counterexample_opt_cost :
    counterexampleProject.planCost counterexampleOptPlan = 20 := by
  rw [ce_planCost_eq]
  norm_num [counterexampleOptPlan]

/-- Section 2.3 (`\label{subsect:counter-example}`, `main.tex:659-679`): Algorithm 1 is not optimal
for `k = 2` (`20 < 28`), simultaneously witnessing joint non-vacuity of all Section 2 hypotheses
on a strictly positive-cost non-degenerate 5-job network. -/
theorem counterexample_greedy_suboptimal :
    counterexampleProject.planCost counterexampleOptPlan <
      counterexampleProject.planCost counterexampleGreedyPlan := by
  rw [counterexample_opt_cost, counterexample_greedy_cost]
  norm_num

end Counterexample

end Papers.arxiv_2404_10514
