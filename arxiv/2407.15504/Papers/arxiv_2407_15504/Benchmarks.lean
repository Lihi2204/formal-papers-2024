module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v1), https://arxiv.org/abs/2407.15504v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15504.DualAlgorithm
public import Papers.arxiv_2407_15504.QueryAware

import Mathlib.Tactic

/-!
# Query-Aware Dual Breakpoint Solvers and Separation Benchmarks

Exactness of the dual breakpoint algorithm for average and conditional query-aware prompt
compression, together with concrete token-sequence witnesses demonstrating joint hypothesis
satisfiability and strict separation between query-aware, variable-rate, and query-agnostic
compression (`arXiv:2407.15504v1`).

## Main declarations

* **Query-aware dual breakpoint solvers**: `avgQueryAwareDualLPSolver`,
  `avgQueryAwareDualLPSolver_def`, `avgQueryAwareDualLPSolver_eq_avgQueryAwareDistortionRate`,
  `avgQueryAwareDualLPSolverEReal`, `avgQueryAwareDualLPSolverEReal_def`,
  `avgQueryAwareDualLPSolverEReal_eq`, `condQueryAwareDualLPSolver`,
  `condQueryAwareDualLPSolver_def`, `condQueryAwareDualLPSolver_eq_condQueryAwareDistortionRate`,
  `condQueryAwareDualLPSolverEReal`, `condQueryAwareDualLPSolverEReal_def`,
  `condQueryAwareDualLPSolverEReal_eq`.
* **Intended-domain witness and strict separation benchmarks**: `benchmarkPromptT`,
  `benchmarkPromptF`, `benchmarkPromptTT`, `benchmarkPromptFF`, `benchmarkSamples`,
  `benchmarkPMF`, `benchmarkLLM`, `intendedDomain_joint_witness`,
  `strict_queryAware_and_variableRate_separation`,
  `strict_queryAware_and_variableRate_separation_logLoss`.

## Source correspondence

* Section 3.3 lines 267–268 (`sections/rate_dist.tex`): `avgQueryAwareDualLPSolver`,
  `avgQueryAwareDualLPSolver_eq_avgQueryAwareDistortionRate`,
  `avgQueryAwareDualLPSolverEReal`, `avgQueryAwareDualLPSolverEReal_eq`,
  `condQueryAwareDualLPSolver`,
  `condQueryAwareDualLPSolver_eq_condQueryAwareDistortionRate`,
  `condQueryAwareDualLPSolverEReal`, `condQueryAwareDualLPSolverEReal_eq`.
* Sections 3.1–3.3, Remark 1, and Section 4.1
  (`sections/rate_dist.tex`, `sections/experiments.tex`): `intendedDomain_joint_witness`,
  `strict_queryAware_and_variableRate_separation`,
  `strict_queryAware_and_variableRate_separation_logLoss`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2407_15504

/-! ### Dual breakpoint algorithm exactness for query-aware LPs -/

section QueryAwareDualSolvers

/-- Dual breakpoint algorithm instantiated for the average query-aware distortion-rate LP. -/
noncomputable def avgQueryAwareDualLPSolver {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) : ℝ :=
  dualLPSolver (avgRateVec len P_XQY) (avgDistVec len P_XQY llm d) R

theorem avgQueryAwareDualLPSolver_def {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) :
    avgQueryAwareDualLPSolver len P_XQY llm d R =
      dualLPSolver (avgRateVec len P_XQY) (avgDistVec len P_XQY llm d) R :=
  rfl

/-- Exactness of the dual breakpoint algorithm for the average query-aware operational
distortion-rate function whenever `d` is nonnegative and `minAchievableRate len P_XQY ≤ R`. -/
theorem avgQueryAwareDualLPSolver_eq_avgQueryAwareDistortionRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    avgQueryAwareDualLPSolver len P_XQY llm d R =
      avgQueryAwareDistortionRate len P_XQY llm d R := by
  rw [avgQueryAwareDualLPSolver_def, avgQueryAwareDistortionRate_eq_dualLP len P_XQY llm hd hR,
    dualLPSolver_eq_separableDualVal]
  rwa [← avgQueryAwareMinRate_def, avgQueryAwareMinRate_eq_minAchievableRate]

/-- Extended real-valued dual breakpoint algorithm for average query-aware prompt compression. -/
noncomputable def avgQueryAwareDualLPSolverEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) : EReal :=
  dualLPSolverEReal (avgRateVec len P_XQY) (avgDistVec len P_XQY llm d) R

theorem avgQueryAwareDualLPSolverEReal_def {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) (R : ℝ) :
    avgQueryAwareDualLPSolverEReal len P_XQY llm d R =
      dualLPSolverEReal (avgRateVec len P_XQY) (avgDistVec len P_XQY llm d) R :=
  rfl

/-- Extended real-valued exactness of the dual breakpoint algorithm for average query-aware
prompt compression across all rate budgets `R : ℝ`. -/
theorem avgQueryAwareDualLPSolverEReal_eq {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    avgQueryAwareDualLPSolverEReal len P_XQY llm d R =
      avgQueryAwareDistortionRateEReal len P_XQY llm d R := by
  rw [avgQueryAwareDualLPSolverEReal_def, dualLPSolverEReal_eq_separableDualValEReal,
    ← avgQueryAwareDistortionRateEReal_eq_dualLPEReal len P_XQY llm d R]

/-- Dual breakpoint algorithm instantiated for the conditional query-aware LP at query `q`. -/
noncomputable def condQueryAwareDualLPSolver {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) : ℝ :=
  dualLPSolver (condRateVec len P_XQY q hq) (condDistVec len P_XQY llm d q hq) R

theorem condQueryAwareDualLPSolver_def {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDualLPSolver len P_XQY llm d q hq R =
      dualLPSolver (condRateVec len P_XQY q hq) (condDistVec len P_XQY llm d q hq) R :=
  rfl

/-- Exactness of the dual breakpoint algorithm for the conditional query-aware operational
distortion-rate function at query `q` whenever `d` is nonnegative and
`condQueryAwareMinRate len P_XQY q hq ≤ R`. -/
theorem condQueryAwareDualLPSolver_eq_condQueryAwareDistortionRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) (q : Q) (hq : 0 < marginalQ P_XQY q) {R : ℝ}
    (hR : condQueryAwareMinRate len P_XQY q hq ≤ R) :
    condQueryAwareDualLPSolver len P_XQY llm d q hq R =
      condQueryAwareDistortionRate len P_XQY llm d q hq R := by
  rw [condQueryAwareDualLPSolver_def,
    condQueryAwareDistortionRate_eq_dualLP len P_XQY llm hd q hq hR,
    dualLPSolver_eq_separableDualVal]
  rwa [← condQueryAwareMinRate_def]

/-- Extended real-valued dual breakpoint algorithm for conditional query-aware prompt compression
at query `q`. -/
noncomputable def condQueryAwareDualLPSolverEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) : EReal :=
  dualLPSolverEReal (condRateVec len P_XQY q hq) (condDistVec len P_XQY llm d q hq) R

theorem condQueryAwareDualLPSolverEReal_def {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDualLPSolverEReal len P_XQY llm d q hq R =
      dualLPSolverEReal (condRateVec len P_XQY q hq) (condDistVec len P_XQY llm d q hq) R :=
  rfl

/-- Extended real-valued exactness of the dual breakpoint algorithm for conditional query-aware
prompt compression at query `q` across all rate budgets `R : ℝ`. -/
theorem condQueryAwareDualLPSolverEReal_eq {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (q : Q) (hq : 0 < marginalQ P_XQY q) (R : ℝ) :
    condQueryAwareDualLPSolverEReal len P_XQY llm d q hq R =
      condQueryAwareDistortionRateEReal len P_XQY llm d q hq R := by
  rw [condQueryAwareDualLPSolverEReal_def, dualLPSolverEReal_eq_separableDualValEReal,
    ← condQueryAwareDistortionRateEReal_eq_dualLPEReal len P_XQY llm d q hq R]

end QueryAwareDualSolvers

/-! ### Joint intended-domain witness and strict separation benchmarks -/

section SeparationBenchmarks

instance instNonemptyBoundedTokenSeq (V : Type*) [Nonempty V] (maxLen : ℕ) [NeZero maxLen] :
    Nonempty (BoundedTokenSeq V maxLen) :=
  nonempty_boundedTokenSeq V (NeZero.pos maxLen)

/-- Length-1 token sequence `[true]` in `BoundedTokenSeq Bool 2`. -/
def benchmarkPromptT : BoundedTokenSeq Bool 2 :=
  ⟨[true], Nat.zero_lt_succ 0, Nat.le_succ 1⟩

/-- Length-1 token sequence `[false]` in `BoundedTokenSeq Bool 2`. -/
def benchmarkPromptF : BoundedTokenSeq Bool 2 :=
  ⟨[false], Nat.zero_lt_succ 0, Nat.le_succ 1⟩

/-- Length-2 token sequence `[true, true]` in `BoundedTokenSeq Bool 2`. -/
def benchmarkPromptTT : BoundedTokenSeq Bool 2 :=
  ⟨[true, true], Nat.zero_lt_succ 1, le_rfl⟩

/-- Length-2 token sequence `[false, false]` in `BoundedTokenSeq Bool 2`. -/
def benchmarkPromptFF : BoundedTokenSeq Bool 2 :=
  ⟨[false, false], Nat.zero_lt_succ 1, le_rfl⟩

private lemma prompt_T_ne_F : benchmarkPromptT ≠ benchmarkPromptF := by
  intro h; have := congrArg BoundedTokenSeq.val h; simp_all [benchmarkPromptT, benchmarkPromptF]

private lemma prompt_T_ne_TT : benchmarkPromptT ≠ benchmarkPromptTT := by
  intro h; have := congrArg BoundedTokenSeq.val h; simp_all [benchmarkPromptT, benchmarkPromptTT]

private lemma prompt_T_ne_FF : benchmarkPromptT ≠ benchmarkPromptFF := by
  intro h; have := congrArg BoundedTokenSeq.val h; simp_all [benchmarkPromptT, benchmarkPromptFF]

private lemma prompt_F_ne_TT : benchmarkPromptF ≠ benchmarkPromptTT := by
  intro h; have := congrArg BoundedTokenSeq.val h; simp_all [benchmarkPromptF, benchmarkPromptTT]

private lemma prompt_F_ne_FF : benchmarkPromptF ≠ benchmarkPromptFF := by
  intro h; have := congrArg BoundedTokenSeq.val h; simp_all [benchmarkPromptF, benchmarkPromptFF]

private lemma prompt_TT_ne_FF : benchmarkPromptTT ≠ benchmarkPromptFF := by
  intro h; have := congrArg BoundedTokenSeq.val h; simp_all [benchmarkPromptTT, benchmarkPromptFF]

/-- Four-sample dataset over `BoundedTokenSeq Bool 2 × Fin 2 × Fin 2` combining prompts of
lengths `1` and `2` across both queries. -/
def benchmarkSamples : List (BoundedTokenSeq Bool 2 × Fin 2 × Fin 2) :=
  [ (benchmarkPromptT, 0, 0),
    (benchmarkPromptTT, 0, 1),
    (benchmarkPromptTT, 1, 0),
    (benchmarkPromptFF, 1, 1) ]

/-- The four-sample benchmark dataset is nonempty. -/
theorem benchmarkSamples_ne_nil : benchmarkSamples ≠ [] := by
  simp [benchmarkSamples]

/-- Empirical joint prompt-query-answer distribution `P_XQY` for the separation benchmark. -/
noncomputable def benchmarkPMF : PMF (BoundedTokenSeq Bool 2 × Fin 2 × Fin 2) :=
  empiricalPMF benchmarkSamples benchmarkSamples_ne_nil

/-- Two-point full-support distribution on `Fin 2` placing mass `4 / 5` on `1` when `b` holds
and `4 / 5` on `0` otherwise. -/
noncomputable def twoPointPMF (b : Bool) : PMF (Fin 2) :=
  PMF.ofFintype (fun y : Fin 2 ↦ if (y == 1) == b then (4 / 5 : ℝ≥0∞) else (1 / 5 : ℝ≥0∞))
    (by
      rw [Fin.sum_univ_two]
      cases b
      · change (4 : ℝ≥0∞) / 5 + 1 / 5 = 1
        have h41 : (4 : ℝ≥0∞) + 1 = 5 := by norm_num
        rw [← ENNReal.add_div, h41]; exact ENNReal.div_self (by norm_num) (by norm_num)
      · change (1 : ℝ≥0∞) / 5 + 4 / 5 = 1
        have h14 : (1 : ℝ≥0∞) + 4 = 5 := by norm_num
        rw [← ENNReal.add_div, h14]; exact ENNReal.div_self (by norm_num) (by norm_num))

private lemma twoPointPMF_pos (b : Bool) (y : Fin 2) : 0 < twoPointPMF b y := by
  dsimp only [twoPointPMF]; rw [PMF.ofFintype_apply]
  cases b <;> rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;> norm_num

private lemma argmaxPMF_twoPointPMF_false : argmaxPMF (twoPointPMF false) = 0 := by
  have hspec := argmaxPMF_spec (twoPointPMF false) 0
  have h0 : (twoPointPMF false 0).toReal = 4 / 5 := by simp [twoPointPMF]
  have h1 : (twoPointPMF false 1).toReal = 1 / 5 := by simp [twoPointPMF]
  rcases Fin.exists_fin_two.mp ⟨argmaxPMF (twoPointPMF false), rfl⟩ with h | h
  · exact h
  · rw [h, h0, h1] at hspec; norm_num at hspec

private lemma argmaxPMF_twoPointPMF_true : argmaxPMF (twoPointPMF true) = 1 := by
  have hspec := argmaxPMF_spec (twoPointPMF true) 1
  have h0 : (twoPointPMF true 0).toReal = 1 / 5 := by simp [twoPointPMF]
  have h1 : (twoPointPMF true 1).toReal = 4 / 5 := by simp [twoPointPMF]
  rcases Fin.exists_fin_two.mp ⟨argmaxPMF (twoPointPMF true), rfl⟩ with h | h
  · rw [h, h0, h1] at hspec; norm_num at hspec
  · exact h

private lemma zeroOneLoss_twoPointPMF (b : Bool) (y : Fin 2) :
    zeroOneLoss y (twoPointPMF b) = if (y == 1) == b then 0 else 1 := by
  rw [zeroOneLoss_def]
  cases b <;> [rw [argmaxPMF_twoPointPMF_false]; rw [argmaxPMF_twoPointPMF_true]] <;>
    (rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;> rfl)

/-- Full-support black-box LLM output distribution `llm(m, q)` on `Fin 2`. -/
noncomputable def benchmarkLLM (m : BoundedTokenSeq Bool 2) (q : Fin 2) : PMF (Fin 2) :=
  twoPointPMF (if q = 0 then decide (m = benchmarkPromptTT)
    else decide (m = benchmarkPromptF ∨ m = benchmarkPromptTT))

private lemma benchmarkLLM_pos (m : BoundedTokenSeq Bool 2) (q y : Fin 2) :
    0 < benchmarkLLM m q y := by
  rw [benchmarkLLM]; exact twoPointPMF_pos _ y

private lemma sum_benchmarkPMF_mul
    (f : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2 → ℝ) :
    ∑ z : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2, (benchmarkPMF z).toReal * f z =
      (f (benchmarkPromptT, 0, 0) + f (benchmarkPromptTT, 0, 1) +
        f (benchmarkPromptTT, 1, 0) + f (benchmarkPromptFF, 1, 1)) / 4 := by
  classical
  let s₀ : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2 := (benchmarkPromptT, 0, 0)
  let s₁ : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2 := (benchmarkPromptTT, 0, 1)
  let s₂ : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2 := (benchmarkPromptTT, 1, 0)
  let s₃ : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2 := (benchmarkPromptFF, 1, 1)
  let supp : Finset (BoundedTokenSeq Bool 2 × Fin 2 × Fin 2) := {s₀, s₁, s₂, s₃}
  have hsub :
      ∑ z : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2, (benchmarkPMF z).toReal * f z =
        ∑ z ∈ supp, (benchmarkPMF z).toReal * f z := by
    refine (Finset.sum_subset (Finset.subset_univ supp) fun z _ hz ↦ ?_).symm
    have hnot : z ∉ benchmarkSamples := by
      simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [benchmarkSamples, s₀, s₁, s₂, s₃, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    rw [benchmarkPMF, empiricalPMF_apply, List.count_eq_zero.mpr hnot]; simp
  have hnodup : benchmarkSamples.Nodup := by simp [benchmarkSamples, prompt_TT_ne_FF]
  have hc : ∀ s ∈ supp, (benchmarkPMF s).toReal = 1 / 4 := by
    intro s hs
    have hmem : s ∈ benchmarkSamples := by simpa [supp, benchmarkSamples, s₀, s₁, s₂, s₃] using hs
    rw [benchmarkPMF, empiricalPMF_apply, List.count_eq_one_of_mem hnodup hmem]
    norm_num [benchmarkSamples]
  rw [hsub,
    Finset.sum_insert (by simp [s₀, s₁, s₂, s₃]),
    Finset.sum_insert (by simp [s₁, s₂, s₃, prompt_TT_ne_FF]),
    Finset.sum_insert (by simp [s₂, s₃, prompt_TT_ne_FF]),
    Finset.sum_singleton, hc s₀ (by simp [supp]), hc s₁ (by simp [supp]),
    hc s₂ (by simp [supp]), hc s₃ (by simp [supp])]
  ring

private lemma sum_benchmarkPMF_xq (f : BoundedTokenSeq Bool 2 → Fin 2 → Fin 2 → ℝ) :
    ∑ x : BoundedTokenSeq Bool 2, ∑ q : Fin 2, ∑ y : Fin 2,
        (benchmarkPMF (x, q, y)).toReal * f x q y =
      (f benchmarkPromptT 0 0 + f benchmarkPromptTT 0 1 +
        f benchmarkPromptTT 1 0 + f benchmarkPromptFF 1 1) / 4 := by
  have hprod :
      ∑ x : BoundedTokenSeq Bool 2, ∑ q : Fin 2, ∑ y : Fin 2,
          (benchmarkPMF (x, q, y)).toReal * f x q y =
        ∑ z : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2,
          (benchmarkPMF z).toReal * f z.1 z.2.1 z.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hprod, sum_benchmarkPMF_mul]

private lemma sum_benchmark_prompts_eq (f : BoundedTokenSeq Bool 2 → ℝ)
    (h0 : ∀ x, x ≠ benchmarkPromptT → x ≠ benchmarkPromptTT → x ≠ benchmarkPromptFF → f x = 0) :
    ∑ x : BoundedTokenSeq Bool 2, f x =
      f benchmarkPromptT + f benchmarkPromptTT + f benchmarkPromptFF := by
  have hsub :
      ∑ x : BoundedTokenSeq Bool 2, f x =
        ∑ x ∈ ({benchmarkPromptT, benchmarkPromptTT, benchmarkPromptFF} :
          Finset (BoundedTokenSeq Bool 2)), f x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h0 x hx.1 hx.2.1 hx.2.2
  rw [hsub, Finset.sum_insert (by simp [prompt_T_ne_TT, prompt_T_ne_FF]),
    Finset.sum_insert (by simp [prompt_TT_ne_FF]), Finset.sum_singleton]
  ring

private lemma toReal_benchmarkPMF_apply (x : BoundedTokenSeq Bool 2) (q y : Fin 2) :
    (benchmarkPMF (x, q, y)).toReal =
      ((if x = benchmarkPromptT ∧ q = 0 ∧ y = 0 then (1 : ℝ) else 0) +
        (if x = benchmarkPromptTT ∧ q = 0 ∧ y = 1 then 1 else 0) +
        (if x = benchmarkPromptTT ∧ q = 1 ∧ y = 0 then 1 else 0) +
        (if x = benchmarkPromptFF ∧ q = 1 ∧ y = 1 then 1 else 0)) / 4 := by
  have hsum : (benchmarkPMF (x, q, y)).toReal =
      ∑ z : BoundedTokenSeq Bool 2 × Fin 2 × Fin 2,
        (benchmarkPMF z).toReal * (if z = (x, q, y) then 1 else 0) := by
    rw [Fintype.sum_eq_single (x, q, y)]
    · simp
    · intro z hz; simp [hz]
  rw [hsum, sum_benchmarkPMF_mul]; simp [Prod.ext_iff, eq_comm]

private lemma toReal_marginalX_benchmarkPMF (x : BoundedTokenSeq Bool 2) :
    (marginalX benchmarkPMF x).toReal =
      ((if benchmarkPromptT = x then (1 : ℝ) else 0) +
        (if benchmarkPromptTT = x then 1 else 0) +
        (if benchmarkPromptTT = x then 1 else 0) +
        (if benchmarkPromptFF = x then 1 else 0)) / 4 := by
  rw [marginalX_apply, ENNReal.toReal_sum fun q _ ↦
    ENNReal.sum_ne_top.mpr fun y _ ↦ PMF.apply_ne_top _ _]
  simp_rw [ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _, toReal_benchmarkPMF_apply,
    Fin.sum_univ_two]
  simp [eq_comm]; ring

private lemma toReal_marginalQ_benchmarkPMF (q : Fin 2) :
    (marginalQ benchmarkPMF q).toReal = 1 / 2 := by
  rw [marginalQ_apply, ENNReal.toReal_sum fun x _ ↦
    ENNReal.sum_ne_top.mpr fun y _ ↦ PMF.apply_ne_top _ _]
  simp_rw [ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _]
  have hsum : ∑ x : BoundedTokenSeq Bool 2, ∑ y : Fin 2, (benchmarkPMF (x, q, y)).toReal =
      ∑ x : BoundedTokenSeq Bool 2, ∑ q' : Fin 2, ∑ y : Fin 2,
        (benchmarkPMF (x, q', y)).toReal * (if q' = q then 1 else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    symm
    rw [Fintype.sum_eq_single q]
    · simp
    · intro q' hq'; exact Finset.sum_eq_zero fun y _ ↦ by simp [hq']
  rw [hsum, sum_benchmarkPMF_xq]
  rcases Fin.exists_fin_two.mp ⟨q, rfl⟩ with rfl | rfl <;> norm_num

private lemma marginalQ_benchmarkPMF_pos (q : Fin 2) :
    0 < marginalQ benchmarkPMF q := by
  by_contra h0
  have hle : marginalQ benchmarkPMF q = 0 := le_zero_iff.mp (not_lt.mp h0)
  have hr : (marginalQ benchmarkPMF q).toReal = 0 := by simp [hle]
  rw [toReal_marginalQ_benchmarkPMF] at hr; norm_num at hr

private lemma toReal_condXYGivenQ_benchmarkPMF (q : Fin 2)
    (hq : 0 < marginalQ benchmarkPMF q) (x : BoundedTokenSeq Bool 2) (y : Fin 2) :
    ((condXYGivenQ benchmarkPMF q hq) (x, y)).toReal = 2 * (benchmarkPMF (x, q, y)).toReal := by
  rw [toReal_condXYGivenQ_apply, toReal_marginalQ_benchmarkPMF]; ring

private lemma toReal_condXGivenQ_benchmarkPMF (q : Fin 2)
    (hq : 0 < marginalQ benchmarkPMF q) (x : BoundedTokenSeq Bool 2) :
    ((condXGivenQ benchmarkPMF q hq) x).toReal =
      2 * ((benchmarkPMF (x, q, 0)).toReal + (benchmarkPMF (x, q, 1)).toReal) := by
  rw [toReal_condXGivenQ_apply, toReal_marginalQ_benchmarkPMF, marginalXQ_apply,
    ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _, Fin.sum_univ_two]
  ring

private lemma logLoss_nonneg_all {Y : Type*} (y : Y) (p : PMF Y) : 0 ≤ logLoss y p := by
  by_cases h0 : p y = 0
  · simp [logLoss_def, h0]
  · exact logLoss_nonneg (pos_iff_ne_zero.mpr h0)

private lemma mem_activePrompts_len_one {X : Type*} [Fintype X] [DecidableEq X]
    (len : X → ℕ) (hlen : ∀ x, 0 < len x) {x m : X} (hx : len x = 1)
    (hm : m ∈ activePrompts len x) : m = x :=
  eq_self_of_mem_activePrompts_of_len_eq hm
    (by have := len_le_of_mem_activePrompts hm; have := hlen m; omega)

private lemma mem_activePrompts_benchmarkPromptTT {m : BoundedTokenSeq Bool 2}
    (hm : m ∈ activePrompts BoundedTokenSeq.len benchmarkPromptTT) :
    m = benchmarkPromptT ∨ m = benchmarkPromptF ∨ m = benchmarkPromptTT := by
  have hle : m.len ≤ 2 := len_le_of_mem_activePrompts hm
  have hpos : 0 < m.len := m.len_pos
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hlen1 : m.val.length = 1 := by rw [BoundedTokenSeq.len_def] at hlt hpos; omega
    match hm_val : m.val with
    | [] => simp [hm_val] at hlen1
    | [true] => left; exact BoundedTokenSeq.ext hm_val
    | [false] => right; left; exact BoundedTokenSeq.ext hm_val
    | _ :: _ :: _ => simp [hm_val] at hlen1
  · right; right; exact eq_self_of_mem_activePrompts_of_len_eq hm heq

private lemma minAchievableRate_benchmarkPMF_eq :
    minAchievableRate BoundedTokenSeq.len benchmarkPMF = 5 / 8 := by
  rw [minAchievableRate_def]
  have hminT :
      ((((activePrompts BoundedTokenSeq.len benchmarkPromptT).image
        BoundedTokenSeq.len).min'
        ((activePrompts_nonempty BoundedTokenSeq.len benchmarkPromptT).image
          BoundedTokenSeq.len) : ℕ) : ℝ) / (benchmarkPromptT.len : ℝ) = 1 := by
    have hnat :
        ((activePrompts BoundedTokenSeq.len benchmarkPromptT).image
          BoundedTokenSeq.len).min'
          ((activePrompts_nonempty BoundedTokenSeq.len benchmarkPromptT).image
            BoundedTokenSeq.len) = 1 := by
      refine le_antisymm
        (Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨benchmarkPromptT, self_mem_activePrompts _ _, rfl⟩))
        (Finset.le_min' _ _ _ fun v hv ↦ ?_)
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
      rw [mem_activePrompts_len_one BoundedTokenSeq.len BoundedTokenSeq.len_pos rfl hm]; rfl
    rw [hnat]; norm_num [benchmarkPromptT, BoundedTokenSeq.len_def]
  have hmin_two : ∀ x : BoundedTokenSeq Bool 2, x.len = 2 →
      ((((activePrompts BoundedTokenSeq.len x).image BoundedTokenSeq.len).min'
        ((activePrompts_nonempty BoundedTokenSeq.len x).image BoundedTokenSeq.len) : ℕ) : ℝ) /
        (x.len : ℝ) = 1 / 2 := by
    intro x hx
    have hactT : benchmarkPromptT ∈ activePrompts BoundedTokenSeq.len x := by
      rw [mem_activePrompts]; left; have h1 : benchmarkPromptT.len = 1 := rfl; omega
    have hnat :
        ((activePrompts BoundedTokenSeq.len x).image BoundedTokenSeq.len).min'
          ((activePrompts_nonempty BoundedTokenSeq.len x).image BoundedTokenSeq.len) = 1 := by
      refine le_antisymm
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨benchmarkPromptT, hactT, rfl⟩))
        (Finset.le_min' _ _ _ fun v hv ↦ ?_)
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv; exact m.len_pos
    rw [hnat, hx]; norm_num
  rw [sum_benchmark_prompts_eq _ fun x h1 h2 h3 ↦ by
    have hmx : (marginalX benchmarkPMF x).toReal = 0 := by
      rw [toReal_marginalX_benchmarkPMF]; simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]
    rw [hmx, zero_mul, zero_div]]
  simp_rw [mul_div_assoc]
  rw [hminT, hmin_two benchmarkPromptTT rfl, hmin_two benchmarkPromptFF rfl,
    toReal_marginalX_benchmarkPMF benchmarkPromptT,
    toReal_marginalX_benchmarkPMF benchmarkPromptTT,
    toReal_marginalX_benchmarkPMF benchmarkPromptFF]
  simp only [↓reduceIte, prompt_T_ne_TT, prompt_T_ne_TT.symm,
    prompt_T_ne_FF, prompt_T_ne_FF.symm, prompt_TT_ne_FF, prompt_TT_ne_FF.symm]
  norm_num

private lemma condQueryAwareMinRate_benchmarkPMF_le (q : Fin 2)
    (hq : 0 < marginalQ benchmarkPMF q) :
    condQueryAwareMinRate BoundedTokenSeq.len benchmarkPMF q hq ≤ 3 / 4 := by
  rw [condQueryAwareMinRate_def, separableMinRate_def]
  have hle_T :
      (Finset.univ.image fun m : activePrompts BoundedTokenSeq.len benchmarkPromptT ↦
          condRateVec BoundedTokenSeq.len benchmarkPMF q hq benchmarkPromptT m).min'
        (Finset.univ_nonempty.image _) ≤
        ((condXGivenQ benchmarkPMF q hq) benchmarkPromptT).toReal := by
    refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨benchmarkPromptT, self_mem_activePrompts _ _⟩))).trans_eq ?_
    rw [condRateVec_def]; simp [benchmarkPromptT, BoundedTokenSeq.len_def]
  have hle_two : ∀ x : BoundedTokenSeq Bool 2, x.len = 2 →
      (Finset.univ.image fun m : activePrompts BoundedTokenSeq.len x ↦
          condRateVec BoundedTokenSeq.len benchmarkPMF q hq x m).min'
        (Finset.univ_nonempty.image _) ≤
        ((condXGivenQ benchmarkPMF q hq) x).toReal / 2 := by
    intro x hx
    have hactT : benchmarkPromptT ∈ activePrompts BoundedTokenSeq.len x := by
      rw [mem_activePrompts]; left; have h1 : benchmarkPromptT.len = 1 := rfl; omega
    refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨benchmarkPromptT, hactT⟩))).trans_eq ?_
    rw [condRateVec_def, hx]
    simp [benchmarkPromptT, BoundedTokenSeq.len_def, div_eq_mul_inv]
  rw [sum_benchmark_prompts_eq _ fun x h1 h2 h3 ↦ by
    have hcx : ((condXGivenQ benchmarkPMF q hq) x).toReal = 0 := by
      rw [toReal_condXGivenQ_benchmarkPMF, toReal_benchmarkPMF_apply, toReal_benchmarkPMF_apply]
      simp [h1, h2, h3]
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun v hv ↦ ?_)
    · refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ
        ⟨x, self_mem_activePrompts _ _⟩))).trans_eq ?_
      rw [condRateVec_def, hcx, zero_mul]
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv; rw [condRateVec_def, hcx, zero_mul]]
  calc
    _ ≤ ((condXGivenQ benchmarkPMF q hq) benchmarkPromptT).toReal +
        ((condXGivenQ benchmarkPMF q hq) benchmarkPromptTT).toReal / 2 +
        ((condXGivenQ benchmarkPMF q hq) benchmarkPromptFF).toReal / 2 :=
      add_le_add (add_le_add hle_T (hle_two benchmarkPromptTT rfl))
        (hle_two benchmarkPromptFF rfl)
    _ ≤ 3 / 4 := by
      simp_rw [toReal_condXGivenQ_benchmarkPMF, toReal_benchmarkPMF_apply]
      rcases Fin.exists_fin_two.mp ⟨q, rfl⟩ with rfl | rfl <;>
        simp [prompt_T_ne_TT, prompt_T_ne_TT.symm, prompt_T_ne_FF, prompt_T_ne_FF.symm,
          prompt_TT_ne_FF, prompt_TT_ne_FF.symm] <;>
        norm_num

/-- Joint intended-domain witness establishing simultaneous satisfiability of all operational,
LP duality, dual breakpoint algorithm, monotonicity, and convexity hypotheses on a genuine
token-sequence model over `BoundedTokenSeq Bool 2` with full-support LLM outputs under both
`zeroOneLoss` and `logLoss`. -/
theorem intendedDomain_joint_witness :
    (∀ m q y, 0 < benchmarkLLM m q y) ∧
    (∀ q, 0 < marginalQ benchmarkPMF q) ∧
    minAchievableRate BoundedTokenSeq.len benchmarkPMF ≤ 3 / 4 ∧
    (∀ (q : Fin 2) (hq : 0 < marginalQ benchmarkPMF q),
      condQueryAwareMinRate BoundedTokenSeq.len benchmarkPMF q hq ≤ 3 / 4) ∧
    (∀ d : Fin 2 → PMF (Fin 2) → ℝ, (d = zeroOneLoss ∨ d = logLoss) →
      (∀ y p, 0 ≤ d y p) ∧
      (∀ R, minAchievableRate BoundedTokenSeq.len benchmarkPMF ≤ R →
        distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d R =
          agnosticDualLP BoundedTokenSeq.len benchmarkPMF benchmarkLLM d R ∧
        agnosticDualLPSolver BoundedTokenSeq.len benchmarkPMF benchmarkLLM d R =
          distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d R ∧
        avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d R =
          separableDualVal (avgDistVec BoundedTokenSeq.len benchmarkPMF benchmarkLLM d)
            (avgRateVec BoundedTokenSeq.len benchmarkPMF) R ∧
        avgQueryAwareDualLPSolver BoundedTokenSeq.len benchmarkPMF benchmarkLLM d R =
          avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d R) ∧
      (∀ (q : Fin 2) (hq : 0 < marginalQ benchmarkPMF q) (R : ℝ),
        condQueryAwareMinRate BoundedTokenSeq.len benchmarkPMF q hq ≤ R →
          condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d q hq R =
            separableDualVal (condDistVec BoundedTokenSeq.len benchmarkPMF benchmarkLLM d q hq)
              (condRateVec BoundedTokenSeq.len benchmarkPMF q hq) R ∧
          condQueryAwareDualLPSolver BoundedTokenSeq.len benchmarkPMF benchmarkLLM d q hq R =
            condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d q hq R) ∧
      distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d 1 ≤
        compressorDistortion benchmarkPMF benchmarkLLM d
          (identityCompressor (BoundedTokenSeq Bool 2)) ∧
      AntitoneOn (distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d)
        (Set.Ici (minAchievableRate BoundedTokenSeq.len benchmarkPMF)) ∧
      ConvexOn ℝ (Set.Ici (minAchievableRate BoundedTokenSeq.len benchmarkPMF))
        (distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM d)) := by
  refine ⟨benchmarkLLM_pos, marginalQ_benchmarkPMF_pos, ?_, condQueryAwareMinRate_benchmarkPMF_le,
    fun d hd_choice ↦ ?_⟩
  · rw [minAchievableRate_benchmarkPMF_eq]; norm_num
  · have hd : ∀ y p, 0 ≤ d y p := by
      rcases hd_choice with rfl | rfl
      · exact zeroOneLoss_nonneg
      · exact logLoss_nonneg_all
    refine ⟨hd, fun R hR ↦ ?_, fun q hq R hR ↦ ?_,
      distortionRate_le_noCompression BoundedTokenSeq.len benchmarkPMF benchmarkLLM
        BoundedTokenSeq.len_pos hd,
      distortionRate_antitoneOn BoundedTokenSeq.len benchmarkPMF benchmarkLLM hd,
      distortionRate_convexOn BoundedTokenSeq.len benchmarkPMF benchmarkLLM hd⟩
    · exact ⟨(distortionRate_eq_agnosticDualLP BoundedTokenSeq.len
          benchmarkPMF benchmarkLLM hd hR).1,
        agnosticDualLPSolver_eq_distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM hd hR,
        avgQueryAwareDistortionRate_eq_dualLP BoundedTokenSeq.len benchmarkPMF benchmarkLLM hd hR,
        avgQueryAwareDualLPSolver_eq_avgQueryAwareDistortionRate BoundedTokenSeq.len
          benchmarkPMF benchmarkLLM hd hR⟩
    · exact ⟨condQueryAwareDistortionRate_eq_dualLP BoundedTokenSeq.len benchmarkPMF benchmarkLLM
          hd q hq hR,
        condQueryAwareDualLPSolver_eq_condQueryAwareDistortionRate BoundedTokenSeq.len
          benchmarkPMF benchmarkLLM hd q hq hR⟩

private lemma sum_pure_mul {α : Type*} [Fintype α] (a : α) (g : α → ℝ) :
    ∑ m : α, (PMF.pure a m).toReal * g m = g a := by
  classical
  exact (Fintype.sum_eq_single a fun m hm ↦ by simp [PMF.pure_apply, hm]).trans (by simp)

private lemma loss_benchmarkLLM (y : Fin 2) (m : BoundedTokenSeq Bool 2) (q : Fin 2) :
    zeroOneLoss y (benchmarkLLM m q) =
      if (y == 1) == (if q = 0 then decide (m = benchmarkPromptTT)
        else decide (m = benchmarkPromptF ∨ m = benchmarkPromptTT)) then 0 else 1 := by
  rw [benchmarkLLM, zeroOneLoss_twoPointPMF]

private lemma sum_benchmarkPromptTT_eq (p : PMF (BoundedTokenSeq Bool 2))
    (hp : ∀ m, m ∉ activePrompts BoundedTokenSeq.len benchmarkPromptTT → p m = 0)
    (g : BoundedTokenSeq Bool 2 → ℝ) :
    ∑ m : BoundedTokenSeq Bool 2, (p m).toReal * g m =
      (p benchmarkPromptT).toReal * g benchmarkPromptT +
        (p benchmarkPromptF).toReal * g benchmarkPromptF +
        (p benchmarkPromptTT).toReal * g benchmarkPromptTT := by
  have hsub :
      ∑ m : BoundedTokenSeq Bool 2, (p m).toReal * g m =
        ∑ m ∈ ({benchmarkPromptT, benchmarkPromptF, benchmarkPromptTT} :
          Finset (BoundedTokenSeq Bool 2)), (p m).toReal * g m := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
    have hnot : m ∉ activePrompts BoundedTokenSeq.len benchmarkPromptTT := by
      intro hact
      rcases mem_activePrompts_benchmarkPromptTT hact with rfl | rfl | rfl <;> simp at hm
    simp [hp m hnot]
  rw [hsub, Finset.sum_insert (by simp [prompt_T_ne_F, prompt_T_ne_TT]),
    Finset.sum_insert (by simp [prompt_F_ne_TT]), Finset.sum_singleton]
  ring

private lemma sum_swap_comp {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P : PMF (X × Q × Y)) (comp : X → PMF X) (f : X → Q → Y → X → ℝ) :
    ∑ x : X, ∑ m : X, (comp x m).toReal * ∑ q : Q, ∑ y : Y, (P (x, q, y)).toReal * f x q y m =
      ∑ x : X, ∑ q : Q, ∑ y : Y, (P (x, q, y)).toReal * ∑ m : X, (comp x m).toReal * f x q y m := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; ring

private lemma sum_swap_qaware {X Q Y : Type*} [Fintype X] [Fintype Q] [Fintype Y]
    (P : PMF (X × Q × Y)) (qcomp : X → Q → PMF X) (f : X → Q → Y → X → ℝ) :
    ∑ x : X, ∑ q : Q, ∑ m : X,
        (qcomp x q m).toReal * ∑ y : Y, (P (x, q, y)).toReal * f x q y m =
      ∑ x : X, ∑ q : Q, ∑ y : Y,
        (P (x, q, y)).toReal * ∑ m : X, (qcomp x q m).toReal * f x q y m := by
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; ring

private noncomputable def sepAgnosticComp :
    BoundedTokenSeq Bool 2 → PMF (BoundedTokenSeq Bool 2) :=
  fun x ↦ if x = benchmarkPromptTT then PMF.pure benchmarkPromptT
    else if x = benchmarkPromptFF then PMF.pure benchmarkPromptF
    else PMF.pure x

private lemma isCompressor_sepAgnosticComp :
    IsCompressor BoundedTokenSeq.len sepAgnosticComp := by
  rw [isCompressor_iff]; intro x m hm; dsimp only [sepAgnosticComp] at hm
  split_ifs at hm with h1 h2 <;> rw [PMF.pure_apply] at hm <;> split_ifs at hm with h
  · left; subst h h1; decide
  · exact False.elim (hm rfl)
  · left; subst h h2; decide
  · exact False.elim (hm rfl)
  · exact Or.inr h
  · exact False.elim (hm rfl)

private lemma compressorRate_sepAgnosticComp :
    compressorRate BoundedTokenSeq.len benchmarkPMF sepAgnosticComp = 5 / 8 := by
  rw [compressorRate_eq_sum]
  simp_rw [marginalX_apply, ENNReal.toReal_sum fun q _ ↦
    ENNReal.sum_ne_top.mpr fun y _ ↦ PMF.apply_ne_top _ _]
  simp_rw [ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _, Finset.sum_mul, sum_benchmarkPMF_xq]
  simp only [sepAgnosticComp, prompt_T_ne_TT, prompt_T_ne_FF, prompt_TT_ne_FF.symm, ↓reduceIte]
  rw [sum_pure_mul, sum_pure_mul, sum_pure_mul]
  norm_num [benchmarkPromptT, benchmarkPromptF, benchmarkPromptTT, benchmarkPromptFF,
    BoundedTokenSeq.len_def]

private lemma compressorDistortion_benchmarkPMF_eq
    (comp : BoundedTokenSeq Bool 2 → PMF (BoundedTokenSeq Bool 2)) :
    compressorDistortion benchmarkPMF benchmarkLLM zeroOneLoss comp =
      ((∑ m, (comp benchmarkPromptT m).toReal * zeroOneLoss 0 (benchmarkLLM m 0)) +
        (∑ m, (comp benchmarkPromptTT m).toReal * zeroOneLoss 1 (benchmarkLLM m 0)) +
        (∑ m, (comp benchmarkPromptTT m).toReal * zeroOneLoss 0 (benchmarkLLM m 1)) +
        (∑ m, (comp benchmarkPromptFF m).toReal * zeroOneLoss 1 (benchmarkLLM m 1))) / 4 := by
  rw [compressorDistortion_eq_sum, sum_swap_comp, sum_benchmarkPMF_xq]

private lemma distortionRate_benchmarkPMF_eq {R : ℝ} (hR : 5 / 8 ≤ R) :
    distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM zeroOneLoss R = 1 / 4 := by
  rw [distortionRate_def]
  set S : Set ℝ := {D : ℝ | ∃ comp, IsCompressor BoundedTokenSeq.len comp ∧
    compressorRate BoundedTokenSeq.len benchmarkPMF comp ≤ R ∧
    compressorDistortion benchmarkPMF benchmarkLLM zeroOneLoss comp = D}
  have hdist_sep : compressorDistortion benchmarkPMF benchmarkLLM zeroOneLoss sepAgnosticComp =
      1 / 4 := by
    rw [compressorDistortion_benchmarkPMF_eq]
    simp only [sepAgnosticComp, prompt_T_ne_TT, prompt_T_ne_FF, prompt_TT_ne_FF.symm, ↓reduceIte]
    rw [sum_pure_mul, sum_pure_mul, sum_pure_mul, sum_pure_mul]
    simp only [loss_benchmarkLLM, prompt_T_ne_F, prompt_T_ne_TT, prompt_F_ne_TT]; norm_num
  have hmem : (1 / 4 : ℝ) ∈ S :=
    ⟨sepAgnosticComp, isCompressor_sepAgnosticComp,
      compressorRate_sepAgnosticComp.le.trans hR, hdist_sep⟩
  have hbdd : BddBelow S := ⟨0, fun D ⟨comp, _, _, hD⟩ ↦ hD ▸ (by
    rw [compressorDistortion_def]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _))⟩
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨1 / 4, hmem⟩ ?_)
  rintro D ⟨comp, hcomp, _, rfl⟩
  rw [compressorDistortion_benchmarkPMF_eq]
  have hnonneg : ∀ (x : BoundedTokenSeq Bool 2) (q y : Fin 2),
      0 ≤ ∑ m : BoundedTokenSeq Bool 2,
        (comp x m).toReal * zeroOneLoss y (benchmarkLLM m q) := fun x q y ↦
    Finset.sum_nonneg fun m _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _)
  have hp : ∀ m, m ∉ activePrompts BoundedTokenSeq.len benchmarkPromptTT →
      comp benchmarkPromptTT m = 0 := by
    intro m hnot; by_contra hne
    exact hnot ((isCompressor_iff_mem_activePrompts BoundedTokenSeq.len comp).mp
      hcomp benchmarkPromptTT m hne)
  have hTT_sum :
      (comp benchmarkPromptTT benchmarkPromptT).toReal +
        (comp benchmarkPromptTT benchmarkPromptF).toReal +
        (comp benchmarkPromptTT benchmarkPromptTT).toReal = 1 := by
    have h := sum_benchmarkPromptTT_eq (comp benchmarkPromptTT) hp (fun _ ↦ 1)
    simp only [mul_one, PMF.sum_toReal_eq_one] at h; exact h.symm
  have hs1 :
      (comp benchmarkPromptTT benchmarkPromptT).toReal +
        (comp benchmarkPromptTT benchmarkPromptF).toReal ≤
      ∑ m : BoundedTokenSeq Bool 2,
        (comp benchmarkPromptTT m).toReal * zeroOneLoss 1 (benchmarkLLM m 0) := by
    rw [sum_benchmarkPromptTT_eq (comp benchmarkPromptTT) hp]
    simp only [loss_benchmarkLLM, prompt_T_ne_TT, prompt_F_ne_TT]
    have hnn : 0 ≤ (comp benchmarkPromptTT benchmarkPromptTT).toReal := ENNReal.toReal_nonneg
    norm_num
  have hs2 :
      (comp benchmarkPromptTT benchmarkPromptF).toReal +
        (comp benchmarkPromptTT benchmarkPromptTT).toReal ≤
      ∑ m : BoundedTokenSeq Bool 2,
        (comp benchmarkPromptTT m).toReal * zeroOneLoss 0 (benchmarkLLM m 1) := by
    rw [sum_benchmarkPromptTT_eq (comp benchmarkPromptTT) hp]
    have h01 : ((0 : Fin 2) == 1) = false := rfl
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [loss_benchmarkLLM, h01, h10]
    have hnn : 0 ≤ (comp benchmarkPromptTT benchmarkPromptT).toReal := ENNReal.toReal_nonneg
    norm_num [prompt_T_ne_F, prompt_T_ne_TT]
  have h0 := hnonneg benchmarkPromptT 0 0
  have h3 := hnonneg benchmarkPromptFF 1 1
  have hF_nonneg : 0 ≤ (comp benchmarkPromptTT benchmarkPromptF).toReal := ENNReal.toReal_nonneg
  linarith

private noncomputable def sepAwareComp :
    BoundedTokenSeq Bool 2 → Fin 2 → PMF (BoundedTokenSeq Bool 2) :=
  fun x q ↦ if x = benchmarkPromptTT ∧ q = 1 then PMF.pure benchmarkPromptT
    else if x = benchmarkPromptFF ∧ q = 1 then PMF.pure benchmarkPromptF
    else PMF.pure x

private lemma isQueryAwareCompressor_sepAwareComp :
    IsQueryAwareCompressor BoundedTokenSeq.len sepAwareComp := by
  rw [isQueryAwareCompressor_iff]; intro x q m hm; dsimp only [sepAwareComp] at hm
  split_ifs at hm with h1 h2 <;> rw [PMF.pure_apply] at hm <;> split_ifs at hm with h
  · left; rcases h1 with ⟨rfl, rfl⟩; subst h; decide
  · exact False.elim (hm rfl)
  · left; rcases h2 with ⟨rfl, rfl⟩; subst h; decide
  · exact False.elim (hm rfl)
  · exact Or.inr h
  · exact False.elim (hm rfl)

private lemma avgQueryAwareRate_sepAwareComp :
    avgQueryAwareRate BoundedTokenSeq.len benchmarkPMF sepAwareComp = 3 / 4 := by
  rw [avgQueryAwareRate_eq_sum]
  simp_rw [marginalXQ_apply, ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top _ _,
    Finset.sum_mul, sum_benchmarkPMF_xq]
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  simp only [sepAwareComp, prompt_T_ne_TT, prompt_T_ne_FF, prompt_TT_ne_FF.symm,
    h01, false_and, and_false, and_self, ↓reduceIte]
  rw [sum_pure_mul, sum_pure_mul, sum_pure_mul, sum_pure_mul]
  norm_num [benchmarkPromptT, benchmarkPromptF, benchmarkPromptTT, benchmarkPromptFF,
    BoundedTokenSeq.len_def]

private lemma avgQueryAwareDistortionRate_benchmarkPMF_eq :
    avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
      zeroOneLoss (3 / 4) = 0 := by
  rw [avgQueryAwareDistortionRate_def]
  set S : Set ℝ := {D : ℝ | ∃ qcomp, IsQueryAwareCompressor BoundedTokenSeq.len qcomp ∧
    avgQueryAwareRate BoundedTokenSeq.len benchmarkPMF qcomp ≤ 3 / 4 ∧
    avgQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss qcomp = D}
  have hdist0 : avgQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss sepAwareComp = 0 := by
    rw [avgQueryAwareDistortion_eq_sum, sum_swap_qaware, sum_benchmarkPMF_xq]
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [sepAwareComp, prompt_T_ne_TT, prompt_T_ne_FF, prompt_TT_ne_FF.symm,
      h01, false_and, and_false, and_self, ↓reduceIte]
    rw [sum_pure_mul, sum_pure_mul, sum_pure_mul, sum_pure_mul]
    simp only [loss_benchmarkLLM, prompt_T_ne_F, prompt_T_ne_TT]; norm_num
  have hmem : (0 : ℝ) ∈ S :=
    ⟨sepAwareComp, isQueryAwareCompressor_sepAwareComp, avgQueryAwareRate_sepAwareComp.le, hdist0⟩
  have hbdd : BddBelow S := ⟨0, fun D ⟨qcomp, _, _, hD⟩ ↦ hD ▸ (by
    rw [avgQueryAwareDistortion_def]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _))⟩
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨0, hmem⟩ ?_)
  rintro D ⟨qcomp, _, _, rfl⟩; rw [avgQueryAwareDistortion_def]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _)

private lemma compressorDistortion_identity_benchmarkPMF :
    compressorDistortion benchmarkPMF benchmarkLLM zeroOneLoss
      (identityCompressor (BoundedTokenSeq Bool 2)) = 1 / 2 := by
  rw [compressorDistortion_benchmarkPMF_eq]
  simp only [identityCompressor_apply]
  rw [sum_pure_mul, sum_pure_mul, sum_pure_mul, sum_pure_mul]
  simp only [loss_benchmarkLLM, prompt_T_ne_TT, prompt_F_ne_FF.symm, prompt_TT_ne_FF.symm]; norm_num

private lemma condQueryAware_q0_eval (hq0 : 0 < marginalQ benchmarkPMF 0)
    (qcomp : BoundedTokenSeq Bool 2 → Fin 2 → PMF (BoundedTokenSeq Bool 2))
    (g : BoundedTokenSeq Bool 2 → Fin 2 → BoundedTokenSeq Bool 2 → ℝ) :
    (∑ xy : BoundedTokenSeq Bool 2 × Fin 2, ((condXYGivenQ benchmarkPMF 0 hq0) xy).toReal *
      ∑ m : BoundedTokenSeq Bool 2, (qcomp xy.1 0 m).toReal * g xy.1 xy.2 m) =
      (1 / 2) * (∑ m, (qcomp benchmarkPromptT 0 m).toReal * g benchmarkPromptT 0 m) +
      (1 / 2) * (∑ m, (qcomp benchmarkPromptTT 0 m).toReal * g benchmarkPromptTT 1 m) := by
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ x : BoundedTokenSeq Bool 2, ∑ y : Fin 2,
        ((condXYGivenQ benchmarkPMF 0 hq0) (x, y)).toReal *
          ∑ m : BoundedTokenSeq Bool 2, (qcomp x 0 m).toReal * g x y m) =
      ∑ x : BoundedTokenSeq Bool 2, ∑ q : Fin 2, ∑ y : Fin 2,
        (benchmarkPMF (x, q, y)).toReal * (if q = 0 then (2 : ℝ) *
          ∑ m : BoundedTokenSeq Bool 2, (qcomp x 0 m).toReal * g x y m else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    symm; exact (Fintype.sum_eq_single 0 fun q hq ↦
      Finset.sum_eq_zero fun y _ ↦ by simp [hq]).trans (by
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [toReal_condXYGivenQ_benchmarkPMF]; ring)
  rw [hsum, sum_benchmarkPMF_xq]
  have h01 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [↓reduceIte, h01]; ring

private lemma condQueryAwareDistortionRate_q0_ge (hq0 : 0 < marginalQ benchmarkPMF 0) :
    1 / 2 ≤ condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
      zeroOneLoss 0 hq0 (3 / 4) := by
  rw [condQueryAwareDistortionRate_def]
  set S : Set ℝ := {D : ℝ | ∃ qcomp, IsQueryAwareCompressor BoundedTokenSeq.len qcomp ∧
    condQueryAwareRate BoundedTokenSeq.len benchmarkPMF 0 hq0 qcomp ≤ 3 / 4 ∧
    condQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss 0 hq0 qcomp = D}
  have hfeas : ∃ qcomp, IsQueryAwareCompressor BoundedTokenSeq.len qcomp ∧
      condQueryAwareRate BoundedTokenSeq.len benchmarkPMF 0 hq0 qcomp ≤ 3 / 4 := by
    refine ⟨liftAgnosticCompressor (Fin 2) sepAgnosticComp,
      isQueryAwareCompressor_liftAgnosticCompressor isCompressor_sepAgnosticComp, ?_⟩
    rw [condQueryAwareRate_def,
      condQueryAware_q0_eval hq0 _ (fun x _ m ↦ (m.len : ℝ) / (x.len : ℝ))]
    simp only [liftAgnosticCompressor_apply, sepAgnosticComp, prompt_T_ne_TT, prompt_T_ne_FF,
      ↓reduceIte]
    rw [sum_pure_mul, sum_pure_mul]
    norm_num [benchmarkPromptT, benchmarkPromptTT, BoundedTokenSeq.len_def]
  obtain ⟨qcomp₀, hqc₀, hrate₀⟩ := hfeas
  refine le_csInf ⟨condQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss 0 hq0 qcomp₀,
    qcomp₀, hqc₀, hrate₀, rfl⟩ ?_
  rintro D ⟨qcomp, hqcomp, hrate, rfl⟩
  have hpT : ∀ m, m ∉ activePrompts BoundedTokenSeq.len benchmarkPromptT →
      qcomp benchmarkPromptT 0 m = 0 := by
    intro m hnot; by_contra hne
    exact hnot ((isQueryAwareCompressor_iff_mem_activePrompts BoundedTokenSeq.len
      qcomp).mp hqcomp benchmarkPromptT 0 m hne)
  have hpTT : ∀ m, m ∉ activePrompts BoundedTokenSeq.len benchmarkPromptTT →
      qcomp benchmarkPromptTT 0 m = 0 := by
    intro m hnot; by_contra hne
    exact hnot ((isQueryAwareCompressor_iff_mem_activePrompts BoundedTokenSeq.len
      qcomp).mp hqcomp benchmarkPromptTT 0 m hne)
  have hT_rate :
      ∑ m : BoundedTokenSeq Bool 2, (qcomp benchmarkPromptT 0 m).toReal *
          ((m.len : ℝ) / (benchmarkPromptT.len : ℝ)) = 1 := by
    have h1 : (qcomp benchmarkPromptT 0 benchmarkPromptT).toReal = 1 := by
      rw [← PMF.sum_toReal_eq_one (qcomp benchmarkPromptT 0),
        Fintype.sum_eq_single benchmarkPromptT]
      intro m hm
      simp [hpT m (fun hact ↦
        hm (mem_activePrompts_len_one BoundedTokenSeq.len BoundedTokenSeq.len_pos rfl hact))]
    refine (Fintype.sum_eq_single benchmarkPromptT fun m hm ↦ by
      simp [hpT m (fun hact ↦
        hm (mem_activePrompts_len_one BoundedTokenSeq.len BoundedTokenSeq.len_pos rfl hact))]).trans
      (by rw [h1]; norm_num [benchmarkPromptT, BoundedTokenSeq.len_def])
  have hTT_sum :
      (qcomp benchmarkPromptTT 0 benchmarkPromptT).toReal +
        (qcomp benchmarkPromptTT 0 benchmarkPromptF).toReal +
        (qcomp benchmarkPromptTT 0 benchmarkPromptTT).toReal = 1 := by
    have h := sum_benchmarkPromptTT_eq (qcomp benchmarkPromptTT 0) hpTT (fun _ ↦ 1)
    simp only [mul_one, PMF.sum_toReal_eq_one] at h; exact h.symm
  have hTT_rate :
      ∑ m : BoundedTokenSeq Bool 2, (qcomp benchmarkPromptTT 0 m).toReal *
          ((m.len : ℝ) / (benchmarkPromptTT.len : ℝ)) =
        ((qcomp benchmarkPromptTT 0 benchmarkPromptT).toReal +
          (qcomp benchmarkPromptTT 0 benchmarkPromptF).toReal) / 2 +
        (qcomp benchmarkPromptTT 0 benchmarkPromptTT).toReal := by
    rw [sum_benchmarkPromptTT_eq (qcomp benchmarkPromptTT 0) hpTT]
    have hlen :
        ((benchmarkPromptT.len : ℝ) / (benchmarkPromptTT.len : ℝ)) = 1 / 2 ∧
        ((benchmarkPromptF.len : ℝ) / (benchmarkPromptTT.len : ℝ)) = 1 / 2 ∧
        ((benchmarkPromptTT.len : ℝ) / (benchmarkPromptTT.len : ℝ)) = 1 := by
      norm_num [benchmarkPromptT, benchmarkPromptF, benchmarkPromptTT, BoundedTokenSeq.len_def]
    rw [hlen.1, hlen.2.1, hlen.2.2]; ring
  rw [condQueryAwareRate_def,
    condQueryAware_q0_eval hq0 qcomp (fun x _ m ↦ (m.len : ℝ) / (x.len : ℝ)),
    hT_rate, hTT_rate] at hrate
  have hwTT_nonneg : 0 ≤ (qcomp benchmarkPromptTT 0 benchmarkPromptTT).toReal :=
    ENNReal.toReal_nonneg
  have hw_sum1 :
      (qcomp benchmarkPromptTT 0 benchmarkPromptT).toReal +
        (qcomp benchmarkPromptTT 0 benchmarkPromptF).toReal = 1 := by linarith
  have hTT_dist :
      (qcomp benchmarkPromptTT 0 benchmarkPromptT).toReal +
        (qcomp benchmarkPromptTT 0 benchmarkPromptF).toReal ≤
      ∑ m : BoundedTokenSeq Bool 2,
        (qcomp benchmarkPromptTT 0 m).toReal * zeroOneLoss 1 (benchmarkLLM m 0) := by
    rw [sum_benchmarkPromptTT_eq (qcomp benchmarkPromptTT 0) hpTT]
    simp only [loss_benchmarkLLM, prompt_T_ne_TT, prompt_F_ne_TT]
    norm_num
  have hT_dist :
      0 ≤ ∑ m : BoundedTokenSeq Bool 2,
        (qcomp benchmarkPromptT 0 m).toReal * zeroOneLoss 0 (benchmarkLLM m 0) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _)
  rw [condQueryAwareDistortion_def,
    condQueryAware_q0_eval hq0 qcomp (fun _ y m ↦ zeroOneLoss y (benchmarkLLM m 0))]
  linarith

/-- Strict separation benchmark at rate `3 / 4` on `BoundedTokenSeq Bool 2`:
(a) average query-aware compression strictly outperforms query-agnostic compression,
(b) variable-rate average query-aware compression strictly outperforms per-query fixed-rate
    optimal compression, and
(c) optimal query-agnostic compression at rate `1` strictly improves over no compression. -/
theorem strict_queryAware_and_variableRate_separation :
    avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM zeroOneLoss (3 / 4) <
      distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM zeroOneLoss (3 / 4) ∧
    avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM zeroOneLoss (3 / 4) <
      (∑ q : Fin 2, if hq : 0 < marginalQ benchmarkPMF q then
        (marginalQ benchmarkPMF q).toReal *
          condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
            zeroOneLoss q hq (3 / 4)
      else 0) ∧
    distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM zeroOneLoss 1 <
      compressorDistortion benchmarkPMF benchmarkLLM zeroOneLoss
        (identityCompressor (BoundedTokenSeq Bool 2)) := by
  have h_aware := avgQueryAwareDistortionRate_benchmarkPMF_eq
  have h_agn_34 := distortionRate_benchmarkPMF_eq (R := 3 / 4) (by norm_num)
  have h_agn_1 := distortionRate_benchmarkPMF_eq (R := 1) (by norm_num)
  have h_id := compressorDistortion_identity_benchmarkPMF
  refine ⟨?_, ?_, ?_⟩
  · rw [h_aware, h_agn_34]; norm_num
  · rw [h_aware, Fin.sum_univ_two]
    have hq0 : 0 < marginalQ benchmarkPMF 0 := marginalQ_benchmarkPMF_pos 0
    have hq1 : 0 < marginalQ benchmarkPMF 1 := marginalQ_benchmarkPMF_pos 1
    rw [dite_eq_left_of_eq_true (eq_true hq0), dite_eq_left_of_eq_true (eq_true hq1)]
    have hc0 := condQueryAwareDistortionRate_q0_ge hq0
    have hc1 : 0 ≤ condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
        zeroOneLoss 1 hq1 (3 / 4) := by
      rw [condQueryAwareDistortionRate_def]
      have hmem :
          condQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss 1 hq1 sepAwareComp ∈
            {D : ℝ | ∃ qcomp, IsQueryAwareCompressor BoundedTokenSeq.len qcomp ∧
              condQueryAwareRate BoundedTokenSeq.len benchmarkPMF 1 hq1 qcomp ≤ 3 / 4 ∧
              condQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss 1 hq1 qcomp = D} := by
        refine ⟨sepAwareComp, isQueryAwareCompressor_sepAwareComp, ?_, rfl⟩
        have hrate_avg := avgQueryAwareRate_sepAwareComp
        rw [avgQueryAwareRate_eq_sum_condQueryAwareRate, Fin.sum_univ_two,
          dite_eq_left_of_eq_true (eq_true hq0), dite_eq_left_of_eq_true (eq_true hq1),
          toReal_marginalQ_benchmarkPMF 0, toReal_marginalQ_benchmarkPMF 1] at hrate_avg
        have hr0 : condQueryAwareRate BoundedTokenSeq.len benchmarkPMF 0 hq0 sepAwareComp = 1 := by
          rw [condQueryAwareRate_def,
            condQueryAware_q0_eval hq0 _ (fun x _ m ↦ (m.len : ℝ) / (x.len : ℝ))]
          have h01 : ¬ ((0 : Fin 2) = 1) := by decide
          simp only [sepAwareComp, h01, and_false, ↓reduceIte]
          rw [sum_pure_mul, sum_pure_mul]
          norm_num [benchmarkPromptT, benchmarkPromptTT, BoundedTokenSeq.len_def]
        linarith
      refine le_csInf ⟨_, hmem⟩ ?_
      rintro D ⟨qcomp, _, _, rfl⟩; rw [condQueryAwareDistortion_def]
      exact Finset.sum_nonneg fun xy _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _))
    rw [toReal_marginalQ_benchmarkPMF 0, toReal_marginalQ_benchmarkPMF 1]; linarith
  · rw [h_agn_1, h_id]; norm_num

private lemma logLoss_twoPointPMF (b : Bool) (y : Fin 2) :
    logLoss y (twoPointPMF b) =
      -Real.log (4 / 5) + Real.log 4 * zeroOneLoss y (twoPointPMF b) := by
  rw [logLoss_def, zeroOneLoss_twoPointPMF]
  have h15 : -Real.log (1 / 5 : ℝ) = -Real.log (4 / 5) + Real.log 4 := by
    have h45 : (4 / 5 : ℝ) = (1 / 5) * 4 := by norm_num
    rw [h45, Real.log_mul (by norm_num) (by norm_num)]
    ring
  cases b <;> rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl
  · have h : (twoPointPMF false 0).toReal = 4 / 5 := by simp [twoPointPMF]
    rw [h]; simp
  · have h : (twoPointPMF false 1).toReal = 1 / 5 := by simp [twoPointPMF]
    rw [h]; simpa using h15
  · have h : (twoPointPMF true 0).toReal = 1 / 5 := by simp [twoPointPMF]
    rw [h]; simpa using h15
  · have h : (twoPointPMF true 1).toReal = 4 / 5 := by simp [twoPointPMF]
    rw [h]; simp

private lemma logLoss_benchmarkLLM (y : Fin 2) (m : BoundedTokenSeq Bool 2) (q : Fin 2) :
    logLoss y (benchmarkLLM m q) =
      -Real.log (4 / 5) + Real.log 4 * zeroOneLoss y (benchmarkLLM m q) := by
  rw [benchmarkLLM, logLoss_twoPointPMF]

private lemma compressorDistortion_logLoss_benchmarkPMF
    (comp : BoundedTokenSeq Bool 2 → PMF (BoundedTokenSeq Bool 2)) :
    compressorDistortion benchmarkPMF benchmarkLLM logLoss comp =
      -Real.log (4 / 5) +
        Real.log 4 * compressorDistortion benchmarkPMF benchmarkLLM zeroOneLoss comp := by
  rw [compressorDistortion_def, compressorDistortion_def]
  simp_rw [logLoss_benchmarkLLM, mul_add, mul_left_comm _ (Real.log 4), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, one_mul]

private lemma avgQueryAwareDistortion_logLoss_benchmarkPMF
    (qcomp : BoundedTokenSeq Bool 2 → Fin 2 → PMF (BoundedTokenSeq Bool 2)) :
    avgQueryAwareDistortion benchmarkPMF benchmarkLLM logLoss qcomp =
      -Real.log (4 / 5) +
        Real.log 4 * avgQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss qcomp := by
  rw [avgQueryAwareDistortion_def, avgQueryAwareDistortion_def]
  simp_rw [logLoss_benchmarkLLM, mul_add, mul_left_comm _ (Real.log 4), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, one_mul]

private lemma condQueryAwareDistortion_logLoss_benchmarkPMF
    (q : Fin 2) (hq : 0 < marginalQ benchmarkPMF q)
    (qcomp : BoundedTokenSeq Bool 2 → Fin 2 → PMF (BoundedTokenSeq Bool 2)) :
    condQueryAwareDistortion benchmarkPMF benchmarkLLM logLoss q hq qcomp =
      -Real.log (4 / 5) +
        Real.log 4 * condQueryAwareDistortion benchmarkPMF benchmarkLLM zeroOneLoss q hq qcomp := by
  rw [condQueryAwareDistortion_def, condQueryAwareDistortion_def]
  have hinner : ∀ xy : BoundedTokenSeq Bool 2 × Fin 2,
      ∑ m, (qcomp xy.1 q m).toReal * logLoss xy.2 (benchmarkLLM m q) =
        -Real.log (4 / 5) +
          Real.log 4 * ∑ m, (qcomp xy.1 q m).toReal * zeroOneLoss xy.2 (benchmarkLLM m q) := by
    intro xy
    simp_rw [logLoss_benchmarkLLM, mul_add, mul_left_comm _ (Real.log 4), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hinner, mul_add, mul_left_comm _ (Real.log 4), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, one_mul]

private lemma csInf_affine_pos {α : Type*} {P : α → Prop} {f g : α → ℝ} {c a : ℝ}
    (ha : 0 < a) (hex : ∃ x, P x) (hnn : ∀ x, P x → 0 ≤ f x)
    (hfg : ∀ x, P x → g x = c + a * f x) :
    sInf {y : ℝ | ∃ x, P x ∧ g x = y} = c + a * sInf {y : ℝ | ∃ x, P x ∧ f x = y} := by
  set Sf : Set ℝ := {y : ℝ | ∃ x, P x ∧ f x = y}
  set Sg : Set ℝ := {y : ℝ | ∃ x, P x ∧ g x = y}
  obtain ⟨x₀, hx₀⟩ := hex
  have hSf_ne : Sf.Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  have hSg_ne : Sg.Nonempty := ⟨g x₀, x₀, hx₀, rfl⟩
  have hSf_bdd : BddBelow Sf := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hnn x hx⟩
  have hSg_bdd : BddBelow Sg := ⟨c, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hfg x hx]
    linarith [mul_nonneg ha.le (hnn x hx)]⟩
  refine le_antisymm ?_ ?_
  · have hdiv : (sInf Sg - c) / a ≤ sInf Sf := by
      refine le_csInf hSf_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [div_le_iff₀ ha]
      have hle : sInf Sg ≤ g x := csInf_le hSg_bdd ⟨x, hx, rfl⟩
      rw [hfg x hx] at hle
      linarith
    rw [div_le_iff₀ ha] at hdiv
    linarith
  · refine le_csInf hSg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hfg x hx]
    have hle : sInf Sf ≤ f x := csInf_le hSf_bdd ⟨x, hx, rfl⟩
    nlinarith

/-- Strict separation benchmark at rate `3 / 4` on `BoundedTokenSeq Bool 2` under logarithmic loss
`logLoss` (matching Section 3.3 and Remark 1 of `arXiv:2407.15504v1`):
(a) average query-aware compression strictly outperforms query-agnostic compression,
(b) variable-rate average query-aware compression strictly outperforms per-query fixed-rate
    optimal compression, and
(c) optimal query-agnostic compression at rate `1` strictly improves over no compression. -/
theorem strict_queryAware_and_variableRate_separation_logLoss :
    avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM logLoss (3 / 4) <
      distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM logLoss (3 / 4) ∧
    avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM logLoss (3 / 4) <
      (∑ q : Fin 2, if hq : 0 < marginalQ benchmarkPMF q then
        (marginalQ benchmarkPMF q).toReal *
          condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
            logLoss q hq (3 / 4)
      else 0) ∧
    distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM logLoss 1 <
      compressorDistortion benchmarkPMF benchmarkLLM logLoss
        (identityCompressor (BoundedTokenSeq Bool 2)) := by
  have ha : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨hsep1, hsep2, hsep3⟩ := strict_queryAware_and_variableRate_separation
  have h_agn : ∀ {R : ℝ}, 5 / 8 ≤ R →
      distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM logLoss R =
        -Real.log (4 / 5) +
          Real.log 4 *
            distortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM zeroOneLoss R := by
    intro R hR
    rw [distortionRate_def, distortionRate_def]
    simp only [← and_assoc]
    exact csInf_affine_pos ha
      ⟨sepAgnosticComp, isCompressor_sepAgnosticComp,
        compressorRate_sepAgnosticComp.le.trans hR⟩
      (fun comp _ ↦ by
        rw [compressorDistortion_def]
        exact Finset.sum_nonneg fun z _ ↦
          mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _))
      (fun comp _ ↦ compressorDistortion_logLoss_benchmarkPMF comp)
  have h_aware :
      avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM logLoss (3 / 4) =
        -Real.log (4 / 5) +
          Real.log 4 *
            avgQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
              zeroOneLoss (3 / 4) := by
    rw [avgQueryAwareDistortionRate_def, avgQueryAwareDistortionRate_def]
    simp only [← and_assoc]
    exact csInf_affine_pos ha
      ⟨sepAwareComp, isQueryAwareCompressor_sepAwareComp, avgQueryAwareRate_sepAwareComp.le⟩
      (fun qcomp _ ↦ Finset.sum_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _))
      (fun qcomp _ ↦ avgQueryAwareDistortion_logLoss_benchmarkPMF qcomp)
  have hq0 : 0 < marginalQ benchmarkPMF 0 := marginalQ_benchmarkPMF_pos 0
  have hq1 : 0 < marginalQ benchmarkPMF 1 := marginalQ_benchmarkPMF_pos 1
  have h_cond : ∀ (q : Fin 2) (hq : 0 < marginalQ benchmarkPMF q),
      condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
          logLoss q hq (3 / 4) =
        -Real.log (4 / 5) +
          Real.log 4 *
            condQueryAwareDistortionRate BoundedTokenSeq.len benchmarkPMF benchmarkLLM
              zeroOneLoss q hq (3 / 4) := by
    intro q hq
    have hex : ∃ qcomp, IsQueryAwareCompressor BoundedTokenSeq.len qcomp ∧
        condQueryAwareRate BoundedTokenSeq.len benchmarkPMF q hq qcomp ≤ 3 / 4 := by
      rcases Fin.exists_fin_two.mp ⟨q, rfl⟩ with rfl | rfl
      · refine ⟨liftAgnosticCompressor (Fin 2) sepAgnosticComp,
          isQueryAwareCompressor_liftAgnosticCompressor isCompressor_sepAgnosticComp, ?_⟩
        rw [condQueryAwareRate_def,
          condQueryAware_q0_eval hq _ (fun x _ m ↦ (m.len : ℝ) / (x.len : ℝ))]
        simp only [liftAgnosticCompressor_apply, sepAgnosticComp, prompt_T_ne_TT, prompt_T_ne_FF,
          ↓reduceIte]
        rw [sum_pure_mul, sum_pure_mul]
        norm_num [benchmarkPromptT, benchmarkPromptTT, BoundedTokenSeq.len_def]
      · refine ⟨sepAwareComp, isQueryAwareCompressor_sepAwareComp, ?_⟩
        have hrate_avg := avgQueryAwareRate_sepAwareComp
        rw [avgQueryAwareRate_eq_sum_condQueryAwareRate, Fin.sum_univ_two,
          dite_eq_left_of_eq_true (eq_true hq0), dite_eq_left_of_eq_true (eq_true hq),
          toReal_marginalQ_benchmarkPMF 0, toReal_marginalQ_benchmarkPMF 1] at hrate_avg
        have hr0 : condQueryAwareRate BoundedTokenSeq.len benchmarkPMF 0 hq0 sepAwareComp = 1 := by
          rw [condQueryAwareRate_def,
            condQueryAware_q0_eval hq0 _ (fun x _ m ↦ (m.len : ℝ) / (x.len : ℝ))]
          have h01 : ¬ ((0 : Fin 2) = 1) := by decide
          simp only [sepAwareComp, h01, and_false, ↓reduceIte]
          rw [sum_pure_mul, sum_pure_mul]
          norm_num [benchmarkPromptT, benchmarkPromptTT, BoundedTokenSeq.len_def]
        linarith
    rw [condQueryAwareDistortionRate_def, condQueryAwareDistortionRate_def]
    simp only [← and_assoc]
    exact csInf_affine_pos ha hex
      (fun qcomp _ ↦ Finset.sum_nonneg fun xy _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun m _ ↦ mul_nonneg ENNReal.toReal_nonneg (zeroOneLoss_nonneg _ _)))
      (fun qcomp _ ↦ condQueryAwareDistortion_logLoss_benchmarkPMF q hq qcomp)
  refine ⟨?_, ?_, ?_⟩
  · rw [h_aware, h_agn (by norm_num)]
    nlinarith
  · rw [h_aware]
    rw [Fin.sum_univ_two, dite_eq_left_of_eq_true (eq_true hq0),
      dite_eq_left_of_eq_true (eq_true hq1), toReal_marginalQ_benchmarkPMF 0,
      toReal_marginalQ_benchmarkPMF 1] at hsep2 ⊢
    rw [h_cond 0 hq0, h_cond 1 hq1]
    nlinarith
  · rw [h_agn (by norm_num), compressorDistortion_logLoss_benchmarkPMF]
    nlinarith

end SeparationBenchmarks

end Papers.arxiv_2407_15504
