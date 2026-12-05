module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, Sebastian Schubert, "Online
   $b$-Matching with Stochastic Rewards", arXiv:2411.16947, https://arxiv.org/abs/2411.16947.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.OnlineMatching.AdWords
public import Papers.arxiv_2411_16947.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline benchmarks (`Opt` and `SOpt`), weak duality, and vertex splitting

This module defines the non-stochastic budgeted-allocation LP benchmark `Opt` and the clairvoyant
stochastic benchmark `SOpt` for online $b$-matching with stochastic rewards
(`arXiv:2411.16947`, §1, §2.2, §3, and Appendix A), together with the bridge to upstream
`Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP`.

## Main definitions

* `BMatchingInstance.IsPrimalFeasible`, `BMatchingInstance.IsDualFeasible`,
  `BMatchingInstance.primalObj`, `BMatchingInstance.dualObj`, `BMatchingInstance.opt`:
  primal-dual LP relaxation and non-stochastic benchmark `Opt(G)`.
* `BMatchingInstance.toAdWordsLP`: exact correspondence with `AdWords.LP` in the unweighted case.
* `BMatchingInstance.sopt`: clairvoyant stochastic benchmark `SOpt(G)`.
* `BMatchingInstance.vertexSplit`: replacing each server of capacity `b` by `b` unit-capacity
  copies.

## Main results

* `BMatchingInstance.primalObj_le_dualObj`, `BMatchingInstance.opt_le_dualObj`: weak duality.
* `BMatchingInstance.expectedReward_le_opt`, `BMatchingInstance.sopt_le_opt`: every offline
  algorithm satisfies `E[A(G)] ≤ Opt(G)`, hence `SOpt(G) ≤ Opt(G)`.
* `BMatchingInstance.sopt_mono_neighbors`: subgraph monotonicity of `SOpt`.
* `BMatchingInstance.sopt_vertexSplit`: vertex-splitting invariance `SOpt(G'_{n·b}) = SOpt(G_n^b)`.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2411_16947

namespace BMatchingInstance

section Benchmarks

variable {S : Type*} [Fintype S] {T : ℕ}

/-- Primal feasibility for the fractional budgeted allocation LP (`arXiv:2411.16947`, §3 and
Appendix A.2). -/
structure IsPrimalFeasible (G : BMatchingInstance S T) (m : S → Fin T → ℝ) : Prop where
  /-- Nonnegativity `m(s, r) ≥ 0`. -/
  nonneg : ∀ s r, 0 ≤ m s r
  /-- Only edges present in the graph may receive positive allocation. -/
  off_edge : ∀ s r, s ∉ G.neighbors r → m s r = 0
  /-- Expected capacity constraint `∑_r p_{s, r} m(s, r) ≤ b_s`. -/
  cap_le : ∀ s, ∑ r, G.prob s r * m s r ≤ (G.cap s : ℝ)
  /-- Request demand constraint `∑_s m(s, r) ≤ 1`. -/
  demand_le : ∀ r, ∑ s, m s r ≤ 1

/-- Dual feasibility for the dual LP (`arXiv:2411.16947`, §3 and Appendix A.2). -/
structure IsDualFeasible (G : BMatchingInstance S T) (x : S → ℝ) (y : Fin T → ℝ) : Prop where
  /-- Server dual variables `x(s) ≥ 0`. -/
  x_nonneg : ∀ s, 0 ≤ x s
  /-- Request dual variables `y(r) ≥ 0`. -/
  y_nonneg : ∀ r, 0 ≤ y r
  /-- Edge covering constraint `p_{s, r} x(s) + y(r) ≥ w_s p_{s, r}` for every edge `{s, r} ∈ E`. -/
  cover : ∀ s r, s ∈ G.neighbors r → G.weight s * G.prob s r ≤ G.prob s r * x s + y r

/-- Primal LP objective `∑_{s, r} w_s p_{s, r} m(s, r)`. -/
@[expose] def primalObj (G : BMatchingInstance S T) (m : S → Fin T → ℝ) : ℝ :=
  ∑ r, ∑ s, G.weight s * G.prob s r * m s r

/-- Dual LP objective `∑_s b_s x(s) + ∑_r y(r)`. -/
@[expose] def dualObj (G : BMatchingInstance S T) (x : S → ℝ) (y : Fin T → ℝ) : ℝ :=
  ∑ s, (G.cap s : ℝ) * x s + ∑ r, y r

/-- **Weak duality** for the vertex-weighted $b$-matching LP. -/
theorem primalObj_le_dualObj {G : BMatchingInstance S T} {m : S → Fin T → ℝ}
    {x : S → ℝ} {y : Fin T → ℝ}
    (hm : G.IsPrimalFeasible m) (hd : G.IsDualFeasible x y) :
    G.primalObj m ≤ G.dualObj x y := by
  calc G.primalObj m
      ≤ ∑ r, ∑ s, (G.prob s r * x s + y r) * m s r := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        by_cases hmem : s ∈ G.neighbors r
        · exact mul_le_mul_of_nonneg_right (hd.cover s r hmem) (hm.nonneg s r)
        · simp [hm.off_edge s r hmem]
    _ = (∑ s, (∑ r, G.prob s r * m s r) * x s) + ∑ r, (∑ s, m s r) * y r := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun r s ↦ G.prob s r * x s * m s r)]
        congr 1
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ G.dualObj x y := by
        refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) (Finset.sum_le_sum fun r _ ↦ ?_)
        · exact mul_le_mul_of_nonneg_right (hm.cap_le s) (hd.x_nonneg s)
        · have := mul_le_mul_of_nonneg_right (hm.demand_le r) (hd.y_nonneg r)
          simpa only [one_mul] using this

theorem isPrimalFeasible_zero (G : BMatchingInstance S T) :
    G.IsPrimalFeasible (fun _ _ ↦ 0) where
  nonneg _ _ := le_rfl
  off_edge _ _ _ := rfl
  cap_le s := by simp
  demand_le r := by simp

theorem primalObj_le_sum_weight_cap {G : BMatchingInstance S T} {m : S → Fin T → ℝ}
    (hm : G.IsPrimalFeasible m) :
    G.primalObj m ≤ ∑ s, G.weight s * (G.cap s : ℝ) := by
  unfold primalObj
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  calc ∑ r, G.weight s * G.prob s r * m s r
      = G.weight s * ∑ r, G.prob s r * m s r := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ G.weight s * (G.cap s : ℝ) :=
        mul_le_mul_of_nonneg_left (hm.cap_le s) (G.weight_nonneg s)

/-- The non-stochastic (fractional LP) benchmark `Opt(G)`. -/
@[expose] noncomputable def opt (G : BMatchingInstance S T) : ℝ :=
  sSup { v : ℝ | ∃ m, G.IsPrimalFeasible m ∧ v = G.primalObj m }

theorem primalObj_le_opt {G : BMatchingInstance S T} {m : S → Fin T → ℝ}
    (hm : G.IsPrimalFeasible m) : G.primalObj m ≤ G.opt :=
  le_csSup ⟨∑ s, G.weight s * (G.cap s : ℝ), by
    rintro _ ⟨m', hm', rfl⟩; exact G.primalObj_le_sum_weight_cap hm'⟩ ⟨m, hm, rfl⟩

theorem opt_nonneg (G : BMatchingInstance S T) : 0 ≤ G.opt := by
  have h0 : G.primalObj (fun _ _ ↦ 0) = 0 := by simp [primalObj]
  rw [← h0]
  exact G.primalObj_le_opt G.isPrimalFeasible_zero

theorem opt_le_dualObj {G : BMatchingInstance S T} {x : S → ℝ} {y : Fin T → ℝ}
    (hd : G.IsDualFeasible x y) : G.opt ≤ G.dualObj x y :=
  csSup_le ⟨0, fun _ _ ↦ 0, G.isPrimalFeasible_zero, by simp [primalObj]⟩ fun _ ⟨m, hm, hv⟩ ↦ by
    rw [hv]; exact G.primalObj_le_dualObj hm hd

/-- Bridge to upstream `Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP`: in the unweighted case,
`G.toAdWordsLP` is an `AdWords.LP (Fin T) S` with identical dual covering and objective. -/
@[expose] def toAdWordsLP [DecidableEq S] (G : BMatchingInstance S T) :
    Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP (Fin T) S :=
  Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP.unit
    (fun r s ↦ if s ∈ G.neighbors r then G.prob s r else 0)
    (fun s ↦ (G.cap s : ℝ))

theorem isPrimalFeasible_toAdWordsLP [DecidableEq S] {G : BMatchingInstance S T}
    {m : S → Fin T → ℝ} (hm : G.IsPrimalFeasible m) :
    G.toAdWordsLP.IsPrimalFeasible (fun r s ↦ m s r) where
  nonneg r s := hm.nonneg s r
  demand_le r := hm.demand_le r
  budget_le s := by
    have hEq : (∑ r, (if s ∈ G.neighbors r then G.prob s r else 0) * m s r) =
        ∑ r, G.prob s r * m s r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h
      · rfl
      · simp [hm.off_edge s r h]
    simpa only [toAdWordsLP, Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP.unit, hEq] using
      hm.cap_le s

omit [Fintype S] in
theorem isDualFeasible_toAdWordsLP_iff [DecidableEq S] {G : BMatchingInstance S T}
    (hw : ∀ s, G.weight s = 1) (x : S → ℝ) (y : Fin T → ℝ) :
    G.toAdWordsLP.IsDualFeasible y x ↔ G.IsDualFeasible x y := by
  constructor
  · intro hd
    refine ⟨hd.beta_nonneg, hd.alpha_nonneg, fun s r hmem ↦ ?_⟩
    have := hd.bid_le r s
    simp only [toAdWordsLP, Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP.unit, hmem,
      ite_true] at this
    rw [hw s, one_mul]
    linarith
  · intro hd
    refine ⟨hd.y_nonneg, hd.x_nonneg, fun r s ↦ ?_⟩
    simp only [toAdWordsLP, Cslib.Algorithms.Lean.OnlineMatching.AdWords.LP.unit]
    split_ifs with hmem
    · have := hd.cover s r hmem
      rw [hw s, one_mul] at this
      linarith
    · simp only [zero_mul, add_zero]
      exact hd.y_nonneg r

/-- The clairvoyant stochastic benchmark `SOpt(G)`: supremum expected reward over all deterministic
clairvoyant offline algorithms. -/
@[expose] noncomputable def sopt [DecidableEq S] (G : BMatchingInstance S T) : ℝ :=
  sSup (Set.range fun A : DetOfflineAlg S T ↦ A.expectedReward G)

theorem expectedReward_le_sopt [DecidableEq S] (G : BMatchingInstance S T)
    (A : DetOfflineAlg S T) : A.expectedReward G ≤ G.sopt :=
  le_csSup ⟨∑ s, G.weight s * (G.cap s : ℝ), by
    rintro _ ⟨A', rfl⟩; exact A'.expectedReward_le_sum_weight_cap G⟩ ⟨A, rfl⟩

theorem sopt_nonneg [DecidableEq S] (G : BMatchingInstance S T) : 0 ≤ G.sopt := by
  let A₀ : DetOfflineAlg S T := ⟨fun _ _ ↦ none⟩
  exact le_trans (A₀.expectedReward_nonneg G) (G.expectedReward_le_sopt A₀)

/-- Every offline algorithm's assignment probabilities form a primal-feasible solution to the
budgeted allocation LP, hence `E[A(G)] ≤ Opt(G)` (Mehta–Panigrahi 2012; Golrezaei et al. 2014). -/
theorem expectedReward_le_opt [DecidableEq S] (G : BMatchingInstance S T)
    (A : DetOfflineAlg S T) : A.expectedReward G ≤ G.opt := by
  let m : S → Fin T → ℝ := fun s r ↦
    pmfExpect G.edgePMF (fun Z ↦ if A.assignmentAt G Z r = some s then (1 : ℝ) else 0)
  have hm : G.IsPrimalFeasible m := by
    refine ⟨fun s r ↦ pmfExpect_nonneg _ (fun Z ↦ by split_ifs <;> norm_num),
      fun s r hnot ↦ ?_, fun s ↦ ?_, fun r ↦ ?_⟩
    · have hzero (Z : S × Fin T → Bool) :
          (if A.assignmentAt G Z r = some s then (1 : ℝ) else 0) = 0 := by
        split_ifs with h
        · exact False.elim (hnot (A.assignmentAt_mem_neighbors G Z h))
        · rfl
      simp [m, hzero, pmfExpect_zero]
    · have hEq := (A.expected_matchCount_eq_sum_assignProb G s).symm
      rw [hEq]
      calc pmfExpect G.edgePMF (fun Z ↦ (A.matchCount G Z s : ℝ))
          ≤ pmfExpect G.edgePMF (fun _ ↦ (G.cap s : ℝ)) :=
            pmfExpect_mono _ fun Z ↦ Nat.cast_le.mpr (A.matchCount_le_cap G Z s)
        _ = (G.cap s : ℝ) := pmfExpect_const _ _
    · rw [← pmfExpect_sum]
      calc pmfExpect G.edgePMF (fun Z ↦ ∑ s : S,
              if A.assignmentAt G Z r = some s then (1 : ℝ) else 0)
          ≤ pmfExpect G.edgePMF (fun _ ↦ (1 : ℝ)) := by
            refine pmfExpect_mono _ fun Z ↦ ?_
            cases hc : A.assignmentAt G Z r with
            | none => simp
            | some s₀ =>
              simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                le_refl]
        _ = 1 := pmfExpect_const _ _
  have hobj : A.expectedReward G = G.primalObj m := A.expectedReward_eq_sum_assignProb G
  rw [hobj]
  exact G.primalObj_le_opt hm

/-- The stochastic benchmark is always upper bounded by the non-stochastic benchmark:
`SOpt(G) ≤ Opt(G)` (Golrezaei et al. 2014). -/
theorem sopt_le_opt [DecidableEq S] (G : BMatchingInstance S T) : G.sopt ≤ G.opt :=
  csSup_le ⟨(DetOfflineAlg.mk fun _ _ ↦ none).expectedReward G, ⟨fun _ _ ↦ none⟩, rfl⟩
    fun _ ⟨A, hA⟩ ↦ by rw [← hA]; exact G.expectedReward_le_opt A

/-- Every randomized online algorithm achieves expected reward at most `SOpt(G)`. -/
theorem randOnline_expectedReward_le_sopt [DecidableEq S] (G : BMatchingInstance S T)
    (μ : RandOnlineAlg S) : μ.expectedReward G ≤ G.sopt := by
  have htsum1 : ∑' A, (μ A).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun A ↦ PMF.apply_ne_top μ A), μ.tsum_coe, ENNReal.toReal_one]
  have hsumB : Summable fun A ↦ (μ A).toReal * G.sopt :=
    (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)).mul_right G.sopt
  calc μ.expectedReward G
      ≤ ∑' A, (μ A).toReal * G.sopt :=
        (μ.summable_expectedReward G).tsum_le_tsum
          (fun A ↦ mul_le_mul_of_nonneg_left (G.expectedReward_le_sopt (A.toOffline G))
            ENNReal.toReal_nonneg)
          hsumB
    _ = (∑' A, (μ A).toReal) * G.sopt := tsum_mul_right
    _ = G.sopt := by rw [htsum1, one_mul]

/-- Subgraph monotonicity of `SOpt`: adding edges can only increase `SOpt`. -/
theorem sopt_mono_neighbors [DecidableEq S] {G₁ G₂ : BMatchingInstance S T}
    (hcap : G₁.cap = G₂.cap) (hweight : G₁.weight = G₂.weight) (hprob : G₁.prob = G₂.prob)
    (hsub : ∀ r, G₁.neighbors r ⊆ G₂.neighbors r) :
    G₁.sopt ≤ G₂.sopt := by
  refine csSup_le ⟨(DetOfflineAlg.mk fun _ _ ↦ none).expectedReward G₁, ⟨fun _ _ ↦ none⟩, rfl⟩ ?_
  rintro _ ⟨A, rfl⟩
  let A' : DetOfflineAlg S T :=
    ⟨fun r hist ↦
      match A.choose r hist with
      | some s => if s ∈ G₁.neighbors r then some s else none
      | none => none⟩
  have hrun (Z : S × Fin T → Bool) (t : ℕ) (ht : t ≤ T) :
      A.runHistoryUpTo G₁ Z t ht = A'.runHistoryUpTo G₂ Z t ht := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      rw [A.runHistoryUpTo_succ, A'.runHistoryUpTo_succ, hprev]
      have hstep :
          admissibleStep G₁.cap (G₁.neighbors ⟨t, ht⟩)
              (matchesOfHist (A'.runHistoryUpTo G₂ Z t (Nat.le_of_succ_le ht)))
              (A.choose ⟨t, ht⟩ (A'.runHistoryUpTo G₂ Z t (Nat.le_of_succ_le ht))) =
          admissibleStep G₂.cap (G₂.neighbors ⟨t, ht⟩)
              (matchesOfHist (A'.runHistoryUpTo G₂ Z t (Nat.le_of_succ_le ht)))
              (A'.choose ⟨t, ht⟩ (A'.runHistoryUpTo G₂ Z t (Nat.le_of_succ_le ht))) := by
        rw [hcap]
        dsimp only [A']
        cases h : A.choose ⟨t, ht⟩ (A'.runHistoryUpTo G₂ Z t (Nat.le_of_succ_le ht)) with
        | none => rfl
        | some s =>
          by_cases hs : s ∈ G₁.neighbors ⟨t, ht⟩
          · simp only [hs, ↓reduceIte, admissibleStep_some, hsub ⟨t, ht⟩ hs]
          · simp only [hs, ↓reduceIte, admissibleStep_none]
            exact admissibleStep_some_of_not fun h' ↦ hs h'.1
      simp only [DetOfflineAlg.assignmentAt_eq_admissibleStep, hprev, hstep]
  have hpmf : G₁.edgePMF = G₂.edgePMF :=
    edgePMF_congr fun s r ↦ congrFun (congrFun hprob s) r
  have hEq : A.expectedReward G₁ = A'.expectedReward G₂ := by
    rw [DetOfflineAlg.expectedReward_eq_pmfExpect, DetOfflineAlg.expectedReward_eq_pmfExpect, hpmf]
    refine pmfExpect_congr fun Z ↦ ?_
    simp only [DetOfflineAlg.totalReward_eq_sum, DetOfflineAlg.matchCount_eq_matchesOfHist,
      DetOfflineAlg.runHistory_eq_runHistoryUpTo, hweight, hrun Z T le_rfl]
  dsimp only
  rw [hEq]
  exact G₂.expectedReward_le_sopt A'

/-- Vertex-splitting construction: replace every server `s ∈ S` of capacity `b` by `b`
unit-capacity copies `(s, j)` (`j : Fin b`) with identical neighbors, weights, and edge
probabilities (`arXiv:2411.16947`, §2.2). -/
@[expose] def vertexSplit (G : BMatchingInstance S T) (b : ℕ) :
    BMatchingInstance (S × Fin b) T where
  cap := fun _ ↦ 1
  weight := fun p ↦ G.weight p.1
  weight_nonneg := fun p ↦ G.weight_nonneg p.1
  neighbors := fun r ↦ (G.neighbors r).product Finset.univ
  prob := fun p r ↦ G.prob p.1 r
  prob_mem_Icc := fun p r ↦ G.prob_mem_Icc p.1 r

omit [Fintype S] in
@[simp] theorem vertexSplit_cap (G : BMatchingInstance S T) (b : ℕ) (p : S × Fin b) :
    (G.vertexSplit b).cap p = 1 := rfl

omit [Fintype S] in
@[simp] theorem vertexSplit_weight (G : BMatchingInstance S T) (b : ℕ) (p : S × Fin b) :
    (G.vertexSplit b).weight p = G.weight p.1 := rfl

omit [Fintype S] in
@[simp] theorem vertexSplit_neighbors (G : BMatchingInstance S T) (b : ℕ) (r : Fin T) :
    (G.vertexSplit b).neighbors r = (G.neighbors r).product Finset.univ := rfl

omit [Fintype S] in
@[simp] theorem vertexSplit_prob (G : BMatchingInstance S T) (b : ℕ) (p : S × Fin b) (r : Fin T) :
    (G.vertexSplit b).prob p r = G.prob p.1 r := rfl

private theorem pmf_bind_congr {α β : Type*} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff μ a).mpr ha)]

private def replaySplit [DecidableEq S]
    (G : BMatchingInstance S T) (b : ℕ) (A' : DetOfflineAlg (S × Fin b) T) :
    (t : ℕ) → t ≤ T → List Bool → List (Option (S × Fin b) × Bool)
  | 0, _, _ => []
  | t + 1, ht, bs =>
    let prev := replaySplit G b A' t (Nat.le_of_succ_le ht) bs.dropLast
    let r : Fin T := ⟨t, ht⟩
    let c := admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
      (matchesOfHist prev) (A'.choose r prev)
    let ok := match c with
      | some _ => bs.getLastD false
      | none => false
    prev ++ [(c, ok)]

/-- **Vertex-splitting invariance of `SOpt`**: replacing every server of uniform capacity `b`
by `b` unit-capacity copies preserves `SOpt` (`arXiv:2411.16947`, §2.2). -/
theorem sopt_vertexSplit [DecidableEq S] (G : BMatchingInstance S T) (b : ℕ)
    (hcap : ∀ s, G.cap s = b) :
    (G.vertexSplit b).sopt = G.sopt := by
  let proj : List (Option (S × Fin b) × Bool) → List (Option S × Bool) :=
    fun hist ↦ hist.map fun x ↦ (x.1.map Prod.fst, x.2)
  have hproj_matches (hist : List (Option (S × Fin b) × Bool)) (s : S) :
      matchesOfHist (proj hist) s = ∑ j : Fin b, matchesOfHist hist (s, j) := by
    induction hist with
    | nil => simp [proj]
    | cons hd tl ih =>
      rcases hd with ⟨c, ok⟩
      simp only [proj, List.map_cons]
      have hconsS (x : Option S × Bool) (l : List (Option S × Bool)) (a : S) :
          matchesOfHist (x :: l) a = matchesOfHist [x] a + matchesOfHist l a := by
        simpa using matchesOfHist_append [x] l a
      have hconsP (x : Option (S × Fin b) × Bool) (l : List (Option (S × Fin b) × Bool))
          (a : S × Fin b) :
          matchesOfHist (x :: l) a = matchesOfHist [x] a + matchesOfHist l a := by
        simpa using matchesOfHist_append [x] l a
      rw [hconsS, ih]
      simp_rw [hconsP (c, ok) tl, Finset.sum_add_distrib]
      congr 1
      cases c with
      | none => simp [matchesOfHist_singleton]
      | some p =>
        rcases p with ⟨s', j'⟩
        by_cases hs : s' = s <;> cases ok
        · simp [hs, matchesOfHist_singleton]
        · subst hs
          simp only [Option.map_some, matchesOfHist_singleton, and_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq, true_and]
          rw [Finset.sum_ite_eq Finset.univ j']
          simp
        · simp [hs, matchesOfHist_singleton]
        · simp [hs, matchesOfHist_singleton]
  have hproj_reward (hist : List (Option (S × Fin b) × Bool)) :
      ∑ p : S × Fin b, (G.vertexSplit b).weight p * (matchesOfHist hist p : ℝ) =
        ∑ s : S, G.weight s * (matchesOfHist (proj hist) s : ℝ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [vertexSplit, ← Finset.mul_sum, hproj_matches, Nat.cast_sum]
  have hrew_eq (A' : DetOfflineAlg (S × Fin b) T) (A : DetOfflineAlg S T)
      (hmap : (A'.runHistoryDist (G.vertexSplit b) T le_rfl).map proj =
        A.runHistoryDist G T le_rfl) :
      A'.expectedReward (G.vertexSplit b) = A.expectedReward G := by
    rw [A'.expectedReward_eq_tsum_runHistoryDist, A.expectedReward_eq_tsum_runHistoryDist, ← hmap]
    have hfin : (A'.runHistoryDist (G.vertexSplit b) T le_rfl).support.Finite := by
      rw [← A'.edgePMF_map_runHistoryUpTo (G.vertexSplit b) T le_rfl, PMF.support_map]
      exact Set.toFinite _
    rw [tsum_map_toReal_mul hfin proj (fun h ↦ ∑ s, G.weight s * (matchesOfHist h s : ℝ))]
    exact tsum_congr fun h' ↦ congrArg _ (hproj_reward h')
  -- Direction 1: `sopt (vertexSplit G b) ≤ sopt G`
  have hle : (G.vertexSplit b).sopt ≤ G.sopt := by
    refine csSup_le ⟨(DetOfflineAlg.mk fun _ _ ↦ none).expectedReward (G.vertexSplit b),
      ⟨fun _ _ ↦ none⟩, rfl⟩ ?_
    rintro _ ⟨A', rfl⟩
    dsimp only
    let A : DetOfflineAlg S T :=
      ⟨fun r hist ↦
        let h' := replaySplit G b A' r.1 (Nat.le_of_lt r.2) (hist.map Prod.snd)
        (admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
          (matchesOfHist h') (A'.choose r h')).map Prod.fst⟩
    have hreplay_inv (t : ℕ) (ht : t ≤ T) :
        (A'.runHistoryDist (G.vertexSplit b) t ht).map proj =
          A.runHistoryDist G t ht ∧
        ∀ h ∈ (A'.runHistoryDist (G.vertexSplit b) t ht).support,
          replaySplit G b A' t ht ((proj h).map Prod.snd) = h ∧
          ∀ p, matchesOfHist h p ≤ 1 := by
      induction t with
      | zero =>
        refine ⟨by simp [proj], fun h hh ↦ ?_⟩
        simp only [DetOfflineAlg.runHistoryDist_zero, PMF.support_pure,
          Set.mem_singleton_iff] at hh
        subst hh
        exact ⟨rfl, fun _ ↦ Nat.zero_le 1⟩
      | succ t ih =>
        obtain ⟨hdist, hsupp⟩ := ih (Nat.le_of_succ_le ht)
        let r : Fin T := ⟨t, ht⟩
        have hstep_comm (h : List (Option (S × Fin b) × Bool))
            (hh : h ∈ (A'.runHistoryDist (G.vertexSplit b) t (Nat.le_of_succ_le ht)).support) :
            (A'.stepPMF (G.vertexSplit b) r h).map proj = A.stepPMF G r (proj h) := by
          obtain ⟨hrep, hle1⟩ := hsupp h hh
          have hchoose : A.choose r (proj h) =
              (admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
                (matchesOfHist h) (A'.choose r h)).map Prod.fst := by
            simp only [A, r, hrep]
          cases hc : admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
              (matchesOfHist h) (A'.choose r h) with
          | none =>
            have hadm : admissibleStep G.cap (G.neighbors r) (matchesOfHist (proj h))
                (A.choose r (proj h)) = none := by
              rw [hchoose, hc]; rfl
            rw [A'.stepPMF_eq_pure_of_none _ _ _ hc, A.stepPMF_eq_pure_of_none _ _ _ hadm]
            simp [proj]
          | some p =>
            rcases p with ⟨s, j⟩
            have hmem : (s, j) ∈ (G.vertexSplit b).neighbors r :=
              (admissibleStep_eq_some_iff.mp hc).2.1
            have hlt1 : matchesOfHist h (s, j) < 1 :=
              (admissibleStep_eq_some_iff.mp hc).2.2
            have hs_mem : s ∈ G.neighbors r := (Finset.mem_product.mp hmem).1
            have hsum_lt : matchesOfHist (proj h) s < G.cap s := by
              rw [hproj_matches, hcap s]
              have hlt' : ∑ j' : Fin b, matchesOfHist h (s, j') < ∑ _j' : Fin b, 1 :=
                Finset.sum_lt_sum (fun j' _ ↦ hle1 (s, j')) ⟨j, Finset.mem_univ j, hlt1⟩
              simpa [Finset.sum_const, Finset.card_univ] using hlt'
            have hadm : admissibleStep G.cap (G.neighbors r) (matchesOfHist (proj h))
                (A.choose r (proj h)) = some s := by
              rw [hchoose, hc]
              exact admissibleStep_some_of_mem hs_mem hsum_lt
            rw [A'.stepPMF_eq_map_of_some _ _ _ hc, A.stepPMF_eq_map_of_some _ _ _ hadm,
              PMF.map_comp]
            congr 1
            ext ok
            simp [proj]
        have hdist' : (A'.runHistoryDist (G.vertexSplit b) (t + 1) ht).map proj =
            A.runHistoryDist G (t + 1) ht := by
          simp only [DetOfflineAlg.runHistoryDist_succ, PMF.map_bind, ← hdist, PMF.bind_map]
          exact pmf_bind_congr _ fun h hh ↦ hstep_comm h hh
        refine ⟨hdist', fun h' hh' ↦ ?_⟩
        simp only [DetOfflineAlg.runHistoryDist_succ, PMF.mem_support_bind_iff] at hh'
        rcases hh' with ⟨h, hh, hstep⟩
        obtain ⟨hrep, hle1⟩ := hsupp h hh
        cases hc : admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors ⟨t, ht⟩)
            (matchesOfHist h) (A'.choose ⟨t, ht⟩ h) with
        | none =>
          rw [A'.stepPMF_eq_pure_of_none _ _ _ hc, PMF.mem_support_pure_iff] at hstep
          subst hstep
          have hdrop : ((proj (h ++ [(none, false)])).map Prod.snd).dropLast =
              (proj h).map Prod.snd := by
            simp [proj]
          refine ⟨?_, fun p ↦ ?_⟩
          · simp only [replaySplit, hdrop, hrep, hc]
          · rw [matchesOfHist_append, matchesOfHist_singleton]
            simpa using hle1 p
        | some p₀ =>
          rw [A'.stepPMF_eq_map_of_some _ _ _ hc, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨ok, _, rfl⟩
          have hdrop : ((proj (h ++ [(some p₀, ok)])).map Prod.snd).dropLast =
              (proj h).map Prod.snd := by
            simp [proj]
          have hlast : ((proj (h ++ [(some p₀, ok)])).map Prod.snd).getLastD false = ok := by
            simp [proj]
          refine ⟨?_, fun p ↦ ?_⟩
          · simp only [replaySplit, hdrop, hrep, hc, hlast]
          · rw [matchesOfHist_append, matchesOfHist_singleton]
            split_ifs with hmatch
            · rcases hmatch with ⟨hp, _⟩
              injection hp with hp'
              subst hp'
              have hlt1 : matchesOfHist h p₀ < 1 := (admissibleStep_eq_some_iff.mp hc).2.2
              omega
            · simpa using hle1 p
    rw [hrew_eq A' A (hreplay_inv T le_rfl).1]
    exact G.expectedReward_le_sopt A
  -- Direction 2: `sopt G ≤ sopt (vertexSplit G b)`
  have hge : G.sopt ≤ (G.vertexSplit b).sopt := by
    refine csSup_le ⟨(DetOfflineAlg.mk fun _ _ ↦ none).expectedReward G,
      ⟨fun _ _ ↦ none⟩, rfl⟩ ?_
    rintro _ ⟨A, rfl⟩
    dsimp only
    let A' : DetOfflineAlg (S × Fin b) T :=
      ⟨fun r hist' ↦
        let h := proj hist'
        match A.choose r h with
        | some s =>
          let k := matchesOfHist h s
          if hk : k < b then some (s, ⟨k, hk⟩) else none
        | none => none⟩
    have hinv (t : ℕ) (ht : t ≤ T) :
        (A'.runHistoryDist (G.vertexSplit b) t ht).map proj = A.runHistoryDist G t ht ∧
        ∀ h' ∈ (A'.runHistoryDist (G.vertexSplit b) t ht).support,
          ∀ s (j : Fin b), matchesOfHist h' (s, j) =
            if j.1 < matchesOfHist (proj h') s then 1 else 0 := by
      induction t with
      | zero =>
        refine ⟨by simp [proj], fun h' hh' s j ↦ ?_⟩
        simp only [DetOfflineAlg.runHistoryDist_zero, PMF.support_pure,
          Set.mem_singleton_iff] at hh'
        subst hh'
        simp [proj]
      | succ t ih =>
        obtain ⟨hdist, hsupp⟩ := ih (Nat.le_of_succ_le ht)
        let r : Fin T := ⟨t, ht⟩
        have hstep_comm (h' : List (Option (S × Fin b) × Bool))
            (hh' : h' ∈ (A'.runHistoryDist (G.vertexSplit b) t (Nat.le_of_succ_le ht)).support) :
            (A'.stepPMF (G.vertexSplit b) r h').map proj = A.stepPMF G r (proj h') := by
          cases hch : A.choose r (proj h') with
          | none =>
            have hadm' : admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
                (matchesOfHist h') (A'.choose r h') = none := by
              simp [A', hch]
            have hadm : admissibleStep G.cap (G.neighbors r) (matchesOfHist (proj h'))
                (A.choose r (proj h')) = none := by
              rw [hch]; rfl
            rw [A'.stepPMF_eq_pure_of_none _ _ _ hadm', A.stepPMF_eq_pure_of_none _ _ _ hadm]
            simp [proj]
          | some s =>
            by_cases hlt : matchesOfHist (proj h') s < b
            · have hlt_cap : matchesOfHist (proj h') s < G.cap s := by rw [hcap s]; exact hlt
              have hzero : matchesOfHist h' (s, ⟨matchesOfHist (proj h') s, hlt⟩) = 0 := by
                rw [hsupp h' hh' s ⟨matchesOfHist (proj h') s, hlt⟩]
                simp
              by_cases hmem : s ∈ G.neighbors r
              · have hadm' : admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
                    (matchesOfHist h') (A'.choose r h') =
                    some (s, ⟨matchesOfHist (proj h') s, hlt⟩) := by
                  simp only [A', hch, hlt, ↓reduceDIte]
                  exact admissibleStep_some_of_mem
                    (Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩) (by simp [hzero])
                have hadm : admissibleStep G.cap (G.neighbors r) (matchesOfHist (proj h'))
                    (A.choose r (proj h')) = some s := by
                  rw [hch]
                  exact admissibleStep_some_of_mem hmem hlt_cap
                rw [A'.stepPMF_eq_map_of_some _ _ _ hadm', A.stepPMF_eq_map_of_some _ _ _ hadm,
                  PMF.map_comp]
                congr 1
                ext ok
                simp [proj]
              · have hnot' : (s, ⟨matchesOfHist (proj h') s, hlt⟩) ∉
                    (G.vertexSplit b).neighbors r := fun hm ↦
                  hmem (Finset.mem_product.mp hm).1
                have hadm' : admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
                    (matchesOfHist h') (A'.choose r h') = none := by
                  simp only [A', hch, hlt, ↓reduceDIte]
                  exact admissibleStep_some_of_not fun h ↦ hnot' h.1
                have hadm : admissibleStep G.cap (G.neighbors r) (matchesOfHist (proj h'))
                    (A.choose r (proj h')) = none := by
                  rw [hch]
                  exact admissibleStep_some_of_not fun h ↦ hmem h.1
                rw [A'.stepPMF_eq_pure_of_none _ _ _ hadm', A.stepPMF_eq_pure_of_none _ _ _ hadm]
                simp [proj]
            · have hnot_cap : ¬ matchesOfHist (proj h') s < G.cap s := by rw [hcap s]; exact hlt
              have hadm' : admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors r)
                  (matchesOfHist h') (A'.choose r h') = none := by
                simp [A', hch, hlt]
              have hadm : admissibleStep G.cap (G.neighbors r) (matchesOfHist (proj h'))
                  (A.choose r (proj h')) = none := by
                rw [hch]
                exact admissibleStep_some_of_not fun h ↦ hnot_cap h.2
              rw [A'.stepPMF_eq_pure_of_none _ _ _ hadm', A.stepPMF_eq_pure_of_none _ _ _ hadm]
              simp [proj]
        have hdist' : (A'.runHistoryDist (G.vertexSplit b) (t + 1) ht).map proj =
            A.runHistoryDist G (t + 1) ht := by
          simp only [DetOfflineAlg.runHistoryDist_succ, PMF.map_bind, ← hdist, PMF.bind_map]
          exact pmf_bind_congr _ fun h' hh' ↦ hstep_comm h' hh'
        refine ⟨hdist', fun h'' hh'' s j ↦ ?_⟩
        simp only [DetOfflineAlg.runHistoryDist_succ, PMF.mem_support_bind_iff] at hh''
        rcases hh'' with ⟨h', hh', hstep⟩
        cases hc : admissibleStep (G.vertexSplit b).cap ((G.vertexSplit b).neighbors ⟨t, ht⟩)
            (matchesOfHist h') (A'.choose ⟨t, ht⟩ h') with
        | none =>
          rw [A'.stepPMF_eq_pure_of_none _ _ _ hc, PMF.mem_support_pure_iff] at hstep
          subst hstep
          have hpm : matchesOfHist (proj (h' ++ [(none, false)])) s =
              matchesOfHist (proj h') s := by
            simp [proj, matchesOfHist_append, matchesOfHist_singleton]
          rw [matchesOfHist_append, matchesOfHist_singleton, hpm]
          simpa using hsupp h' hh' s j
        | some p₀ =>
          rw [A'.stepPMF_eq_map_of_some _ _ _ hc, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨ok, _, rfl⟩
          have hch_eq : A'.choose ⟨t, ht⟩ h' = some p₀ := (admissibleStep_eq_some_iff.mp hc).1
          cases hA : A.choose ⟨t, ht⟩ (proj h') with
          | none => simp [A', hA] at hch_eq
          | some s₀ =>
            simp only [A', hA] at hch_eq
            split_ifs at hch_eq with hlt
            injection hch_eq with hp₀
            subst hp₀
            rw [matchesOfHist_append, matchesOfHist_singleton]
            have hpm : matchesOfHist (proj (h' ++ [(some (s₀, ⟨matchesOfHist (proj h') s₀, hlt⟩),
                ok)])) s = matchesOfHist (proj h') s + (if s₀ = s ∧ ok = true then 1 else 0) := by
              simp [proj, matchesOfHist_append, matchesOfHist_singleton]
            rw [hpm, hsupp h' hh' s j]
            by_cases hs : s₀ = s
            · subst hs
              cases ok
              · simp
              · by_cases hj : j.1 = matchesOfHist (proj h') s₀
                · have hjeq : (⟨matchesOfHist (proj h') s₀, hlt⟩ : Fin b) = j := Fin.ext hj.symm
                  simp [hjeq, hj]
                · have hjne : (⟨matchesOfHist (proj h') s₀, hlt⟩ : Fin b) ≠ j := fun h ↦
                    hj (congrArg Fin.val h).symm
                  have hlt_iff : j.1 < matchesOfHist (proj h') s₀ + 1 ↔
                      j.1 < matchesOfHist (proj h') s₀ := by omega
                  simp [hjne, hlt_iff]
            · simp [hs]
    rw [← hrew_eq A' A (hinv T le_rfl).1]
    exact (G.vertexSplit b).expectedReward_le_sopt A'
  exact le_antisymm hle hge

end Benchmarks

end BMatchingInstance

end Papers.arxiv_2411_16947
