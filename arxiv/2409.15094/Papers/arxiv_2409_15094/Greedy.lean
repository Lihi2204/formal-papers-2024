module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Bender, Aum Desai, Jialin He, Oliver
   Thompson, Pramithas Upreti, "Dynamic Pricing Algorithms for Online Set Cover",
   arXiv:2409.15094, https://arxiv.org/abs/2409.15094. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Papers.arxiv_2409_15094.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Performance of GREEDY for Online Set Cover (Section 2)

This module formalizes Section 2 of
*Dynamic Pricing Algorithms for Online Set Cover* (`arXiv:2409.15094`):

* Definition of greedy OSC algorithms (`OnlineAlgorithm.IsGreedy`) and their exact equivalence with
  greedy client responses under the uniformly zero surcharge dynamic pricing scheme
  (`zeroSurchargePricing`).
* Construction of the canonical tie-broken greedy algorithm (`greedyAlgorithm`) and the hard
  frequency-2 instance from Figure 1 (`greedyHardInstance`).
* Proof of Lemma 1 (`lemma_greedy_unbounded_competitive_ratio`): the competitive ratio of every
  greedy algorithm is unbounded with respect to the frequency parameter (already at frequency `2`),
  yielding a linear lower bound in `n` (`greedy_linear_lower_bound`).
-/

public section

namespace Papers.arxiv_2409_15094

universe u v

section GreedyDefs

variable {X : Type u} {ι : Type v} [Fintype ι]

/-- An online algorithm `alg` is **greedy** (Section 2) if whenever an uncovered element `η`
arrives, it purchases a set covering `η` of minimum base cost `c_S`. -/
def OnlineAlgorithm.IsGreedy {I : OSCInstance X ι} (alg : OnlineAlgorithm I) : Prop :=
  ∀ (hist : List X) (η : X), η ∈ alg.uncovered hist →
    ∀ i : ι, η ∈ I.sets i → I.cost (alg.choose hist η) ≤ I.cost i

/-- The dynamic pricing algorithm that posts a uniformly zero surcharge `ρ ≡ 0` (Section 2). -/
def zeroSurchargePricing (I : OSCInstance X ι) : DynamicPricingAlgorithm I where
  surcharge _ _ := 0
  surcharge_nonneg _ _ := le_rfl

/-- Under `zeroSurchargePricing`, total prices equal base costs. -/
@[simp]
theorem zeroSurchargePricing_totalPrice (I : OSCInstance X ι) (hist : List X) (i : ι) :
    (zeroSurchargePricing I).totalPrice hist i = I.cost i := by
  rw [DynamicPricingAlgorithm.totalPrice_eq]
  change I.cost i + 0 = I.cost i
  exact add_zero _

/-- An online algorithm is greedy if and only if it is a greedy client response to the
uniformly zero surcharge dynamic pricing algorithm (Section 2). -/
theorem OnlineAlgorithm.isGreedy_iff_isGreedyClient_zeroSurcharge {I : OSCInstance X ι}
    (alg : OnlineAlgorithm I) :
    alg.IsGreedy ↔ (zeroSurchargePricing I).IsGreedyClient alg := by
  rw [OnlineAlgorithm.IsGreedy, DynamicPricingAlgorithm.isGreedyClient_iff]
  simp only [zeroSurchargePricing_totalPrice]

/-- Helper selecting a minimum-cost covering set for `η`, breaking ties by the linear order on
`ι`. -/
private noncomputable def greedyPick (I : OSCInstance X ι) [LinearOrder ι] (η : X) : ι := by
  classical
  have hne : (Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).Nonempty := by
    obtain ⟨i, hi⟩ := I.coverable η
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  exact (ofLex ((Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).inf' hne
    (fun i ↦ toLex (I.cost i, i)))).2

private theorem greedyPick_mem (I : OSCInstance X ι) [LinearOrder ι] (η : X) :
    η ∈ I.sets (greedyPick I η) := by
  classical
  unfold greedyPick
  have hne : (Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).Nonempty := by
    obtain ⟨i, hi⟩ := I.coverable η
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hjEq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun i : ι ↦ toLex (I.cost i, i))
  change η ∈ I.sets (ofLex ((Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).inf' hne
    (fun i ↦ toLex (I.cost i, i)))).2
  rw [hjEq]
  exact (Finset.mem_filter.1 hj).2

private theorem greedyPick_le (I : OSCInstance X ι) [LinearOrder ι] {η : X} {i : ι}
    (hi : η ∈ I.sets i) :
    I.cost (greedyPick I η) ≤ I.cost i := by
  classical
  unfold greedyPick
  have hne : (Finset.univ.filter (fun j : ι ↦ η ∈ I.sets j)).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, _, hjEq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun j : ι ↦ toLex (I.cost j, j))
  change I.cost (ofLex ((Finset.univ.filter (fun j : ι ↦ η ∈ I.sets j)).inf' hne
    (fun j ↦ toLex (I.cost j, j)))).2 ≤ I.cost i
  rw [hjEq]
  have hle : toLex (I.cost j, j) ≤ toLex (I.cost i, i) := by
    rw [← hjEq]
    exact Finset.inf'_le (fun k : ι ↦ toLex (I.cost k, k))
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  exact (Prod.Lex.le_iff.1 hle).elim le_of_lt (fun h ↦ h.1.le)

/-- A canonical deterministic greedy algorithm that breaks cost ties using a linear order on `ι`. -/
noncomputable def greedyAlgorithm (I : OSCInstance X ι) [LinearOrder ι] :
    OnlineAlgorithm I where
  choose _ η := greedyPick I η
  choose_mem _ η := greedyPick_mem I η

/-- The canonical `greedyAlgorithm` satisfies `IsGreedy`. -/
theorem greedyAlgorithm_isGreedy (I : OSCInstance X ι) [LinearOrder ι] :
    (greedyAlgorithm I).IsGreedy := by
  intro _ η _ i hi
  exact greedyPick_le I hi

end GreedyDefs

section HardInstance

/-- The hard instance for GREEDY from Section 2 (Figure 1): universe `Fin n`, `n` singleton sets
`some i` of cost `1`, and the grand set `none` covering all of `Fin n` of cost `1 + ε`. -/
def greedyHardInstance (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    OSCInstance (Fin n) (Option (Fin n)) where
  sets
    | some i => {i}
    | none => Set.univ
  cost
    | some _ => 1
    | none => 1 + ε
  cost_nonneg
    | some _ => zero_le_one
    | none => by linarith
  coverable η := ⟨some η, Set.mem_singleton η⟩

/-- Every element in `greedyHardInstance` is covered by exactly `2` sets: its singleton `some η`
and the grand set `none`. -/
theorem greedyHardInstance_elemFrequency (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (η : Fin n) :
    (greedyHardInstance n ε hε).elemFrequency η = 2 := by
  classical
  rw [OSCInstance.elemFrequency_eq_card_filter]
  have hEq : Finset.univ.filter (fun j : Option (Fin n) ↦ η ∈ (greedyHardInstance n ε hε).sets j) =
      ({none, some η} : Finset (Option (Fin n))) := by
    ext j
    rw [Finset.mem_filter]
    cases j with
    | none => simp [greedyHardInstance]
    | some i =>
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, Option.some.injEq, greedyHardInstance, Set.mem_singleton_iff,
        eq_comm]
  rw [hEq, Finset.card_pair (by simp)]

/-- For `n ≥ 1`, the frequency of `greedyHardInstance` is `2`. -/
theorem greedyHardInstance_frequency {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (hε : 0 ≤ ε) :
    (greedyHardInstance n ε hε).frequency = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_antisymm
  · rw [OSCInstance.frequency_le_iff]
    intro η
    rw [greedyHardInstance_elemFrequency]
  · obtain ⟨η⟩ := ‹Nonempty (Fin n)›
    have h := (greedyHardInstance n ε hε).elemFrequency_le_frequency η
    rwa [greedyHardInstance_elemFrequency] at h

/-- On `greedyHardInstance` with `0 < ε`, any greedy algorithm buys exactly the prefix of
singletons `{some j | j < k}` after the first `k` requests `0, 1, ..., k - 1`. -/
private theorem greedy_runPurchased_take {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (alg : OnlineAlgorithm (greedyHardInstance n ε hε.le)) (halg : alg.IsGreedy)
    (k : ℕ) (hk : k ≤ n) :
    alg.runPurchased ((List.finRange n).take k) =
      Finset.univ.filter (fun j : Option (Fin n) ↦ ∃ i : Fin n, j = some i ∧ i.val < k) := by
  induction k with
  | zero =>
    ext j
    simp
  | succ k ih =>
    have hk_lt : k < n := hk
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hk_lt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk_lt])]
      simp
    rw [htake]
    have hprev := ih (Nat.le_of_succ_le hk)
    set η : Fin n := ⟨k, hk_lt⟩
    have huncov : ¬ (greedyHardInstance n ε hε.le).CoveredBy
        (alg.runPurchased ((List.finRange n).take k)) η := by
      rw [OSCInstance.coveredBy_iff]
      rintro ⟨j, hj, hmem⟩
      rw [hprev, Finset.mem_filter] at hj
      obtain ⟨_, i, rfl, hik⟩ := hj
      have hEq : η = i := by simpa [greedyHardInstance] using hmem
      have hval : k = i.val := congrArg Fin.val hEq
      omega
    have hchoose : alg.choose ((List.finRange n).take k) η = some η := by
      have hmem := alg.choose_mem ((List.finRange n).take k) η
      have hle := halg ((List.finRange n).take k) η
        ((alg.mem_uncovered_iff _ η).2 huncov) (some η) (Set.mem_singleton η)
      cases hval : alg.choose ((List.finRange n).take k) η with
      | none =>
        rw [hval] at hle
        change (1 + ε : ℝ) ≤ 1 at hle
        linarith
      | some i =>
        rw [hval] at hmem
        have hEq : η = i := by simpa [greedyHardInstance] using hmem
        subst hEq
        rfl
    rw [alg.runPurchased_append_singleton_of_not_covered _ η huncov, hprev, hchoose]
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, rfl, hik⟩)
      · exact ⟨η, rfl, Nat.lt_succ_self k⟩
      · exact ⟨i, rfl, Nat.lt_succ_of_lt hik⟩
    · rintro ⟨i, rfl, hik⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hik with hlt | heq
      · exact Or.inr ⟨i, rfl, hlt⟩
      · left
        congr 1
        exact Fin.ext heq

/-- On `greedyHardInstance` with `0 < ε`, every greedy algorithm purchases all `n` singletons
when presented with `List.finRange n`. -/
theorem greedy_runPurchased_hardInstance {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (alg : OnlineAlgorithm (greedyHardInstance n ε hε.le)) (halg : alg.IsGreedy) :
    alg.runPurchased (List.finRange n) = Finset.univ.image some := by
  have h := greedy_runPurchased_take hε alg halg n le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl, _⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl, i.isLt⟩

/-- On `greedyHardInstance` with `0 < ε`, every greedy algorithm incurs total cost `n`. -/
theorem greedy_algCost_hardInstance {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (alg : OnlineAlgorithm (greedyHardInstance n ε hε.le)) (halg : alg.IsGreedy) :
    alg.algCost (List.finRange n) = n := by
  rw [OnlineAlgorithm.algCost_eq_coverCost, greedy_runPurchased_hardInstance hε alg halg,
    OSCInstance.coverCost_eq_sum,
    Finset.sum_image (by intro a _ b _ h; exact Option.some_injective _ h)]
  simp [greedyHardInstance]

/-- The grand set `{none}` covers `List.finRange n` at cost `1 + ε`, so `optCost ≤ 1 + ε`. -/
theorem greedyHardInstance_optCost_le (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    (greedyHardInstance n ε hε).optCost (List.finRange n) ≤ 1 + ε := by
  have hcov : (greedyHardInstance n ε hε).IsCover (List.finRange n) {none} := by
    rw [OSCInstance.isCover_iff]
    intro η _
    exact ⟨none, Finset.mem_singleton_self none, Set.mem_univ η⟩
  have hle := (greedyHardInstance n ε hε).optCost_le_coverCost hcov
  simpa [OSCInstance.coverCost_singleton, greedyHardInstance] using hle

/-- Every cover of `List.finRange n` has cost at least `min (n : ℝ) (1 + ε)`. -/
theorem greedyHardInstance_optCost_eq {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) :
    (greedyHardInstance n ε hε).optCost (List.finRange n) = min (n : ℝ) (1 + ε) := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · have hcov : (greedyHardInstance n ε hε).IsCover (List.finRange n)
          (Finset.univ.image some) := by
        rw [OSCInstance.isCover_iff]
        intro η _
        exact ⟨some η, Finset.mem_image_of_mem some (Finset.mem_univ η), Set.mem_singleton η⟩
      have hle := (greedyHardInstance n ε hε).optCost_le_coverCost hcov
      rw [OSCInstance.coverCost_eq_sum,
        Finset.sum_image (by intro a _ b _ h; exact Option.some_injective _ h)] at hle
      simpa [greedyHardInstance] using hle
    · exact greedyHardInstance_optCost_le n ε hε
  · rw [OSCInstance.le_optCost_iff]
    intro C hC
    rw [OSCInstance.isCover_iff] at hC
    by_cases hnone : none ∈ C
    · have hsub : ({none} : Finset (Option (Fin n))) ⊆ C := Finset.singleton_subset_iff.2 hnone
      have hle := (greedyHardInstance n ε hε).coverCost_mono hsub
      simp only [OSCInstance.coverCost_singleton, greedyHardInstance] at hle
      exact (min_le_right _ _).trans hle
    · have hsub : Finset.univ.image some ⊆ C := by
        intro j hj
        obtain ⟨η, _, rfl⟩ := Finset.mem_image.1 hj
        obtain ⟨k, hkC, hkmem⟩ := hC η (List.mem_finRange η)
        cases k with
        | none => exact (hnone hkC).elim
        | some i =>
          have hEq : η = i := by simpa [greedyHardInstance] using hkmem
          subst hEq
          exact hkC
      have hle := (greedyHardInstance n ε hε).coverCost_mono hsub
      rw [OSCInstance.coverCost_eq_sum,
        Finset.sum_image (by intro a _ b _ h; exact Option.some_injective _ h)] at hle
      simp only [greedyHardInstance, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hle
      exact (min_le_left _ _).trans hle

/-- **Linear lower bound for GREEDY** (Section 2): on the frequency-`2` instance with `n ≥ 2`
elements and `0 < ε` satisfying `1 + ε ≤ n`, every greedy algorithm achieves exact competitive
ratio `n / (1 + ε)` on `List.finRange n`. -/
theorem greedy_linear_lower_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 1 + ε ≤ n)
    (alg : OnlineAlgorithm (greedyHardInstance n ε hε.le)) (halg : alg.IsGreedy) :
    alg.algCost (List.finRange n) /
        (greedyHardInstance n ε hε.le).optCost (List.finRange n) =
      (n : ℝ) / (1 + ε) := by
  rw [greedy_algCost_hardInstance hε alg halg, greedyHardInstance_optCost_eq ε hε.le,
    min_eq_right hn]

/-- **Lemma 1** (Section 2): The GREEDY algorithm has an unbounded competitive ratio with respect
to the frequency parameter. Specifically, for every real bound `M`, there exists an OSC instance
`I` of frequency `2` and a request sequence `reqs` with `0 < I.optCost reqs` such that every greedy
algorithm fails to be `M`-competitive and achieves ratio strictly exceeding `M`. -/
theorem lemma_greedy_unbounded_competitive_ratio (M : ℝ) :
    ∃ (n : ℕ) (I : OSCInstance (Fin n) (Option (Fin n))) (reqs : List (Fin n)),
      I.frequency = 2 ∧
      0 < I.optCost reqs ∧
      ∀ alg : OnlineAlgorithm I, alg.IsGreedy →
        M * I.optCost reqs < alg.algCost reqs ∧
        M < alg.algCost reqs / I.optCost reqs ∧
        ¬ alg.IsCompetitive M := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max M 1)
  have hk2 : 2 ≤ k := by
    have h1 : (2 : ℝ) < k := lt_of_le_of_lt (by have := le_max_right M 1; linarith) hk
    have : (2 : ℕ) < k := by exact_mod_cast h1
    omega
  refine ⟨k, greedyHardInstance k 1 zero_le_one, List.finRange k, ?_, ?_, ?_⟩
  · exact greedyHardInstance_frequency (by omega) 1 zero_le_one
  · rw [greedyHardInstance_optCost_eq 1 zero_le_one]
    have hk_real : (1 + 1 : ℝ) ≤ (k : ℝ) := by
      norm_num
      exact_mod_cast hk2
    rw [min_eq_right hk_real]
    norm_num
  · intro alg halg
    have hcost : alg.algCost (List.finRange k) = k :=
      greedy_algCost_hardInstance zero_lt_one alg halg
    have hk_real : (1 + 1 : ℝ) ≤ (k : ℝ) := by
      norm_num
      exact_mod_cast hk2
    have hopt : (greedyHardInstance k 1 zero_le_one).optCost (List.finRange k) = 2 := by
      rw [greedyHardInstance_optCost_eq 1 zero_le_one, min_eq_right hk_real]
      norm_num
    have hM : M * 2 < (k : ℝ) := by
      have := le_max_left M 1
      linarith
    have hmul : M * (greedyHardInstance k 1 zero_le_one).optCost (List.finRange k) <
        alg.algCost (List.finRange k) := by
      rw [hcost, hopt]
      exact hM
    refine ⟨hmul, ?_, ?_⟩
    · rw [lt_div_iff₀ (by rw [hopt]; norm_num)]
      exact hmul
    · intro hcomp
      rw [OnlineAlgorithm.isCompetitive_iff] at hcomp
      have hle := hcomp (List.finRange k)
      linarith

end HardInstance

end Papers.arxiv_2409_15094
