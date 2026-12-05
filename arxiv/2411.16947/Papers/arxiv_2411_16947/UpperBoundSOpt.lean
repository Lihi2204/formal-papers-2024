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

public import Papers.arxiv_2411_16947.UpperBoundSBal

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic benchmark analysis (`Greedy`, Lemmas 5–7) (`arXiv:2411.16947`, §2.2)

This module formalizes the `Greedy` analysis in Section 2.2 of Susanne Albers and Sebastian
Schubert, *Online $b$-Matching with Stochastic Rewards* (`arXiv:2411.16947`):

* `greedyAlg` and `greedyGraph n m K p`: the offline `Greedy` algorithm on $G_n^1$ with only the
  last `m` servers present, both for finite `(K, p)` (`greedyExpectedFin`) and in the vanishing
  probability Poisson limit (`greedyExpectedPois`, $\mathbb{E}[T_{n, m}]$).
* **Lemma 5 (`lem:Trec`, Eqs. `equ:Trec1` and `equ:Trec2`)**: exact finite-$(K, p)$ recurrence
  `greedyExpectedFin_succ`, Poisson limit convergence `tendsto_greedyExpectedFin`, and the
  Poisson-limit recurrences `lemma_Trec_lt` and `lemma_Trec_eq`.
* **Lemma 6 (`lem:Tsolved`)**: closed-form formula
  `E[T_{n, m}] = m - ∑_{k=0}^{m-1} (n - k)^{m - k - 1} / ((m - k - 1)! * e^{n - k})`.
* **Lemma 7 (`lem:Gre`)**: `E[Gre(G_n^1)] / n = 1 - (1 / n) ∑_{k=1}^n k^{k-1} / ((k-1)! e^k) → 1`.

Theorem 1 and Corollary 1 are derived from these bounds in `UpperBoundMain.lean`.
-/

open scoped ENNReal BigOperators Topology
open Filter

public section

namespace Papers.arxiv_2411_16947

/-! ### `Greedy` on $G_n^1$ with the last `m` servers present -/

/-- `Greedy` on `Fin n` (`arXiv:2411.16947`, §2.2): assigns each arriving request to the server
with the smallest index among all neighbors with remaining capacity. -/
@[expose] def greedyAlg (n : ℕ) : DetOnlineAlg (Fin n) where
  choose cap _ hist curN _ :=
    let avail := curN.filter fun s ↦ matchesOfEnrichedHist hist s < cap s
    (avail.sort (· ≤ ·)).head?

/-- The unit-capacity graph $G_n^1(K, p)$ restricted to the last `m` servers
`{s : Fin n | n - m ≤ s}` (`arXiv:2411.16947`, §2.2). -/
@[expose] def greedyGraph (n m K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    BMatchingInstance (Fin n) (n * K) :=
  BMatchingInstance.unweightedUniform 1
    (fun r ↦ Finset.univ.filter fun j : Fin n ↦ max (r.1 / K) (n - m) ≤ j.1)
    (fun _ _ ↦ p)
    (fun _ _ ↦ hp)

theorem greedyGraph_self (n K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    greedyGraph n n K p hp = upperGraph n 1 K p hp := by
  ext s r <;> simp [greedyGraph]

/-- Exact finite-$(K, p)$ expected number of matches of `Greedy` on $G_n^1(K, p)$ with only the
last `m` servers present. -/
@[expose] noncomputable def greedyExpectedFin (n m K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) : ℝ :=
  (greedyAlg n).expectedReward (greedyGraph n m K p hp)

theorem greedyExpectedFin_self (n K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    greedyExpectedFin n n K p hp = (greedyAlg n).expectedReward (upperGraph n 1 K p hp) := by
  unfold greedyExpectedFin
  rw [greedyGraph_self]

/-- Vanishing-probability Poisson limit `E[T_{n, m}]` of `Greedy` on $G_n^1$ with the last `m`
servers present (`arXiv:2411.16947`, §2.2). -/
@[expose] noncomputable def greedyExpectedPois : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, m =>
    (∑ k ∈ Finset.range m, poisProb 1 k * ((k : ℝ) + greedyExpectedPois n (min n (m - k)))) +
      (1 - ∑ k ∈ Finset.range m, poisProb 1 k) * (m : ℝ)

theorem greedyExpectedFin_zero (m K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    greedyExpectedFin 0 m K p hp = 0 := by
  unfold greedyExpectedFin
  rw [DetOnlineAlg.expectedReward_eq_toOffline, DetOfflineAlg.expectedReward_eq_pmfExpect]
  simp_rw [DetOfflineAlg.totalReward_eq_sum]
  simp [pmfExpect_zero]

theorem greedyExpectedFin_m_zero (n K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    greedyExpectedFin n 0 K p hp = 0 := by
  unfold greedyExpectedFin
  rw [DetOnlineAlg.expectedReward_eq_toOffline, DetOfflineAlg.expectedReward_eq_pmfExpect]
  rw [← pmfExpect_zero (greedyGraph n 0 K p hp).edgePMF]
  refine pmfExpect_congr fun Z ↦ ?_
  rw [DetOfflineAlg.totalReward_eq_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hzero : ((greedyAlg n).toOffline (greedyGraph n 0 K p hp)).matchCount
      (greedyGraph n 0 K p hp) Z s = 0 := by
    rw [DetOfflineAlg.matchCount_eq_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hc
    · exfalso
      have hmem := ((greedyAlg n).toOffline (greedyGraph n 0 K p hp)).assignmentAt_mem_neighbors
        (greedyGraph n 0 K p hp) Z hc.1
      simp only [greedyGraph, BMatchingInstance.unweightedUniform_neighbors, Nat.sub_zero,
        Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff] at hmem
      omega
    · rfl
  simp [hzero]

private theorem greedyAlg_isOpportunistic (n m K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    IsOpportunistic ((greedyAlg n).toOffline (greedyGraph n m K p hp))
      (greedyGraph n m K p hp) := by
  rw [isOpportunistic_iff]
  intro r hist ⟨s, hsN, hslt⟩
  set G := greedyGraph n m K p hp
  set avail := (G.neighbors r).filter fun u ↦
    matchesOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u < G.cap u
  have hs_avail : s ∈ avail := by
    refine Finset.mem_filter.mpr ⟨hsN, ?_⟩
    rw [matchesOfEnrichedHist_enrichHist]
    exact hslt
  have hne : avail.sort (· ≤ ·) ≠ [] := by
    intro hnil
    have hmem : s ∈ avail.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hs_avail
    rw [hnil] at hmem
    simp at hmem
  cases hhead : (avail.sort (· ≤ ·)).head? with
  | none =>
    exact absurd (List.head?_eq_none_iff.mp hhead) hne
  | some s₀ =>
    have hs₀_mem : s₀ ∈ avail :=
      (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_head? hhead)
    have hs₀_spec := Finset.mem_filter.mp hs₀_mem
    have hs₀_lt : matchesOfHist hist s₀ < G.cap s₀ := by
      rw [← matchesOfEnrichedHist_enrichHist G hist s₀]
      exact hs₀_spec.2
    refine ⟨s₀, ?_⟩
    dsimp only [avail] at hhead
    rw [DetOnlineAlg.toOffline_choose]
    simp only [greedyAlg, hhead]
    exact admissibleStep_some_of_mem hs₀_spec.1 hs₀_lt

private theorem head?_sort_eq_some_iff {n : ℕ} {avail : Finset (Fin n)} {s₀ : Fin n} :
    (avail.sort (· ≤ ·)).head? = some s₀ ↔ s₀ ∈ avail ∧ ∀ s ∈ avail, s₀ ≤ s := by
  constructor
  · intro h
    have hmem : s₀ ∈ avail.sort (· ≤ ·) := List.mem_of_head? h
    refine ⟨(Finset.mem_sort (· ≤ ·)).mp hmem, fun s hs ↦ ?_⟩
    have hsorted := Finset.pairwise_sort avail (· ≤ ·)
    cases hlist : avail.sort (· ≤ ·) with
    | nil => simp [hlist] at h
    | cons hd tl =>
      simp only [hlist, List.head?_cons, Option.some.injEq] at h
      subst h
      have hs' : s ∈ hd :: tl := hlist ▸ (Finset.mem_sort (· ≤ ·)).mpr hs
      rcases List.mem_cons.mp hs' with rfl | htl
      · exact le_rfl
      · exact (List.pairwise_cons.mp (hlist ▸ hsorted)).1 s htl
  · rintro ⟨hmem, hmin⟩
    have hsorted := Finset.pairwise_sort avail (· ≤ ·)
    cases hlist : avail.sort (· ≤ ·) with
    | nil =>
      have := (Finset.mem_sort (· ≤ ·)).mpr hmem
      simp [hlist] at this
    | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq]
      have hhd_mem : hd ∈ avail :=
        (Finset.mem_sort (· ≤ ·)).mp (hlist ▸ List.mem_cons_self)
      have h1 : s₀ ≤ hd := hmin hd hhd_mem
      have h2 : hd ≤ s₀ := by
        have hs₀' : s₀ ∈ hd :: tl := hlist ▸ (Finset.mem_sort (· ≤ ·)).mpr hmem
        rcases List.mem_cons.mp hs₀' with rfl | htl
        · exact le_rfl
        · exact (List.pairwise_cons.mp (hlist ▸ hsorted)).1 s₀ htl
      exact le_antisymm h2 h1

/-- Exact finite-$(K, p)$ recurrence for `Greedy` on $G_{n+1}^1(K, p)$ with the last `m ≤ n + 1`
servers present (finite-`p` analogue of **Lemma 5 (`lem:Trec`)**). -/
theorem greedyExpectedFin_succ (n m K : ℕ) (hm : m ≤ n + 1) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    greedyExpectedFin (n + 1) m K p hp =
      (∑ k ∈ Finset.range m,
          binomProb K p k * ((k : ℝ) + greedyExpectedFin n (min n (m - k)) K p hp)) +
        (1 - ∑ k ∈ Finset.range m, binomProb K p k) * (m : ℝ) := by
  by_cases hK0 : K = 0
  · subst hK0
    have h0 : greedyExpectedFin (n + 1) m 0 p hp = 0 := by
      unfold greedyExpectedFin
      rw [DetOnlineAlg.expectedReward_eq_toOffline, DetOfflineAlg.expectedReward_eq_pmfExpect]
      rw [← pmfExpect_zero (greedyGraph (n + 1) m 0 p hp).edgePMF]
      refine pmfExpect_congr fun Z ↦ ?_
      rw [DetOfflineAlg.totalReward_eq_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hc : ((greedyAlg (n + 1)).toOffline (greedyGraph (n + 1) m 0 p hp)).matchCount
          (greedyGraph (n + 1) m 0 p hp) Z s = 0 := by
        rw [DetOfflineAlg.matchCount_eq_sum]
        simp
      simp [hc]
    have h0' (m' : ℕ) : greedyExpectedFin n m' 0 p hp = 0 := by
      unfold greedyExpectedFin
      rw [DetOnlineAlg.expectedReward_eq_toOffline, DetOfflineAlg.expectedReward_eq_pmfExpect]
      rw [← pmfExpect_zero (greedyGraph n m' 0 p hp).edgePMF]
      refine pmfExpect_congr fun Z ↦ ?_
      rw [DetOfflineAlg.totalReward_eq_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hc : ((greedyAlg n).toOffline (greedyGraph n m' 0 p hp)).matchCount
          (greedyGraph n m' 0 p hp) Z s = 0 := by
        rw [DetOfflineAlg.matchCount_eq_sum]
        simp
      simp [hc]
    rw [h0]
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [binomProb_zero_left, h0']
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
    let G := greedyGraph (n + 1) m K p hp
    let A := (greedyAlg (n + 1)).toOffline G
    let Active : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ n + 1 - m ≤ j.1
    have hlen_eq : K + n * K = (n + 1) * K := by ring
    have hK_le : K ≤ (n + 1) * K := by nlinarith
    -- Step 1: Analyze round 0 (`0 .. K - 1`). Invariant: after `t ≤ K` steps, matched servers
    -- are precisely the prefix `{n + 1 - m, ..., n + 1 - m + k - 1}` of `Active`.
    have hround0_inv (t : ℕ) (ht : t ≤ K) :
        ∀ h ∈ (A.runHistoryDist G t (le_trans ht hK_le)).support,
          let k := ∑ s ∈ Active, matchesOfHist h s
          k ≤ m ∧
          ∀ j : Fin (n + 1), matchesOfHist h j =
            if n + 1 - m ≤ j.1 ∧ j.1 < n + 1 - m + k then 1 else 0 := by
      induction t with
      | zero =>
        intro h hh
        simp only [DetOfflineAlg.runHistoryDist_zero, PMF.support_pure, Set.mem_singleton_iff] at hh
        subst hh
        refine ⟨by simp, fun j ↦ ?_⟩
        simp only [matchesOfHist_nil, Finset.sum_const_zero, add_zero]
        split_ifs with hc
        · omega
        · rfl
      | succ t ih =>
        intro h' hh'
        simp only [DetOfflineAlg.runHistoryDist_succ, PMF.mem_support_bind_iff] at hh'
        rcases hh' with ⟨h, hh, hstep⟩
        obtain ⟨hk_le, hj_eq⟩ := ih (Nat.le_of_succ_le ht) h hh
        set k := ∑ s ∈ Active, matchesOfHist h s
        let r : Fin ((n + 1) * K) := ⟨t, lt_of_lt_of_le ht hK_le⟩
        change h' ∈ (A.stepPMF G r h).support at hstep
        have hr_div : r.1 / K = 0 := Nat.div_eq_of_lt ht
        have hrN : G.neighbors r = Active := by
          ext j
          simp [G, greedyGraph, Active, hr_div]
        rw [A.stepPMF_eq_match] at hstep
        by_cases hkm : k < m
        · let s₀ : Fin (n + 1) := ⟨n + 1 - m + k, by omega⟩
          have hs₀_avail :
              (G.neighbors r).filter (fun u ↦
                matchesOfEnrichedHist (DetOnlineAlg.enrichHist G h) u < G.cap u) =
              Finset.univ.filter (fun u : Fin (n + 1) ↦ n + 1 - m + k ≤ u.1) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              matchesOfEnrichedHist_enrichHist, hj_eq, G, greedyGraph,
              BMatchingInstance.unweightedUniform_neighbors,
              BMatchingInstance.unweightedUniform_cap, hr_div, max_le_iff, Nat.zero_le, true_and]
            split_ifs with hc
            · omega
            · constructor <;> intro hu <;> omega
          have hchoose : A.choose r h = some s₀ := by
            simp only [A, DetOnlineAlg.toOffline_choose, greedyAlg, hs₀_avail]
            rw [head?_sort_eq_some_iff]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, fun s hs ↦ ?_⟩
            exact (Finset.mem_filter.mp hs).2
          have hadm : admissibleStep G.cap (G.neighbors r) (matchesOfHist h) (A.choose r h) =
              some s₀ := by
            rw [hchoose]
            have hmem : s₀ ∈ G.neighbors r := by
              rw [hrN]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s₀]⟩
            have hlt : matchesOfHist h s₀ < G.cap s₀ := by
              rw [hj_eq s₀]
              simp [s₀, G, greedyGraph]
            exact admissibleStep_some_of_mem hmem hlt
          simp only [hadm, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨ok, _, rfl⟩
          have hupd (j : Fin (n + 1)) :
              matchesOfHist (h ++ [(some s₀, ok)]) j =
                matchesOfHist h j + (if s₀ = j ∧ ok = true then 1 else 0) := by
            rw [matchesOfHist_append, matchesOfHist_singleton]
            simp
          have hsum_upd : ∑ s ∈ Active, matchesOfHist (h ++ [(some s₀, ok)]) s =
              k + (if ok then 1 else 0) := by
            simp_rw [hupd, Finset.sum_add_distrib]
            congr 1
            cases ok
            · simp
            · simp only [and_true, ↓reduceIte]
              rw [Finset.sum_ite_eq Active s₀]
              have : s₀ ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s₀]⟩
              simp [this]
          refine ⟨?_, fun j ↦ ?_⟩
          · rw [hsum_upd]
            cases ok
            · simpa using hk_le
            · simp only [↓reduceIte]; omega
          rw [hsum_upd, hupd j, hj_eq j]
          cases ok
          · simp
          · by_cases hjeq : s₀ = j
            · subst hjeq
              simp [s₀]
            · have hjval : j.1 ≠ n + 1 - m + k := fun h ↦ hjeq (Fin.ext h.symm)
              simp only [hjeq, false_and, ↓reduceIte, add_zero]
              by_cases h1 : n + 1 - m ≤ j.1 ∧ j.1 < n + 1 - m + k
              · have h2 : n + 1 - m ≤ j.1 ∧ j.1 < n + 1 - m + (k + 1) := ⟨h1.1, by omega⟩
                simp only [h1, h2]
              · have h2 : ¬ (n + 1 - m ≤ j.1 ∧ j.1 < n + 1 - m + (k + 1)) := by omega
                simp only [h1, h2, ↓reduceIte]
        · have hkeq : k = m := by omega
          have hnone : admissibleStep G.cap (G.neighbors r) (matchesOfHist h) (A.choose r h) =
              none := by
            cases hch : A.choose r h with
            | none => rfl
            | some u =>
              simp only [admissibleStep_some, hrN]
              split_ifs with hc
              · exfalso
                have hu1 : n + 1 - m ≤ u.1 := (Finset.mem_filter.mp hc.1).2
                have hu2 : u.1 < n + 1 - m + k := by omega
                have hmu := hj_eq u
                simp only [hu1, hu2, and_self, ↓reduceIte] at hmu
                have : G.cap u = 1 := rfl
                omega
              · rfl
          simp only [hnone, PMF.mem_support_pure_iff] at hstep
          subst hstep
          have hupd (j : Fin (n + 1)) : matchesOfHist (h ++ [(none, false)]) j =
              matchesOfHist h j := by
            simp [matchesOfHist_append, matchesOfHist_singleton]
          refine ⟨by simp only [hupd]; exact hk_le, fun j ↦ ?_⟩
          simp only [hupd]
          exact hj_eq j
    -- Step 2: For any round-0 history `h₀` with `k` matches in `Active`, running rounds `1 .. n`
    -- via `runSegmentDist A G K h₀ (n * K)` gives `k + greedyExpectedFin n (min n (m - k))`.
    have hrem_expect (h₀ : List (Option (Fin (n + 1)) × Bool))
        (hh₀ : h₀ ∈ (A.runHistoryDist G K hK_le).support) :
        let k := ∑ s ∈ Active, matchesOfHist h₀ s
        ∑' h : List (Option (Fin (n + 1)) × Bool),
          (runSegmentDist A G K h₀ (n * K) (by omega) h).toReal *
            (∑ s : Fin (n + 1), (matchesOfHist h s : ℝ)) =
          (k : ℝ) + greedyExpectedFin n (min n (m - k)) K p hp := by
      obtain ⟨hk_le, hj_eq⟩ := hround0_inv K le_rfl h₀ hh₀
      set k := ∑ s ∈ Active, matchesOfHist h₀ s
      set m' := min n (m - k)
      let G' := greedyGraph n m' K p hp
      let A' := (greedyAlg n).toOffline G'
      -- Map a history `h'` on `Fin n` to the concatenated history `h₀ ++ shift h'` on `Fin (n+1)`.
      let liftOpt : Option (Fin n) → Option (Fin (n + 1)) := Option.map Fin.succ
      let liftHist : List (Option (Fin n) × Bool) → List (Option (Fin (n + 1)) × Bool) :=
        fun h' ↦ h₀ ++ h'.map fun x ↦ (liftOpt x.1, x.2)
      have hlift_matches (h' : List (Option (Fin n) × Bool)) (j : Fin (n + 1)) :
          matchesOfHist (liftHist h') j =
            matchesOfHist h₀ j +
              match j with
              | ⟨0, _⟩ => 0
              | ⟨i + 1, hi⟩ => matchesOfHist h' ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := by
        simp only [liftHist, matchesOfHist_append]
        congr 1
        induction h' with
        | nil =>
          cases j with | mk v hv => cases v <;> simp
        | cons hd tl ih =>
          rcases hd with ⟨c, ok⟩
          have hcons1 (x : Option (Fin (n + 1)) × Bool) (l : List (Option (Fin (n + 1)) × Bool))
              (a : Fin (n + 1)) :
              matchesOfHist (x :: l) a = matchesOfHist [x] a + matchesOfHist l a := by
            simpa using matchesOfHist_append [x] l a
          have hcons2 (x : Option (Fin n) × Bool) (l : List (Option (Fin n) × Bool)) (a : Fin n) :
              matchesOfHist (x :: l) a = matchesOfHist [x] a + matchesOfHist l a := by
            simpa using matchesOfHist_append [x] l a
          simp only [List.map_cons]
          rw [hcons1, ih]
          cases j with
          | mk v hv =>
            cases v with
            | zero =>
              cases c with
              | none => simp [liftOpt, matchesOfHist_singleton]
              | some u =>
                simp [liftOpt, matchesOfHist_singleton]
            | succ i =>
              dsimp only
              rw [hcons2]
              have hadd : matchesOfHist [(liftOpt c, ok)] ⟨i + 1, hv⟩ =
                  matchesOfHist [(c, ok)] ⟨i, Nat.lt_of_succ_lt_succ hv⟩ := by
                cases c with
                | none => simp [liftOpt, matchesOfHist_singleton]
                | some u =>
                  have heq : Fin.succ u = (⟨i + 1, hv⟩ : Fin (n + 1)) ↔
                      u = ⟨i, Nat.lt_of_succ_lt_succ hv⟩ := by
                    simp [Fin.ext_iff]
                  simp [liftOpt, matchesOfHist_singleton, heq]
              rw [hadd]
      have hdist_eq : ∀ d (hd : d ≤ n * K),
          (A'.runHistoryDist G' d hd).map liftHist =
            runSegmentDist A G K h₀ d (by omega) := by
        intro d hd
        induction d with
        | zero =>
          simp [liftHist]
        | succ d ih =>
          have hprev := ih (Nat.le_of_succ_le hd)
          let r' : Fin (n * K) := ⟨d, hd⟩
          let r : Fin ((n + 1) * K) := ⟨K + d, by omega⟩
          have hr_div : r.1 / K = r'.1 / K + 1 := Nat.add_div_left d hKpos
          have hstep_comm (h' : List (Option (Fin n) × Bool)) :
              (A'.stepPMF G' r' h').map liftHist = A.stepPMF G r (liftHist h') := by
            -- The available neighbors of `r` in `G` after `liftHist h'` are exactly `Fin.succ` of
            -- the available neighbors of `r'` in `G'` after `h'`.
            have havail :
                ((G.neighbors r).filter fun u ↦
                  matchesOfEnrichedHist (DetOnlineAlg.enrichHist G (liftHist h')) u < G.cap u) =
                ((G'.neighbors r').filter fun u ↦
                  matchesOfEnrichedHist (DetOnlineAlg.enrichHist G' h') u < G'.cap u).map
                    ⟨Fin.succ, Fin.succ_injective n⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
                matchesOfEnrichedHist_enrichHist, G, G', greedyGraph,
                BMatchingInstance.unweightedUniform_neighbors,
                BMatchingInstance.unweightedUniform_cap, Finset.mem_univ, true_and, max_le_iff]
              cases j with
              | mk v hv =>
                cases v with
                | zero =>
                  constructor
                  · intro ⟨h1, _⟩
                    simp only [hr_div] at h1
                    exact False.elim (Nat.not_succ_le_zero _ h1.1)
                  · rintro ⟨u, _, hu⟩; exact absurd hu (Fin.succ_ne_zero u)
                | succ i =>
                  have hlt_i : i < n := Nat.lt_of_succ_lt_succ hv
                  have hm0 := hj_eq ⟨i + 1, hv⟩
                  have hlift_i := hlift_matches h' ⟨i + 1, hv⟩
                  simp only at hlift_i
                  constructor
                  · intro ⟨⟨h1, h2⟩, hlt1⟩
                    simp only [hr_div] at h1 h2
                    refine ⟨⟨i, hlt_i⟩, ⟨⟨by dsimp only; omega, ?_⟩, ?_⟩, rfl⟩
                    · have hbound : n + 1 - m + k ≤ i + 1 := by
                        by_contra hlt_k
                        push Not at hlt_k
                        have h1' : matchesOfHist h₀ ⟨i + 1, hv⟩ = 1 := by
                          rw [hm0]; simp [h2, hlt_k]
                        omega
                      dsimp only [m']
                      omega
                    · omega
                  · rintro ⟨u, ⟨⟨hu1, hu2⟩, hult⟩, heq⟩
                    have hui : u = ⟨i, hlt_i⟩ := by
                      apply Fin.ext
                      have := congrArg Fin.val heq
                      simpa using this
                    subst hui
                    dsimp only at hu1 hu2
                    have hge_k : n + 1 - m + k ≤ i + 1 := by
                      dsimp only [m'] at hu2
                      omega
                    have hzero0 : matchesOfHist h₀ ⟨i + 1, hv⟩ = 0 := by
                      rw [hm0]
                      have : ¬ (i + 1 < n + 1 - m + k) := by omega
                      simp [this]
                    refine ⟨⟨by simp only [hr_div]; omega, by dsimp only; omega⟩, by omega⟩
            have hchoose : A.choose r (liftHist h') = liftOpt (A'.choose r' h') := by
              simp only [A, A', DetOnlineAlg.toOffline_choose, greedyAlg, havail, liftOpt]
              set av' := (G'.neighbors r').filter fun u ↦
                matchesOfEnrichedHist (DetOnlineAlg.enrichHist G' h') u < G'.cap u
              cases hhd : (av'.sort (· ≤ ·)).head? with
              | none =>
                have hempty : av' = ∅ := by
                  have hnil := List.head?_eq_none_iff.mp hhd
                  ext u
                  simp only [Finset.notMem_empty, iff_false]
                  intro hu
                  have := (Finset.mem_sort (· ≤ ·)).mpr hu
                  rw [hnil] at this
                  simp at this
                simp [hempty]
              | some u =>
                obtain ⟨hu_mem, hu_min⟩ := head?_sort_eq_some_iff.mp hhd
                simp only [Option.map_some]
                rw [head?_sort_eq_some_iff]
                refine ⟨Finset.mem_map.mpr ⟨u, hu_mem, rfl⟩, fun s hs ↦ ?_⟩
                rcases Finset.mem_map.mp hs with ⟨v, hv, rfl⟩
                exact Fin.succ_le_succ_iff.mpr (hu_min v hv)
            have hadm_eq :
                admissibleStep G.cap (G.neighbors r) (matchesOfHist (liftHist h'))
                    (A.choose r (liftHist h')) =
                liftOpt (admissibleStep G'.cap (G'.neighbors r') (matchesOfHist h')
                  (A'.choose r' h')) := by
              rw [hchoose]
              cases hch' : A'.choose r' h' with
              | none => simp [liftOpt]
              | some u =>
                have hu_av' : u ∈ (G'.neighbors r').filter fun v ↦
                    matchesOfEnrichedHist (DetOnlineAlg.enrichHist G' h') v < G'.cap v := by
                  have hspec : (((G'.neighbors r').filter fun v ↦
                      matchesOfEnrichedHist (DetOnlineAlg.enrichHist G' h') v < G'.cap v).sort
                        (· ≤ ·)).head? = some u := hch'
                  exact (head?_sort_eq_some_iff.mp hspec).1
                have hu_av : Fin.succ u ∈ (G.neighbors r).filter fun v ↦
                    matchesOfEnrichedHist (DetOnlineAlg.enrichHist G (liftHist h')) v <
                      G.cap v := by
                  rw [havail]
                  exact Finset.mem_map.mpr ⟨u, hu_av', rfl⟩
                have h1 := Finset.mem_filter.mp hu_av'
                have h2 := Finset.mem_filter.mp hu_av
                rw [matchesOfEnrichedHist_enrichHist] at h1 h2
                simp [liftOpt, admissibleStep_some, h1.1, h1.2, h2.1, h2.2]
            rw [A'.stepPMF_eq_match, A.stepPMF_eq_match, hadm_eq]
            cases admissibleStep G'.cap (G'.neighbors r') (matchesOfHist h') (A'.choose r' h') with
            | none =>
              simp [liftOpt, liftHist]
            | some u =>
              simp only [liftOpt, Option.map_some, G, G', greedyGraph,
                BMatchingInstance.unweightedUniform_prob, PMF.map_comp]
              congr 1
              ext ok
              simp [liftHist, liftOpt]
          simp only [DetOfflineAlg.runHistoryDist_succ, runSegmentDist_succ, PMF.map_bind, ← hprev,
            PMF.bind_map]
          ext x
          simp only [PMF.bind_apply]
          refine tsum_congr fun h' ↦ ?_
          rw [hstep_comm h']
          rfl
      have hsum_lift (h' : List (Option (Fin n) × Bool)) :
          ∑ s : Fin (n + 1), (matchesOfHist (liftHist h') s : ℝ) =
            (k : ℝ) + ∑ s : Fin n, (matchesOfHist h' s : ℝ) := by
        have htot0 : ∑ s : Fin (n + 1), matchesOfHist h₀ s = k := by
          have hsub : ∑ s ∈ Active, matchesOfHist h₀ s = ∑ s : Fin (n + 1), matchesOfHist h₀ s := by
            refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
            have hs_lt : s.1 < n + 1 - m := by
              simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs
              exact hs
            rw [hj_eq s]
            have hneg : ¬ (n + 1 - m ≤ s.1 ∧ s.1 < n + 1 - m + k) := by omega
            simp only [hneg, ↓reduceIte]
          exact hsub.symm
        have hnat : ∑ s : Fin (n + 1), matchesOfHist (liftHist h') s =
            k + ∑ s : Fin n, matchesOfHist h' s := by
          simp_rw [hlift_matches]
          rw [Finset.sum_add_distrib, htot0, Fin.sum_univ_succ]
          have h0 : (match (0 : Fin (n + 1)) with
              | ⟨0, _⟩ => 0
              | ⟨i + 1, hi⟩ => matchesOfHist h' ⟨i, Nat.lt_of_succ_lt_succ hi⟩) = 0 := rfl
          have hs (i : Fin n) : (match i.succ with
              | ⟨0, _⟩ => 0
              | ⟨j + 1, hj⟩ => matchesOfHist h' ⟨j, Nat.lt_of_succ_lt_succ hj⟩) =
              matchesOfHist h' i := rfl
          simp only [h0, hs, zero_add]
        exact_mod_cast hnat
      rw [← hdist_eq (n * K) le_rfl]
      have hfin' : (A'.runHistoryDist G' (n * K) le_rfl).support.Finite := by
        rw [← A'.edgePMF_map_runHistoryUpTo G' (n * K) le_rfl, PMF.support_map]
        exact Set.toFinite _
      rw [tsum_map_toReal_mul hfin' liftHist (fun h ↦ ∑ s : Fin (n + 1), (matchesOfHist h s : ℝ))]
      simp_rw [hsum_lift, mul_add]
      have htsum_one : ∑' h', (A'.runHistoryDist G' (n * K) le_rfl h').toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), (A'.runHistoryDist G' (n * K)
          le_rfl).tsum_coe, ENNReal.toReal_one]
      have hsumm1 :
          Summable fun h' ↦ (A'.runHistoryDist G' (n * K) le_rfl h').toReal * (k : ℝ) := by
        have hne : ∑' h', A'.runHistoryDist G' (n * K) le_rfl h' ≠ ⊤ := by
          rw [(A'.runHistoryDist G' (n * K) le_rfl).tsum_coe]
          exact ENNReal.one_ne_top
        exact (ENNReal.summable_toReal hne).mul_right (k : ℝ)
      have hsumm2 : Summable fun h' ↦ (A'.runHistoryDist G' (n * K) le_rfl h').toReal *
          ∑ s : Fin n, (matchesOfHist h' s : ℝ) := by
        refine summable_of_ne_finset_zero (s := hfin'.toFinset) fun h' hh' ↦ ?_
        have h0 : A'.runHistoryDist G' (n * K) le_rfl h' = 0 := by
          by_contra hne
          exact hh' (hfin'.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
        simp [h0]
      rw [Summable.tsum_add hsumm1 hsumm2, tsum_mul_right, htsum_one, one_mul]
      congr 1
      unfold greedyExpectedFin
      rw [DetOnlineAlg.expectedReward_eq_toOffline, A'.expectedReward_eq_tsum_runHistoryDist G']
      refine tsum_congr fun h' ↦ ?_
      simp [G', greedyGraph]
    -- Step 3: Combine round 0 with rounds `1 .. n` via `runHistoryDist_add` and Lemma 2!
    have hfull : greedyExpectedFin (n + 1) m K p hp =
        ∑' h₀ : List (Option (Fin (n + 1)) × Bool),
          (A.runHistoryDist G K hK_le h₀).toReal *
            ∑' h : List (Option (Fin (n + 1)) × Bool),
              (runSegmentDist A G K h₀ (n * K) (by omega) h).toReal *
                (∑ s : Fin (n + 1), (matchesOfHist h s : ℝ)) := by
      unfold greedyExpectedFin
      rw [DetOnlineAlg.expectedReward_eq_toOffline, A.expectedReward_eq_tsum_runHistoryDist G]
      have hrew : A.runHistoryDist G ((n + 1) * K) le_rfl =
          (A.runHistoryDist G K hK_le).bind fun h₀ ↦
            runSegmentDist A G K h₀ (n * K) (by omega) := by
        have h1 := runHistoryDist_add A G K (n * K) (by omega)
        have hcast : K + n * K = (n + 1) * K := by ring
        convert h1 using 1
        · congr 1
          exact hcast.symm
      have hwt1 (h : List (Option (Fin (n + 1)) × Bool)) :
          ∑ s : Fin (n + 1), G.weight s * (matchesOfHist h s : ℝ) =
            ∑ s : Fin (n + 1), (matchesOfHist h s : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp [G, greedyGraph]
      simp_rw [hwt1]
      rw [hrew]
      have hfin0 : (A.runHistoryDist G K hK_le).support.Finite := by
        rw [← A.edgePMF_map_runHistoryUpTo G K hK_le, PMF.support_map]
        exact Set.toFinite _
      have hfin_seg (h₀ : List (Option (Fin (n + 1)) × Bool)) :
          (runSegmentDist A G K h₀ (n * K) (by omega)).support.Finite := by
        have haux : ∀ d (hd : K + d ≤ (n + 1) * K),
            (runSegmentDist A G K h₀ d hd).support.Finite := by
          intro d hd
          induction d with
          | zero => simp
          | succ d ihd =>
            simp only [runSegmentDist_succ, PMF.support_bind]
            refine Set.Finite.biUnion (ihd (by omega)) fun h _ ↦ ?_
            rw [A.stepPMF_eq_match]
            cases admissibleStep G.cap (G.neighbors ⟨K + d, hd⟩) (matchesOfHist h)
                (A.choose ⟨K + d, hd⟩ h) with
            | none => simp
            | some _ => rw [PMF.support_map]; exact Set.toFinite _
        exact haux (n * K) (by omega)
      let s0 := hfin0.toFinset
      let sAll : Finset (List (Option (Fin (n + 1)) × Bool)) :=
        s0.biUnion fun h₀ ↦ (hfin_seg h₀).toFinset
      let score : List (Option (Fin (n + 1)) × Bool) → ℝ :=
        fun h ↦ ∑ s : Fin (n + 1), (matchesOfHist h s : ℝ)
      have hLHS : ∑' h, (((A.runHistoryDist G K hK_le).bind fun h₀ ↦
            runSegmentDist A G K h₀ (n * K) (by omega)) h).toReal * score h =
          ∑ h ∈ sAll, (((A.runHistoryDist G K hK_le).bind fun h₀ ↦
            runSegmentDist A G K h₀ (n * K) (by omega)) h).toReal * score h := by
        refine tsum_eq_sum fun h hh ↦ ?_
        have h0 : ((A.runHistoryDist G K hK_le).bind fun h₀ ↦
            runSegmentDist A G K h₀ (n * K) (by omega)) h = 0 := by
          by_contra hne
          have hmem := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
          rcases hmem with ⟨h₀, hh₀, hh1⟩
          exact hh (Finset.mem_biUnion.mpr ⟨h₀, hfin0.mem_toFinset.mpr hh₀,
            (hfin_seg h₀).mem_toFinset.mpr hh1⟩)
        simp [h0]
      have hRHS : ∑' h₀, (A.runHistoryDist G K hK_le h₀).toReal *
            ∑' h, (runSegmentDist A G K h₀ (n * K) (by omega) h).toReal * score h =
          ∑ h₀ ∈ s0, (A.runHistoryDist G K hK_le h₀).toReal *
            ∑ h ∈ sAll, (runSegmentDist A G K h₀ (n * K) (by omega) h).toReal * score h := by
        rw [tsum_eq_sum (s := s0) (fun h₀ hh₀ ↦ by
          have h0 : A.runHistoryDist G K hK_le h₀ = 0 := by
            by_contra hne
            exact hh₀ (hfin0.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
          simp [h0])]
        refine Finset.sum_congr rfl fun h₀ hh₀ ↦ ?_
        congr 1
        refine tsum_eq_sum fun h hh ↦ ?_
        have h0 : runSegmentDist A G K h₀ (n * K) (by omega) h = 0 := by
          by_contra hne
          exact hh (Finset.mem_biUnion.mpr ⟨h₀, hh₀,
            (hfin_seg h₀).mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne)⟩)
        simp [h0]
      rw [hLHS, hRHS]
      have hbind_apply (h : List (Option (Fin (n + 1)) × Bool)) :
          (((A.runHistoryDist G K hK_le).bind fun h₀ ↦
              runSegmentDist A G K h₀ (n * K) (by omega)) h).toReal =
          ∑ h₀ ∈ s0, (A.runHistoryDist G K hK_le h₀).toReal *
            (runSegmentDist A G K h₀ (n * K) (by omega) h).toReal := by
        rw [PMF.bind_apply, tsum_eq_sum (s := s0) (fun h₀ hh₀ ↦ by
          have h0 : A.runHistoryDist G K hK_le h₀ = 0 := by
            by_contra hne
            exact hh₀ (hfin0.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
          simp [h0]),
          ENNReal.toReal_sum (fun h₀ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        exact Finset.sum_congr rfl fun h₀ _ ↦ ENNReal.toReal_mul
      simp_rw [hbind_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₀ _ ↦ Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hfull]
    have hcongr : ∑' h₀ : List (Option (Fin (n + 1)) × Bool),
          (A.runHistoryDist G K hK_le h₀).toReal *
            ∑' h : List (Option (Fin (n + 1)) × Bool),
              (runSegmentDist A G K h₀ (n * K) (by omega) h).toReal *
                (∑ s : Fin (n + 1), (matchesOfHist h s : ℝ)) =
        ∑' h₀ : List (Option (Fin (n + 1)) × Bool),
          (A.runHistoryDist G K hK_le h₀).toReal *
            (((∑ s ∈ Active, matchesOfHist h₀ s : ℕ) : ℝ) +
              greedyExpectedFin n (min n (m - ∑ s ∈ Active, matchesOfHist h₀ s)) K p hp) := by
      refine tsum_congr fun h₀ ↦ ?_
      by_cases hh₀ : A.runHistoryDist G K hK_le h₀ = 0
      · simp [hh₀]
      · rw [hrem_expect h₀ ((PMF.mem_support_iff _ _).mpr hh₀)]
    rw [hcongr]
    let g : List (Option (Fin (n + 1)) × Bool) → ℕ := fun h₀ ↦ ∑ s ∈ Active, matchesOfHist h₀ s
    have hfin0 : (A.runHistoryDist G K hK_le).support.Finite := by
      rw [← A.edgePMF_map_runHistoryUpTo G K hK_le, PMF.support_map]
      exact Set.toFinite _
    rw [← tsum_map_toReal_mul hfin0 g
      (fun k ↦ (k : ℝ) + greedyExpectedFin n (min n (m - k)) K p hp)]
    -- Apply Lemma 2 (`round_matchCount_dist_exact`) on round 0!
    have hseg_eq : A.runHistoryDist G K hK_le = runSegmentDist A G 0 [] K (by omega) := by
      have h1 := runHistoryDist_add A G 0 K (by omega)
      simpa using h1
    have hcard_Active : Active.card = m := by
      let e : Fin m ≃ { j : Fin (n + 1) // n + 1 - m ≤ j.1 } :=
        { toFun := fun i ↦ ⟨⟨n + 1 - m + i.1, by omega⟩, Nat.le_add_right _ _⟩
          invFun := fun j ↦ ⟨j.1.1 - (n + 1 - m), by omega⟩
          left_inv := fun i ↦ Fin.ext (by simp)
          right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext (by dsimp; omega)) }
      have hset : Active = (Finset.univ : Finset { j : Fin (n + 1) // n + 1 - m ≤ j.1 }).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext j; simp [Active]
      rw [hset, Finset.card_map, Finset.card_univ]
      simpa using Fintype.card_congr e.symm
    have hdist_k (k : ℕ) :
        (((A.runHistoryDist G K hK_le).map g) k).toReal = truncBinomProb K m p k := by
      rw [hseg_eq]
      have h2 := round_matchCount_dist_exact A G (greedyAlg_isOpportunistic (n + 1) m K p hp)
        0 K (by omega) Active p hp
        (fun j hj ↦ by
          ext u
          simp [G, greedyGraph, Active, Nat.div_eq_of_lt hj])
        (fun _ _ _ ↦ rfl) [] (fun _ _ ↦ by simp) m
        (by simp [G, greedyGraph, hcard_Active]) k
      simpa [g] using h2
    rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun k hk ↦ by
      have hgt : m < k := by simp only [Finset.mem_range] at hk; omega
      have h0 : (((A.runHistoryDist G K hK_le).map g) k).toReal = 0 := by
        rw [hdist_k k, truncBinomProb_of_gt p hgt]
      rw [h0, zero_mul])]
    simp_rw [hdist_k]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [truncBinomProb_of_lt p (Finset.mem_range.mp hk)]
    · rw [truncBinomProb_self]
      simp only [Nat.sub_self, min_eq_right (Nat.zero_le n), greedyExpectedFin_m_zero, add_zero]

/-- **Convergence of finite-$(K, p)$ `Greedy` expected matches to the Poisson limit `E[T_{n, m}]`**:
as `q → ∞` with `K = q, p = 1/q`, `greedyExpectedFin n m q (1 / q) → greedyExpectedPois n m`. -/
theorem tendsto_greedyExpectedFin (n m : ℕ) (hm : m ≤ n) :
    Tendsto (fun q : ℕ ↦
        greedyExpectedFin n m (q + 1) ((q + 1 : ℝ)⁻¹)
          ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩)
      atTop (𝓝 (greedyExpectedPois n m)) := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    simp [greedyExpectedFin_zero, greedyExpectedPois]
  | succ n ih =>
    let p : ℕ → ℝ := fun q ↦ (q : ℝ)⁻¹
    have hr : Tendsto (fun q : ℕ ↦ (q : ℝ) * p q) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with q hq
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [p, mul_inv_cancel₀ hqR]
    have hbin (k : ℕ) :
        Tendsto (fun q : ℕ ↦ binomProb (q + 1) ((q + 1 : ℝ)⁻¹) k) atTop (𝓝 (poisProb 1 k)) := by
      have h1 := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k hr
      have hEq : Real.exp (-1 : ℝ) * (1 : ℝ) ^ k / (k.factorial : ℝ) = poisProb 1 k := by
        rw [poisProb_eq, Real.exp_neg]
        field_simp
      rw [hEq] at h1
      exact (h1.comp (tendsto_add_atTop_nat 1)).congr fun q ↦ by simp [binomProb_eq, p]
    have hfun : (fun q : ℕ ↦
        greedyExpectedFin (n + 1) m (q + 1) ((q + 1 : ℝ)⁻¹)
          ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩) =
        fun q : ℕ ↦
          (∑ k ∈ Finset.range m, binomProb (q + 1) ((q + 1 : ℝ)⁻¹) k *
            ((k : ℝ) + greedyExpectedFin n (min n (m - k)) (q + 1) ((q + 1 : ℝ)⁻¹)
              ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by norm_cast; omega)⟩)) +
          (1 - ∑ k ∈ Finset.range m, binomProb (q + 1) ((q + 1 : ℝ)⁻¹) k) * (m : ℝ) := by
      ext q
      exact greedyExpectedFin_succ n m (q + 1) hm _ _
    rw [hfun]
    unfold greedyExpectedPois
    refine Tendsto.add ?_ ?_
    · refine tendsto_finset_sum_real _ fun k _ ↦ ?_
      exact (hbin k).mul (tendsto_const_nhds.add (ih (min n (m - k)) (min_le_left _ _)))
    · exact (tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun k _ ↦ hbin k)).mul_const (m : ℝ)

/-! ### Lemma 5 (`lem:Trec`), Lemma 6 (`lem:Tsolved`), and Lemma 7 (`lem:Gre`) -/

/-- **Lemma 5 (`lem:Trec`, Eq. `equ:Trec1`)**: recurrence for `E[T_{n, m}]` when `m < n`. -/
theorem lemma_Trec_lt {n m : ℕ} (hmn : m < n) :
    greedyExpectedPois n m =
      (∑ k ∈ Finset.range m,
          (1 / ((k.factorial : ℝ) * Real.exp 1)) * ((k : ℝ) + greedyExpectedPois (n - 1) (m - k))) +
        (1 - ∑ k ∈ Finset.range m, 1 / ((k.factorial : ℝ) * Real.exp 1)) * (m : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [greedyExpectedPois, Nat.add_sub_cancel, poisProb_eq, one_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmin : min n (m - k) = m - k := min_eq_right (by omega)
    rw [hmin]

/-- **Lemma 5 (`lem:Trec`, Eq. `equ:Trec2`)**: recurrence for `E[T_{n, n}]` when `1 ≤ n`. -/
theorem lemma_Trec_eq {n : ℕ} (hn : 1 ≤ n) :
    greedyExpectedPois n n =
      (1 / Real.exp 1) * greedyExpectedPois (n - 1) (n - 1) +
        (∑ k ∈ Finset.Ico 1 n,
          (1 / ((k.factorial : ℝ) * Real.exp 1)) * ((k : ℝ) + greedyExpectedPois (n - 1) (n - k))) +
        (1 - ∑ k ∈ Finset.range n, 1 / ((k.factorial : ℝ) * Real.exp 1)) * (n : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [greedyExpectedPois, Nat.add_sub_cancel, poisProb_eq, one_pow]
    have hsplit : ∑ k ∈ Finset.range (n + 1),
          (1 / ((k.factorial : ℝ) * Real.exp 1)) *
            ((k : ℝ) + greedyExpectedPois n (min n (n + 1 - k))) =
        (1 / Real.exp 1) * greedyExpectedPois n n +
          ∑ k ∈ Finset.Ico 1 (n + 1),
            (1 / ((k.factorial : ℝ) * Real.exp 1)) *
              ((k : ℝ) + greedyExpectedPois n (n + 1 - k)) := by
      have h1 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add, Nat.sub_zero,
        min_eq_left (Nat.le_succ n)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hmin : min n (n + 1 - k) = n + 1 - k := min_eq_right (by omega)
      rw [hmin]
    rw [hsplit]

/-- **Lemma 6 (`lem:Tsolved`)**: closed-form solution of the `Greedy` recurrence:
`E[T_{n, m}] = m - ∑_{k=0}^{m-1} (n - k)^{m - k - 1} / ((m - k - 1)! * e^{n - k})` for all
`m ≤ n`. -/
theorem lemma_Tsolved (n m : ℕ) (hm : m ≤ n) :
    greedyExpectedPois n m =
      (m : ℝ) - ∑ k ∈ Finset.range m,
        ((n - k : ℕ) : ℝ) ^ (m - k - 1) /
          (((m - k - 1).factorial : ℝ) * Real.exp ((n - k : ℕ) : ℝ)) := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    simp [greedyExpectedPois]
  | succ n ih =>
    by_cases hlt : m < n + 1
    · rw [lemma_Trec_lt hlt, Nat.add_sub_cancel]
      have hstep1 : (∑ k ∈ Finset.range m,
            (1 / ((k.factorial : ℝ) * Real.exp 1)) * ((k : ℝ) + greedyExpectedPois n (m - k))) +
          (1 - ∑ k ∈ Finset.range m, 1 / ((k.factorial : ℝ) * Real.exp 1)) * (m : ℝ) =
        (m : ℝ) - ∑ k ∈ Finset.range m, (1 / ((k.factorial : ℝ) * Real.exp 1)) *
          ∑ i ∈ Finset.range (m - k),
            ((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
              (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) := by
        have hrew : ∑ k ∈ Finset.range m,
              (1 / ((k.factorial : ℝ) * Real.exp 1)) * ((k : ℝ) + greedyExpectedPois n (m - k)) =
            (∑ k ∈ Finset.range m, (1 / ((k.factorial : ℝ) * Real.exp 1)) * (m : ℝ)) -
              ∑ k ∈ Finset.range m, (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                ∑ i ∈ Finset.range (m - k),
                  ((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                    (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          rw [ih (m - k) (by omega)]
          have hcast : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast Nat.add_sub_of_le hkm.le
          have : (k : ℝ) + (((m - k : ℕ) : ℝ) - ∑ i ∈ Finset.range (m - k),
                ((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                  (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ))) =
              (m : ℝ) - ∑ i ∈ Finset.range (m - k),
                ((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                  (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) := by linarith
          rw [this, mul_sub]
        rw [hrew, sub_mul, one_mul, Finset.sum_mul]
        ring
      rw [hstep1]
      congr 1
      -- Swap double sum and apply the binomial theorem.
      have hswap : ∑ k ∈ Finset.range m, (1 / ((k.factorial : ℝ) * Real.exp 1)) *
            ∑ i ∈ Finset.range (m - k),
              ((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range m,
            (1 / (((m - i - 1).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ))) *
              ∑ k ∈ Finset.range (m - i),
                (((m - i - 1).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (m - i - 1 - k) := by
        have hLHS_ind : ∑ k ∈ Finset.range m, (1 / ((k.factorial : ℝ) * Real.exp 1)) *
              ∑ i ∈ Finset.range (m - k),
                ((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                  (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range m,
              if k + i < m then
                (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                  (((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                    (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)))
              else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS_ind, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hfilter : ∑ k ∈ Finset.range m,
              (if k + i < m then
                (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                  (((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                    (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)))
              else 0) =
            ∑ k ∈ Finset.range (m - i),
              (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                (((n - i : ℕ) : ℝ) ^ (m - k - i - 1) /
                  (((m - k - i - 1).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ))) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hfilter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < m - i := Finset.mem_range.mp hk
        have hkle : k ≤ m - i - 1 := by omega
        have hexp : Real.exp ((n + 1 - i : ℕ) : ℝ) = Real.exp 1 * Real.exp ((n - i : ℕ) : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          have : i ≤ n := by omega
          have hnat : n + 1 - i = 1 + (n - i) := by omega
          rw [hnat, Nat.cast_add, Nat.cast_one]
        have hsub : m - k - i - 1 = m - i - 1 - k := by omega
        have hch : (((m - i - 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) *
            ((m - i - 1 - k).factorial : ℝ) = ((m - i - 1).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
        have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((m - i - 1 - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((m - i - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have he1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero _
        have he2 : Real.exp ((n - i : ℕ) : ℝ) ≠ 0 := Real.exp_ne_zero _
        rw [hexp, hsub]
        field_simp [hf1, hf2, hf3, he1, he2]
        rw [← hch]
        ring
      rw [hswap]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hmi : m - i = (m - i - 1) + 1 := by omega
      have hbinom := add_pow (1 : ℝ) ((n - i : ℕ) : ℝ) (m - i - 1)
      have hadd1 : (1 : ℝ) + ((n - i : ℕ) : ℝ) = ((n + 1 - i : ℕ) : ℝ) := by
        have : i ≤ n := by omega
        have hnat : 1 + (n - i) = n + 1 - i := by omega
        rw [← hnat, Nat.cast_add, Nat.cast_one]
      rw [hadd1] at hbinom
      have hsum_eq : ∑ k ∈ Finset.range (m - i),
            (((m - i - 1).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (m - i - 1 - k) =
          ((n + 1 - i : ℕ) : ℝ) ^ (m - i - 1) := by
        conv_lhs => arg 1; rw [hmi]
        rw [hbinom]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq]
      ring
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      rw [lemma_Trec_eq (Nat.succ_pos n)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have hstep1 :
          (1 / Real.exp 1) * greedyExpectedPois n n +
            (∑ k ∈ Finset.Ico 1 (n + 1),
              (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                ((k : ℝ) + greedyExpectedPois n (n + 1 - k))) +
            (1 - ∑ k ∈ Finset.range (n + 1), 1 / ((k.factorial : ℝ) * Real.exp 1)) *
              ((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) - 1 / Real.exp 1 -
            (∑ k ∈ Finset.range n,
              ((n - k : ℕ) : ℝ) ^ (n - k - 1) /
                (((n - k - 1).factorial : ℝ) * Real.exp ((n + 1 - k : ℕ) : ℝ))) -
            (∑ k ∈ Finset.Ico 1 (n + 1), (1 / ((k.factorial : ℝ) * Real.exp 1)) *
              ∑ i ∈ Finset.range (n + 1 - k),
                ((n - i : ℕ) : ℝ) ^ (n - k - i) /
                  (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ))) := by
        rw [ih n le_rfl]
        have hmid_exp : (1 / Real.exp 1) *
              ∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) ^ (n - k - 1) /
                (((n - k - 1).factorial : ℝ) * Real.exp ((n - k : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) ^ (n - k - 1) /
              (((n - k - 1).factorial : ℝ) * Real.exp ((n + 1 - k : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k < n := Finset.mem_range.mp hk
          have hexp : Real.exp ((n + 1 - k : ℕ) : ℝ) =
              Real.exp 1 * Real.exp ((n - k : ℕ) : ℝ) := by
            rw [← Real.exp_add]; congr 1
            have : n + 1 - k = 1 + (n - k) := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [hexp]
          ring
        have hIco_rew : ∑ k ∈ Finset.Ico 1 (n + 1),
              (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                ((k : ℝ) + greedyExpectedPois n (n + 1 - k)) =
            (∑ k ∈ Finset.Ico 1 (n + 1),
              (1 / ((k.factorial : ℝ) * Real.exp 1)) * ((n + 1 : ℕ) : ℝ)) -
            (∑ k ∈ Finset.Ico 1 (n + 1), (1 / ((k.factorial : ℝ) * Real.exp 1)) *
              ∑ i ∈ Finset.range (n + 1 - k),
                ((n - i : ℕ) : ℝ) ^ (n - k - i) /
                  (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
          rw [ih (n + 1 - k) (by omega)]
          have hcast : (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n + 1)
          have hsub_eq (i : ℕ) : n + 1 - k - i - 1 = n - k - i := by omega
          simp_rw [hsub_eq]
          have : (k : ℝ) + (((n + 1 - k : ℕ) : ℝ) - ∑ i ∈ Finset.range (n + 1 - k),
                ((n - i : ℕ) : ℝ) ^ (n - k - i) /
                  (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ))) =
              ((n + 1 : ℕ) : ℝ) - ∑ i ∈ Finset.range (n + 1 - k),
                ((n - i : ℕ) : ℝ) ^ (n - k - i) /
                  (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) := by linarith
          rw [this, mul_sub]
        have hrange_split : ∑ k ∈ Finset.range (n + 1), 1 / ((k.factorial : ℝ) * Real.exp 1) =
            1 / Real.exp 1 + ∑ k ∈ Finset.Ico 1 (n + 1), 1 / ((k.factorial : ℝ) * Real.exp 1) := by
          have h1 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [h1, Finset.sum_insert (by simp)]
          simp
        rw [hIco_rew, mul_sub, hmid_exp, hrange_split, ← Finset.sum_mul]
        push_cast
        ring
      rw [hstep1]
      -- Combine the two sums over `i ∈ Finset.range n` using the binomial theorem!
      have hswap2 : ∑ k ∈ Finset.Ico 1 (n + 1), (1 / ((k.factorial : ℝ) * Real.exp 1)) *
            ∑ i ∈ Finset.range (n + 1 - k),
              ((n - i : ℕ) : ℝ) ^ (n - k - i) /
                (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range n,
            (1 / (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ))) *
              ∑ k ∈ Finset.Ico 1 (n + 1 - i),
                (((n - i).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i - k) := by
        have hLHS_ind : ∑ k ∈ Finset.Ico 1 (n + 1), (1 / ((k.factorial : ℝ) * Real.exp 1)) *
              ∑ i ∈ Finset.range (n + 1 - k),
                ((n - i : ℕ) : ℝ) ^ (n - k - i) /
                  (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Ico 1 (n + 1), ∑ i ∈ Finset.range n,
              if k + i ≤ n then
                (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                  (((n - i : ℕ) : ℝ) ^ (n - k - i) /
                    (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)))
              else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have ⟨hk1, hkn⟩ := Finset.mem_Ico.mp hk
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hLHS_ind, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        have hfilter : ∑ k ∈ Finset.Ico 1 (n + 1),
              (if k + i ≤ n then
                (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                  (((n - i : ℕ) : ℝ) ^ (n - k - i) /
                    (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ)))
              else 0) =
            ∑ k ∈ Finset.Ico 1 (n + 1 - i),
              (1 / ((k.factorial : ℝ) * Real.exp 1)) *
                (((n - i : ℕ) : ℝ) ^ (n - k - i) /
                  (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ))) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
        rw [hfilter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have ⟨hk1, hklt⟩ := Finset.mem_Ico.mp hk
        have hkle : k ≤ n - i := by omega
        have hexp : Real.exp ((n + 1 - i : ℕ) : ℝ) = Real.exp 1 * Real.exp ((n - i : ℕ) : ℝ) := by
          rw [← Real.exp_add]; congr 1
          have : n + 1 - i = 1 + (n - i) := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        have hsub : n - k - i = n - i - k := by omega
        have hch : (((n - i).choose k : ℕ) : ℝ) * (k.factorial : ℝ) *
            ((n - i - k).factorial : ℝ) = ((n - i).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
        have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((n - i - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have he1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero _
        have he2 : Real.exp ((n - i : ℕ) : ℝ) ≠ 0 := Real.exp_ne_zero _
        rw [hexp, hsub]
        field_simp [hf1, hf2, hf3, he1, he2]
        rw [← hch]
        ring
      have hmid_rew : ∑ i ∈ Finset.range n,
            ((n - i : ℕ) : ℝ) ^ (n - i - 1) /
              (((n - i - 1).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range n,
            (1 / (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ))) *
              (((n - i).choose 0 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        have hni : n - i = (n - i - 1) + 1 := by omega
        have hfact : ((n - i).factorial : ℝ) = ((n - i : ℕ) : ℝ) * ((n - i - 1).factorial : ℝ) := by
          have hnat : (n - i).factorial = (n - i) * (n - i - 1).factorial := by
            conv_lhs => rw [hni, Nat.factorial_succ]
            rw [← hni]
          exact_mod_cast hnat
        have hpow : ((n - i : ℕ) : ℝ) ^ (n - i) =
            ((n - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i - 1) := by
          conv_lhs => arg 2; rw [hni]
          rw [pow_succ']
        have hni_ne : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hf_ne : ((n - i - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have he_ne : Real.exp ((n + 1 - i : ℕ) : ℝ) ≠ 0 := Real.exp_ne_zero _
        rw [hfact, hpow, Nat.choose_zero_right, Nat.cast_one]
        field_simp [hni_ne, hf_ne, he_ne]
      have hcomb : (∑ i ∈ Finset.range n,
            ((n - i : ℕ) : ℝ) ^ (n - i - 1) /
              (((n - i - 1).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ))) +
          (∑ k ∈ Finset.Ico 1 (n + 1), (1 / ((k.factorial : ℝ) * Real.exp 1)) *
            ∑ i ∈ Finset.range (n + 1 - k),
              ((n - i : ℕ) : ℝ) ^ (n - k - i) /
                (((n - k - i).factorial : ℝ) * Real.exp ((n - i : ℕ) : ℝ))) =
          ∑ i ∈ Finset.range n,
            ((n + 1 - i : ℕ) : ℝ) ^ (n - i) /
              (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ)) := by
        rw [hmid_rew, hswap2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        have h0_split : (((n - i).choose 0 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i) +
            ∑ k ∈ Finset.Ico 1 (n + 1 - i),
              (((n - i).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i - k) =
            ∑ k ∈ Finset.range (n - i + 1),
              (((n - i).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i - k) := by
          have hset : Finset.range (n - i + 1) = insert 0 (Finset.Ico 1 (n + 1 - i)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hset, Finset.sum_insert (by simp)]
          simp
        have hbinom := add_pow (1 : ℝ) ((n - i : ℕ) : ℝ) (n - i)
        have hadd1 : (1 : ℝ) + ((n - i : ℕ) : ℝ) = ((n + 1 - i : ℕ) : ℝ) := by
          have hnat : 1 + (n - i) = n + 1 - i := by omega
          rw [← hnat, Nat.cast_add, Nat.cast_one]
        rw [hadd1] at hbinom
        have hsum_pow : ∑ k ∈ Finset.range (n - i + 1),
              (((n - i).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i - k) =
            ((n + 1 - i : ℕ) : ℝ) ^ (n - i) := by
          rw [hbinom]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        calc (1 / (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ))) *
              (((n - i).choose 0 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i) +
            (1 / (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ))) *
              ∑ k ∈ Finset.Ico 1 (n + 1 - i),
                (((n - i).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i - k)
            = (1 / (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ))) *
                ((((n - i).choose 0 : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i) +
                  ∑ k ∈ Finset.Ico 1 (n + 1 - i),
                    (((n - i).choose k : ℕ) : ℝ) * ((n - i : ℕ) : ℝ) ^ (n - i - k)) := by ring
          _ = ((n + 1 - i : ℕ) : ℝ) ^ (n - i) /
                (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ)) := by
              rw [h0_split, hsum_pow]; ring
      have hlast : (∑ k ∈ Finset.range (n + 1),
            ((n + 1 - k : ℕ) : ℝ) ^ (n + 1 - k - 1) /
              (((n + 1 - k - 1).factorial : ℝ) * Real.exp ((n + 1 - k : ℕ) : ℝ))) =
          1 / Real.exp 1 + ∑ i ∈ Finset.range n,
            ((n + 1 - i : ℕ) : ℝ) ^ (n - i) /
              (((n - i).factorial : ℝ) * Real.exp ((n + 1 - i : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ, add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i < n := Finset.mem_range.mp hi
          have hsub : n + 1 - i - 1 = n - i := by omega
          rw [hsub]
      linarith

/-- **Lemma 7 (`lem:Gre`, exact identity)**:
`E[Gre(G_n^1)] / n = 1 - (1 / n) ∑_{k=1}^n k^{k-1} / ((k-1)! e^k)` for all `n ≥ 1`. -/
theorem lemma_Gre_eq {n : ℕ} (hn : 1 ≤ n) :
    greedyExpectedPois n n / (n : ℝ) =
      1 - (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) ^ (k - 1) / (((k - 1).factorial : ℝ) * Real.exp (k : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [lemma_Tsolved n n le_rfl]
  have hrev : ∑ k ∈ Finset.range n,
        ((n - k : ℕ) : ℝ) ^ (n - k - 1) /
          (((n - k - 1).factorial : ℝ) * Real.exp ((n - k : ℕ) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) ^ (k - 1) / (((k - 1).factorial : ℝ) * Real.exp (k : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · have hk' := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have h₁ := Finset.mem_range.mp hk₁
      have h₂ := Finset.mem_range.mp hk₂
      omega
    · have ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hrev]
  field_simp [hn_ne]

/-- **Lemma 7 (`lem:Gre`, asymptotic limit)**:
`E[Gre(G_n^1)] / n → 1` as `n → ∞`, via Stirling's approximation and the Cesàro mean theorem. -/
theorem lemma_Gre_tendsto :
    Tendsto (fun n : ℕ ↦ greedyExpectedPois n n / (n : ℝ)) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun j ↦
    ((j + 1 : ℕ) : ℝ) ^ j / ((j.factorial : ℝ) * Real.exp ((j + 1 : ℕ) : ℝ))
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hupper : Tendsto (fun j : ℕ ↦ 1 / Real.sqrt (2 * Real.pi * ((j + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun j : ℕ ↦ Real.sqrt (2 * Real.pi * ((j + 1 : ℕ) : ℝ)))
          atTop atTop := by
        refine Real.tendsto_sqrt_atTop.comp ?_
        have hnat : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi) hnat
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero (fun j ↦ by unfold u; positivity) (fun j ↦ ?_) hupper
    -- By Stirling's lower bound: `√(2 π (j+1)) * ((j+1)/e)^(j+1) ≤ (j+1)!`.
    have hst := Stirling.le_factorial_stirling (j + 1)
    have hpos1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < Real.sqrt (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) := by positivity
    have hpos3 : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
    have hpos4 : (0 : ℝ) < Real.exp ((j + 1 : ℕ) : ℝ) := Real.exp_pos _
    have hexp_pow : (Real.exp 1) ^ (j + 1) = Real.exp ((j + 1 : ℕ) : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    have hfact_eq : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hu_eq : u j = ((j + 1 : ℕ) : ℝ) ^ (j + 1) /
        (((j + 1).factorial : ℝ) * Real.exp ((j + 1 : ℕ) : ℝ)) := by
      unfold u
      rw [hfact_eq, pow_succ']
      field_simp [hpos1.ne', hpos4.ne']
    rw [hu_eq, div_le_div_iff₀ (mul_pos hpos3 hpos4) hpos2, one_mul]
    rw [div_pow, hexp_pow] at hst
    have hmul := mul_le_mul_of_nonneg_right hst hpos4.le
    have hsimp : Real.sqrt (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) *
        (((j + 1 : ℕ) : ℝ) ^ (j + 1) / Real.exp ((j + 1 : ℕ) : ℝ)) *
        Real.exp ((j + 1 : ℕ) : ℝ) =
        Real.sqrt (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ (j + 1) := by
      field_simp [hpos4.ne']
    linarith
  have hcesaro : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, u j) atTop (𝓝 0) :=
    hu_tendsto.cesaro_smul
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, u j)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hcesaro
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [lemma_Gre_eq hn, smul_eq_mul, one_div]
  congr 2
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ?_) (fun j _ ↦ by simp [u])
  · have := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

end Papers.arxiv_2411_16947
