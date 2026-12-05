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
public import Papers.arxiv_2411_16947.Benchmarks
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bound for online algorithms and Section 2.1 (`arXiv:2411.16947`)

This module formalizes Section 2 (up through Section 2.1) of Susanne Albers and Sebastian Schubert,
*Online $b$-Matching with Stochastic Rewards* (`arXiv:2411.16947`):

* The upper-bound graph family `upperGraph n b K p` ($G_n^b$ with `n` servers of capacity `b` and
  `n` rounds of `K` requests with uniform probability `p`, typically `K * p = b`) and its
  server-relabeled copies `permInstance σ G`.
* **Lemma 2 (`lem:round`)**: exact truncated binomial law `min(Bin(K, p), m)` for any opportunistic
  algorithm in a round, its Poisson limit `min(Pois(b), m)` as `p → 0` (`K * p → b`), and the
  expectation bound `E[R_i] ≤ b`.
* **Universal Lemma 3 (`lem:sbalserver`)** and **Lemma 4 (`lem:sbal`)**: per-server and total match
  upper bounds for **every** randomized online algorithm (directly bypassing Lemma 1's `b ≥ 2`
  failure in `Lemma1Unit.lean` / `Lemma1Counterexample.lean`), converging to `1 - 1/e` as `n → ∞`.
-/

open scoped ENNReal BigOperators Topology
open Filter

public section

namespace Papers.arxiv_2411_16947

open Cslib.Algorithms.Lean.OnlineMatching.AdWords

/-! ### Graph family `G_n^b` and server relabelings -/

/-- The upper-bound bipartite graph `G_n^b(K, p)` (`arXiv:2411.16947`, §2): `n` servers of uniform
capacity `b`, `n` rounds of `K` identical requests where requests in round `i` (`0 ≤ i < n`) are
adjacent to servers `{i, i + 1, ..., n - 1}`, and every edge has success probability `p`. -/
@[expose] def upperGraph (n b K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    BMatchingInstance (Fin n) (n * K) :=
  BMatchingInstance.unweightedUniform b
    (fun r ↦ Finset.univ.filter fun j : Fin n ↦ r.1 / K ≤ j.1)
    (fun _ _ ↦ p)
    (fun _ _ ↦ hp)

@[simp] theorem upperGraph_cap (n b K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (s : Fin n) :
    (upperGraph n b K p hp).cap s = b := rfl

@[simp] theorem upperGraph_weight (n b K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (s : Fin n) :
    (upperGraph n b K p hp).weight s = 1 := rfl

@[simp] theorem upperGraph_neighbors (n b K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (r : Fin (n * K)) :
    (upperGraph n b K p hp).neighbors r = Finset.univ.filter fun j : Fin n ↦ r.1 / K ≤ j.1 := rfl

@[simp] theorem upperGraph_prob (n b K : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (s : Fin n) (r : Fin (n * K)) :
    (upperGraph n b K p hp).prob s r = p := rfl

/-- Relabel the offline servers of `G` by a permutation `σ : Equiv.Perm S`. -/
@[expose] def permInstance {S : Type*} {T : ℕ}
    (σ : Equiv.Perm S) (G : BMatchingInstance S T) : BMatchingInstance S T where
  cap s := G.cap (σ.symm s)
  weight s := G.weight (σ.symm s)
  weight_nonneg s := G.weight_nonneg (σ.symm s)
  neighbors r := (G.neighbors r).map σ.toEmbedding
  prob s r := G.prob (σ.symm s) r
  prob_mem_Icc s r := G.prob_mem_Icc (σ.symm s) r

@[simp] theorem permInstance_cap {S : Type*} {T : ℕ} (σ : Equiv.Perm S)
    (G : BMatchingInstance S T) (s : S) :
    (permInstance σ G).cap s = G.cap (σ.symm s) := rfl

@[simp] theorem permInstance_weight {S : Type*} {T : ℕ} (σ : Equiv.Perm S)
    (G : BMatchingInstance S T) (s : S) :
    (permInstance σ G).weight s = G.weight (σ.symm s) := rfl

@[simp] theorem permInstance_neighbors {S : Type*} {T : ℕ} (σ : Equiv.Perm S)
    (G : BMatchingInstance S T) (r : Fin T) :
    (permInstance σ G).neighbors r = (G.neighbors r).map σ.toEmbedding := rfl

@[simp] theorem permInstance_prob {S : Type*} {T : ℕ} (σ : Equiv.Perm S)
    (G : BMatchingInstance S T) (s : S) (r : Fin T) :
    (permInstance σ G).prob s r = G.prob (σ.symm s) r := rfl

/-- Relabeling servers by a permutation preserves `SOpt`. -/
theorem sopt_permInstance {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (σ : Equiv.Perm S) (G : BMatchingInstance S T) :
    (permInstance σ G).sopt = G.sopt := by
  have hle (τ : Equiv.Perm S) (H : BMatchingInstance S T) :
      (permInstance τ H).sopt ≤ H.sopt := by
    refine csSup_le ⟨(DetOfflineAlg.mk fun _ _ ↦ none).expectedReward (permInstance τ H),
      ⟨fun _ _ ↦ none⟩, rfl⟩ ?_
    rintro _ ⟨A, rfl⟩
    dsimp only
    let mapHist : List (Option S × Bool) → List (Option S × Bool) :=
      fun hist ↦ hist.map fun x ↦ (x.1.map τ, x.2)
    let A' : DetOfflineAlg S T :=
      ⟨fun r hist ↦ (A.choose r (mapHist hist)).map τ.symm⟩
    let mapZ : (S × Fin T → Bool) → (S × Fin T → Bool) := fun Z e ↦ Z (τ.symm e.1, e.2)
    have hmatches (hist : List (Option S × Bool)) (s : S) :
        matchesOfHist (mapHist hist) (τ s) = matchesOfHist hist s := by
      induction hist with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨c, ok⟩
        have hcons (x : Option S × Bool) (l : List (Option S × Bool)) (a : S) :
            matchesOfHist (x :: l) a = matchesOfHist [x] a + matchesOfHist l a := by
          simpa using matchesOfHist_append [x] l a
        simp only [mapHist, List.map_cons]
        rw [hcons (c.map τ, ok) (mapHist tl), hcons (c, ok) tl, ih]
        congr 1
        cases c with
        | none => simp [matchesOfHist_singleton]
        | some u =>
          by_cases hu : u = s <;> cases ok <;>
            simp [matchesOfHist_singleton, hu, τ.injective.eq_iff]
    have hrun (Z : S × Fin T → Bool) (t : ℕ) (ht : t ≤ T) :
        A.runHistoryUpTo (permInstance τ H) (mapZ Z) t ht =
          mapHist (A'.runHistoryUpTo H Z t ht) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have hprev := ih (Nat.le_of_succ_le ht)
        set prev := A'.runHistoryUpTo H Z t (Nat.le_of_succ_le ht)
        let r : Fin T := ⟨t, ht⟩
        have hstep :
            admissibleStep (permInstance τ H).cap ((permInstance τ H).neighbors r)
                (matchesOfHist (mapHist prev)) (A.choose r (mapHist prev)) =
            (admissibleStep H.cap (H.neighbors r) (matchesOfHist prev)
              (A'.choose r prev)).map τ := by
          cases hch : A.choose r (mapHist prev) with
          | none => simp [A', hch]
          | some s =>
            simp only [A', hch, Option.map_some, admissibleStep_some, permInstance, Finset.mem_map,
              Equiv.coe_toEmbedding]
            have hmem_iff : (∃ a ∈ H.neighbors r, τ a = s) ↔ τ.symm s ∈ H.neighbors r := by
              constructor
              · rintro ⟨a, ha, rfl⟩; simpa using ha
              · intro h; exact ⟨τ.symm s, h, τ.apply_symm_apply s⟩
            have hcnt : matchesOfHist (mapHist prev) s = matchesOfHist prev (τ.symm s) := by
              simpa only [τ.apply_symm_apply] using hmatches prev (τ.symm s)
            simp only [hmem_iff, hcnt]
            split_ifs <;> simp
        rw [DetOfflineAlg.runHistoryUpTo_succ, DetOfflineAlg.runHistoryUpTo_succ]
        simp only [DetOfflineAlg.assignmentAt_eq_admissibleStep, hprev]
        rw [hstep]
        simp only [mapHist, List.map_append, List.map_singleton]
        congr 2
        cases admissibleStep H.cap (H.neighbors r) (matchesOfHist prev) (A'.choose r prev) with
        | none => rfl
        | some u => simp [mapZ]
    have hrew (Z : S × Fin T → Bool) :
        A.totalReward (permInstance τ H) (mapZ Z) = A'.totalReward H Z := by
      rw [DetOfflineAlg.totalReward_eq_sum, DetOfflineAlg.totalReward_eq_sum]
      simp_rw [DetOfflineAlg.matchCount_eq_matchesOfHist,
        DetOfflineAlg.runHistory_eq_runHistoryUpTo]
      rw [hrun Z T le_rfl]
      refine Fintype.sum_equiv τ.symm _ _ fun s ↦ ?_
      simp only [permInstance]
      congr 1
      have := hmatches (A'.runHistoryUpTo H Z T le_rfl) (τ.symm s)
      simpa only [τ.apply_symm_apply] using congrArg Nat.cast this
    let eZ : (S × Fin T → Bool) ≃ (S × Fin T → Bool) :=
      { toFun := mapZ
        invFun := fun Z e ↦ Z (τ e.1, e.2)
        left_inv := fun Z ↦ by ext ⟨s, r⟩; simp [mapZ]
        right_inv := fun Z ↦ by ext ⟨s, r⟩; simp [mapZ] }
    have hpmf (Z : S × Fin T → Bool) :
        (permInstance τ H).edgePMF (mapZ Z) = H.edgePMF Z := by
      rw [BMatchingInstance.edgePMF_apply, BMatchingInstance.edgePMF_apply]
      let eEdge : (S × Fin T) ≃ (S × Fin T) :=
        Equiv.prodCongr τ.symm (Equiv.refl (Fin T))
      exact Fintype.prod_equiv eEdge _ _ fun ⟨s, r⟩ ↦ by
        simp [eEdge, permInstance, mapZ]
    have hexp : A.expectedReward (permInstance τ H) = A'.expectedReward H := by
      rw [DetOfflineAlg.expectedReward_eq_pmfExpect, DetOfflineAlg.expectedReward_eq_pmfExpect,
        pmfExpect_eq_sum, pmfExpect_eq_sum]
      refine (Fintype.sum_equiv eZ _ _ fun Z ↦ ?_).symm
      simp only [eZ, Equiv.coe_fn_mk, hpmf, hrew]
    rw [hexp]
    exact H.expectedReward_le_sopt A'
  refine le_antisymm (hle σ G) ?_
  have hinv : permInstance σ.symm (permInstance σ G) = G := by
    ext s r
    · simp [permInstance]
    · simp [permInstance]
    · simp [permInstance]
    · simp [permInstance]
  calc G.sopt = (permInstance σ.symm (permInstance σ G)).sopt := by rw [hinv]
    _ ≤ (permInstance σ G).sopt := hle σ.symm (permInstance σ G)

/-! ### Online algorithms for Section 2.1: minimum-load `StochasticBalance` and `MatchBalance` -/

/-- Minimum-load `StochasticBalance` for equal edge probabilities (`arXiv:2411.16947`, §2.1):
assigns each incoming request to an eligible neighbor with remaining capacity that minimizes load
`l_s`, breaking ties by `[LinearOrder S]`. -/
@[expose] noncomputable def stochasticBalanceMinLoad {S : Type*} [LinearOrder S] :
    DetOnlineAlg S where
  choose cap _ hist curN _ :=
    let avail := curN.filter fun s ↦ matchesOfEnrichedHist hist s < cap s
    argmaxOver avail fun s ↦ -loadOfEnrichedHist hist s

/-- Predicate characterizing any minimum-load `StochasticBalance` online algorithm with arbitrary
(possibly adaptive) tie-breaking (`arXiv:2411.16947`, §2.1). -/
@[expose] def IsMinLoadStochasticBalance {S : Type*} [DecidableEq S] (A : DetOnlineAlg S) : Prop :=
  ∀ cap weight hist curN curP,
    let avail := curN.filter fun s ↦ matchesOfEnrichedHist hist s < cap s
    avail.Nonempty →
      ∃ s ∈ avail,
        A.choose cap weight hist curN curP = some s ∧
        ∀ s' ∈ avail, loadOfEnrichedHist hist s ≤ loadOfEnrichedHist hist s'

theorem isMinLoadStochasticBalance_stochasticBalanceMinLoad {S : Type*} [LinearOrder S] :
    IsMinLoadStochasticBalance (stochasticBalanceMinLoad (S := S)) := by
  intro cap weight hist curN curP avail hne
  have hne_none : argmaxOver avail (fun s ↦ -loadOfEnrichedHist hist s) ≠ none := by
    intro h
    have hsort : (avail.sort (· ≤ ·)) = [] := by
      classical
      simpa [argmaxOver] using (List.argmax_eq_none (l := avail.sort (· ≤ ·))
        (f := fun s ↦ -loadOfEnrichedHist hist s)).mp h
    rcases hne with ⟨s, hs⟩
    have hmem : s ∈ avail.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hs
    rw [hsort] at hmem
    simp at hmem
  cases h : argmaxOver avail (fun s ↦ -loadOfEnrichedHist hist s) with
  | none => exact absurd h hne_none
  | some s =>
    have hspec := (argmaxOver_eq_some_iff (S := avail)
      (score := fun s ↦ -loadOfEnrichedHist hist s) (j := s)).mp h
    exact ⟨s, hspec.1, h, fun s' hs' ↦ by linarith [hspec.2.1 s' hs']⟩

/-- `MatchBalance`: deterministic online algorithm that assigns each incoming request to an
eligible neighbor with the fewest matches so far (maximum remaining capacity under uniform `b`),
breaking ties by `[LinearOrder S]`. -/
@[expose] noncomputable def matchBalance {S : Type*} [LinearOrder S] : DetOnlineAlg S where
  choose cap _ hist curN _ :=
    let avail := curN.filter fun s ↦ matchesOfEnrichedHist hist s < cap s
    argmaxOver avail fun s ↦ -(matchesOfEnrichedHist hist s : ℝ)

theorem matchBalance_choose {S : Type*} [LinearOrder S] (cap : S → ℕ) (weight : S → ℝ)
    (hist : List (Finset S × (S → ℝ) × Option S × Bool)) (curN : Finset S) (curP : S → ℝ) :
    matchBalance.choose cap weight hist curN curP =
      argmaxOver (curN.filter fun s ↦ matchesOfEnrichedHist hist s < cap s)
        (fun s ↦ -(matchesOfEnrichedHist hist s : ℝ)) := rfl

/-- An offline algorithm is *opportunistic* on `G` if it never leaves a request unassigned while
some neighbor still has remaining capacity (`arXiv:2411.16947`, §2.1). -/
@[expose] def IsOpportunistic {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) : Prop :=
  ∀ (r : Fin T) (hist : List (Option S × Bool)),
    (∃ s ∈ G.neighbors r, matchesOfHist hist s < G.cap s) →
      ∃ s, admissibleStep G.cap (G.neighbors r) (matchesOfHist hist) (A.choose r hist) = some s

theorem isOpportunistic_iff {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    IsOpportunistic A G ↔
      ∀ (r : Fin T) (hist : List (Option S × Bool)),
        (∃ s ∈ G.neighbors r, matchesOfHist hist s < G.cap s) →
          ∃ s, admissibleStep G.cap (G.neighbors r) (matchesOfHist hist) (A.choose r hist) =
            some s := Iff.rfl

/-! ### Lemma 2 (`lem:round`): round distribution `min(Bin(K, p), m)` and Poisson limit -/

/-- Exact binomial probability `Pr[Bin(K, p) = k]`. -/
@[expose] def binomProb (K : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (K.choose k : ℝ) * p ^ k * (1 - p) ^ (K - k)

theorem binomProb_eq (K : ℕ) (p : ℝ) (k : ℕ) :
    binomProb K p k = (K.choose k : ℝ) * p ^ k * (1 - p) ^ (K - k) := rfl

/-- Truncated binomial probability `Pr[min(Bin(K, p), m) = k]`. -/
@[expose] def truncBinomProb (K m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  if k < m then binomProb K p k
  else if k = m then 1 - ∑ j ∈ Finset.range m, binomProb K p j
  else 0

theorem truncBinomProb_of_lt {K m k : ℕ} (p : ℝ) (h : k < m) :
    truncBinomProb K m p k = binomProb K p k := by simp [truncBinomProb, h]

theorem truncBinomProb_self (K m : ℕ) (p : ℝ) :
    truncBinomProb K m p m = 1 - ∑ j ∈ Finset.range m, binomProb K p j := by
  simp [truncBinomProb]

theorem truncBinomProb_of_gt {K m k : ℕ} (p : ℝ) (h : m < k) :
    truncBinomProb K m p k = 0 := by
  simp [truncBinomProb, not_lt.mpr h.le, h.ne']

/-- Exact Poisson probability `b^k / (k! * e^b)`. -/
@[expose] noncomputable def poisProb (b : ℝ) (k : ℕ) : ℝ :=
  b ^ k / ((k.factorial : ℝ) * Real.exp b)

theorem poisProb_eq (b : ℝ) (k : ℕ) :
    poisProb b k = b ^ k / ((k.factorial : ℝ) * Real.exp b) := rfl

/-- Truncated Poisson probability `Pr[min(Pois(b), m) = k]` (`arXiv:2411.16947`, Lemma 2). -/
@[expose] noncomputable def truncPoisProb (b : ℝ) (m k : ℕ) : ℝ :=
  if k < m then poisProb b k
  else if k = m then 1 - ∑ j ∈ Finset.range m, poisProb b j
  else 0

theorem truncPoisProb_of_lt {m k : ℕ} (b : ℝ) (h : k < m) :
    truncPoisProb b m k = poisProb b k := by simp [truncPoisProb, h]

theorem truncPoisProb_self (b : ℝ) (m : ℕ) :
    truncPoisProb b m m = 1 - ∑ j ∈ Finset.range m, poisProb b j := by
  simp [truncPoisProb]

theorem binomProb_zero_left (p : ℝ) (k : ℕ) :
    binomProb 0 p k = if k = 0 then 1 else 0 := by
  cases k <;> simp [binomProb]

theorem binomProb_succ (K : ℕ) (p : ℝ) (k : ℕ) :
    binomProb (K + 1) p k =
      (if k = 0 then 0 else p * binomProb K p (k - 1)) + (1 - p) * binomProb K p k := by
  cases k with
  | zero =>
    simp [binomProb, pow_succ]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk : k + 1 ≤ K
    · have hsub : K + 1 - (k + 1) = K - k := by omega
      have hsub' : K - k = (K - (k + 1)) + 1 := by omega
      unfold binomProb
      rw [Nat.choose_succ_succ, Nat.cast_add, hsub, hsub']
      rw [pow_succ (1 - p) (K - (k + 1)), pow_succ p k]
      ring
    · have hgt : K < k + 1 := by omega
      have hch0 : K.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt hgt
      by_cases heq : K = k
      · subst heq
        simp [binomProb, pow_succ]
        ring
      · have hgt2 : K < k := by omega
        have hch1 : K.choose k = 0 := Nat.choose_eq_zero_of_lt hgt2
        have hch2 : (K + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [binomProb, hch0, hch1, hch2]

theorem sum_binomProb_range_succ (K : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (K + 1), binomProb K p k = 1 := by
  have h := add_pow p (1 - p) K
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold binomProb
  ring

theorem binomProb_nonneg (K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    0 ≤ binomProb K p k := by
  unfold binomProb
  have h0 : 0 ≤ p := hp.1
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  positivity

theorem sum_binomProb_le_one (K m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∑ k ∈ Finset.range m, binomProb K p k ≤ 1 := by
  by_cases hm : m ≤ K + 1
  · calc ∑ k ∈ Finset.range m, binomProb K p k
        ≤ ∑ k ∈ Finset.range (K + 1), binomProb K p k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
            (fun k _ _ ↦ binomProb_nonneg K hp k)
      _ = 1 := sum_binomProb_range_succ K p
  · have hsub : ∑ k ∈ Finset.range m, binomProb K p k =
        ∑ k ∈ Finset.range (K + 1), binomProb K p k := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_).symm
      have hgt : K < k := by
        simp only [Finset.mem_range] at hk
        omega
      simp [binomProb, Nat.choose_eq_zero_of_lt hgt]
    rw [hsub, sum_binomProb_range_succ]

theorem truncBinomProb_succ (K m : ℕ) (p : ℝ) (k : ℕ) :
    truncBinomProb (K + 1) m p k =
      (if k < m then
        (if k = 0 then 0 else p * truncBinomProb K m p (k - 1)) +
          (1 - p) * truncBinomProb K m p k
      else if k = m then
        (if m = 0 then 0 else p * truncBinomProb K m p (m - 1)) +
          truncBinomProb K m p m
      else 0) := by
  by_cases hlt : k < m
  · simp only [truncBinomProb, hlt, ↓reduceIte]
    cases k with
    | zero =>
      simp only [↓reduceIte, zero_add]
      rw [binomProb_succ]
      simp
    | succ k =>
      have hklt : k < m := Nat.lt_of_succ_lt hlt
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hklt]
      rw [binomProb_succ]
      simp
  · by_cases heq : k = m
    · subst heq
      simp only [truncBinomProb, lt_irrefl, ↓reduceIte]
      cases k with
      | zero => simp
      | succ k =>
        have hltm : k < k + 1 := Nat.lt_succ_self k
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hltm]
        have hsum : ∑ j ∈ Finset.range (k + 1), binomProb (K + 1) p j =
            p * ∑ j ∈ Finset.range k, binomProb K p j +
              (1 - p) * ∑ j ∈ Finset.range (k + 1), binomProb K p j := by
          simp_rw [binomProb_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero, Finset.mul_sum]
        rw [hsum, Finset.sum_range_succ]
        ring
    · simp [truncBinomProb, hlt, heq]

/-- Sequential execution distribution of `A` on `G` starting from an arbitrary length-`start`
history `h₀` over the next `len` requests (`start + len ≤ T`). -/
@[expose] noncomputable def runSegmentDist {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T)
    (start : ℕ) (h₀ : List (Option S × Bool)) :
    (len : ℕ) → start + len ≤ T → PMF (List (Option S × Bool))
  | 0, _ => PMF.pure h₀
  | len + 1, hle =>
    (runSegmentDist A G start h₀ len (by omega)).bind (A.stepPMF G ⟨start + len, hle⟩)

@[simp] theorem runSegmentDist_zero {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T)
    (start : ℕ) (h₀ : List (Option S × Bool)) (hle : start + 0 ≤ T) :
    runSegmentDist A G start h₀ 0 hle = PMF.pure h₀ := rfl

theorem runSegmentDist_succ {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T)
    (start : ℕ) (h₀ : List (Option S × Bool)) (len : ℕ) (hle : start + (len + 1) ≤ T) :
    runSegmentDist A G start h₀ (len + 1) hle =
      (runSegmentDist A G start h₀ len (by omega)).bind (A.stepPMF G ⟨start + len, hle⟩) := rfl

theorem runHistoryDist_add {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (start len : ℕ) (hle : start + len ≤ T) :
    A.runHistoryDist G (start + len) hle =
      (A.runHistoryDist G start (by omega)).bind fun h₀ ↦ runSegmentDist A G start h₀ len hle := by
  induction len with
  | zero =>
    simp [runSegmentDist]
  | succ len ih =>
    have hle' : start + len ≤ T := by omega
    change (A.runHistoryDist G (start + len) hle').bind (A.stepPMF G ⟨start + len, hle⟩) = _
    rw [ih hle', PMF.bind_bind]
    rfl

/-- **Lemma 2 (`lem:round`, finite-$(K, p)$ exact distribution)**: starting from any history `h₀`
whose total unused capacity across the active server set `Active` is `m`, any opportunistic
algorithm executing a round of `len` requests adjacent to `Active` with uniform success probability
`p` generates `R ~ min(Bin(len, p), m)` matches during the round. -/
theorem round_matchCount_dist_exact {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T)
    (hOpp : IsOpportunistic A G)
    (start len : ℕ) (hle : start + len ≤ T)
    (Active : Finset S) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hN : ∀ j (hj : j < len), G.neighbors ⟨start + j, by omega⟩ = Active)
    (hP : ∀ s j (hj : j < len), G.prob s ⟨start + j, by omega⟩ = p)
    (h₀ : List (Option S × Bool))
    (hcap0 : ∀ s ∈ Active, matchesOfHist h₀ s ≤ G.cap s)
    (m : ℕ) (hm : ∑ s ∈ Active, (G.cap s - matchesOfHist h₀ s) = m) :
    ∀ k : ℕ,
      (((runSegmentDist A G start h₀ len hle).map
          fun h ↦ (∑ s ∈ Active, matchesOfHist h s) - ∑ s ∈ Active, matchesOfHist h₀ s) k).toReal =
        truncBinomProb len m p k := by
  let gained : List (Option S × Bool) → ℕ :=
    fun h ↦ (∑ s ∈ Active, matchesOfHist h s) - ∑ s ∈ Active, matchesOfHist h₀ s
  have hsum0 : m + ∑ s ∈ Active, matchesOfHist h₀ s = ∑ s ∈ Active, G.cap s := by
    rw [← hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hcap0 s hs)
  have hsum_upd (h : List (Option S × Bool)) {s₀ : S} (hs₀_mem : s₀ ∈ Active) (ok : Bool) :
      ∑ s ∈ Active, matchesOfHist (h ++ [(some s₀, ok)]) s =
        (∑ s ∈ Active, matchesOfHist h s) + (if ok then 1 else 0) := by
    simp_rw [matchesOfHist_append, matchesOfHist_singleton, Finset.sum_add_distrib]
    congr 1
    cases ok
    · simp
    · simp only [and_true, Option.some.injEq, ↓reduceIte]
      rw [Finset.sum_ite_eq Active s₀]
      simp [hs₀_mem]
  have hinv : ∀ d (hd : d ≤ len),
      (∀ k, (((runSegmentDist A G start h₀ d (by omega)).map gained) k).toReal =
        truncBinomProb d m p k) ∧
      (∀ h ∈ (runSegmentDist A G start h₀ d (by omega)).support,
        (∀ s ∈ Active, matchesOfHist h s ≤ G.cap s) ∧
        ∑ s ∈ Active, matchesOfHist h₀ s ≤ ∑ s ∈ Active, matchesOfHist h s ∧
        gained h ≤ m) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨fun k ↦ ?_, fun h hh ↦ ?_⟩
      · simp only [runSegmentDist, PMF.pure_map, PMF.pure_apply, gained, Nat.sub_self]
        cases k with
        | zero =>
          cases m with
          | zero => simp [truncBinomProb]
          | succ m => simp [truncBinomProb, binomProb]
        | succ k =>
          have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp only [hne, ↓reduceIte, ENNReal.toReal_zero]
          by_cases hlt : k + 1 < m
          · simp [truncBinomProb, hlt, binomProb]
          · by_cases heq : k + 1 = m
            · subst heq
              simp only [truncBinomProb, lt_irrefl, ↓reduceIte]
              rw [Finset.sum_range_succ']
              simp [binomProb]
            · simp [truncBinomProb, hlt, heq]
      · simp only [runSegmentDist, PMF.support_pure, Set.mem_singleton_iff] at hh
        subst hh
        exact ⟨hcap0, le_rfl, by simp [gained]⟩
    | succ d ih =>
      obtain ⟨hprob_d, hsupp_d⟩ := ih (Nat.le_of_succ_le hd)
      let r : Fin T := ⟨start + d, by omega⟩
      have hrN : G.neighbors r = Active := hN d (by omega)
      have hrP (s : S) : G.prob s r = p := hP s d (by omega)
      have hstep_gained (h : List (Option S × Bool))
          (hh : h ∈ (runSegmentDist A G start h₀ d (by omega)).support) :
          (A.stepPMF G r h).map gained =
            if gained h < m then
              (bernoulliReal p hp).map fun ok ↦ if ok then gained h + 1 else gained h
            else PMF.pure (gained h) := by
        obtain ⟨hcap_h, hge_h, hle_m⟩ := hsupp_d h hh
        have hrem_eq : ∑ s ∈ Active, (G.cap s - matchesOfHist h s) = m - gained h := by
          have hsum_add : ∑ s ∈ Active, (G.cap s - matchesOfHist h s) +
              ∑ s ∈ Active, matchesOfHist h s = ∑ s ∈ Active, G.cap s := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hcap_h s hs)
          dsimp only [gained]
          omega
        by_cases hlt : gained h < m
        · simp only [hlt, ↓reduceIte]
          have hpos : 0 < ∑ s ∈ Active, (G.cap s - matchesOfHist h s) := by omega
          have hex : ∃ s ∈ G.neighbors r, matchesOfHist h s < G.cap s := by
            by_contra hall
            push Not at hall
            have hzero : ∑ s ∈ Active, (G.cap s - matchesOfHist h s) = 0 :=
              Finset.sum_eq_zero fun s hs ↦ Nat.sub_eq_zero_of_le (hall s (hrN.symm ▸ hs))
            omega
          obtain ⟨s₀, hs₀⟩ := hOpp r h hex
          have hs₀_mem : s₀ ∈ Active := hrN ▸ (admissibleStep_eq_some_iff.mp hs₀).2.1
          rw [A.stepPMF_eq_map_of_some G r h hs₀, PMF.map_comp,
            bernoulliReal_congr (G.prob_mem_Icc s₀ r) hp (hrP s₀)]
          congr 1
          ext ok
          simp only [Function.comp_apply, gained]
          rw [hsum_upd h hs₀_mem ok]
          cases ok
          · simp
          · simp only [↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]
          have hzero : ∑ s ∈ Active, (G.cap s - matchesOfHist h s) = 0 := by omega
          have hall : ∀ s ∈ Active, G.cap s ≤ matchesOfHist h s := fun s hs ↦
            Nat.sub_eq_zero_iff_le.mp
              ((Finset.sum_eq_zero_iff.mp hzero) s hs)
          have hnone : admissibleStep G.cap (G.neighbors r) (matchesOfHist h) (A.choose r h) =
              none := by
            cases hch : A.choose r h with
            | none => rfl
            | some s =>
              simp only [admissibleStep_some, hrN]
              split_ifs with hcond
              · exact absurd hcond.2 (not_lt.mpr (hall s hcond.1))
              · rfl
          rw [A.stepPMF_eq_pure_of_none G r h hnone, PMF.pure_map]
          congr 1
          simp only [gained, matchesOfHist_append, matchesOfHist_singleton]
          simp
      have hfin_d : (runSegmentDist A G start h₀ d (by omega)).support.Finite := by
        -- Induction on `d` shows `runSegmentDist` has finite support.
        have hfin_aux : ∀ t (ht : start + t ≤ T),
            (runSegmentDist A G start h₀ t ht).support.Finite := by
          intro t ht
          induction t with
          | zero => simp [runSegmentDist]
          | succ t iht =>
            simp only [runSegmentDist, PMF.support_bind]
            refine Set.Finite.biUnion (iht (by omega)) fun h _ ↦ ?_
            rw [A.stepPMF_eq_match]
            cases admissibleStep G.cap (G.neighbors ⟨start + t, ht⟩) (matchesOfHist h)
                (A.choose ⟨start + t, ht⟩ h) with
            | none => simp
            | some _ => rw [PMF.support_map]; exact Set.toFinite _
        exact hfin_aux d (by omega)
      have hprob_succ (k : ℕ) :
          (((runSegmentDist A G start h₀ (d + 1) (by omega)).map gained) k).toReal =
            truncBinomProb (d + 1) m p k := by
        let μ := runSegmentDist A G start h₀ d (by omega)
        have hmap_eq : (runSegmentDist A G start h₀ (d + 1) (by omega)).map gained =
            μ.bind fun h ↦
              if gained h < m then
                (bernoulliReal p hp).map fun ok ↦ if ok then gained h + 1 else gained h
              else PMF.pure (gained h) := by
          simp only [runSegmentDist, PMF.map_bind]
          ext x
          simp only [PMF.bind_apply]
          refine tsum_congr fun h ↦ ?_
          by_cases hh : μ h = 0
          · have hh' : runSegmentDist A G start h₀ d (by omega) h = 0 := hh
            simp [hh, hh']
          · rw [hstep_gained h ((PMF.mem_support_iff μ h).mpr hh)]
        rw [hmap_eq]
        let stepK : ℕ → PMF ℕ := fun g ↦
          if g < m then (bernoulliReal p hp).map fun ok ↦ if ok then g + 1 else g
          else PMF.pure g
        have hbind_map : (μ.bind fun h ↦ stepK (gained h)) = (μ.map gained).bind stepK := by
          rw [PMF.bind_map]
          rfl
        change ((μ.bind fun h ↦ stepK (gained h)) k).toReal = _
        rw [hbind_map, PMF.bind_apply]
        have hsupp_g : ∀ g, g ∉ Finset.range (m + 1) → (μ.map gained) g = 0 := by
          intro g hg
          by_contra hne
          have hmem : g ∈ (μ.map gained).support := (PMF.mem_support_iff _ _).mpr hne
          rw [PMF.support_map] at hmem
          rcases hmem with ⟨h, hh, rfl⟩
          have hle := (hsupp_d h hh).2.2
          exact hg (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun g hg ↦ by simp [hsupp_g g hg]),
          ENNReal.toReal_sum (fun g _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        simp_rw [ENNReal.toReal_mul]
        have hprob_μ (g : ℕ) : ((μ.map gained) g).toReal = truncBinomProb d m p g := hprob_d g
        simp_rw [hprob_μ]
        have hstep_val (g : ℕ) :
            (stepK g k).toReal =
              if g < m then
                (if k = g + 1 then p else 0) + (if k = g then 1 - p else 0)
              else if k = g then 1 else 0 := by
          unfold stepK
          by_cases hgm : g < m
          · simp only [hgm, ↓reduceIte]
            rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
            simp only [↓reduceIte, Bool.false_eq_true]
            have hne1 : (if k = g + 1 then bernoulliReal p hp true else 0) ≠ ⊤ := by
              split_ifs <;> simp [PMF.apply_ne_top]
            have hne2 : (if k = g then bernoulliReal p hp false else 0) ≠ ⊤ := by
              split_ifs <;> simp [PMF.apply_ne_top]
            rw [ENNReal.toReal_add hne1 hne2]
            congr 1
            · by_cases h1 : k = g + 1 <;> simp [h1]
            · by_cases h2 : k = g <;> simp [h2]
          · simp only [hgm, ↓reduceIte]
            by_cases h2 : k = g
            · subst h2; simp [PMF.pure_apply]
            · simp [PMF.pure_apply, h2]
        simp_rw [hstep_val]
        rw [truncBinomProb_succ]
        by_cases hkm : k < m
        · simp only [hkm, ↓reduceIte]
          rw [Finset.sum_range_succ]
          simp only [lt_irrefl, ↓reduceIte, hkm.ne, mul_zero, add_zero]
          have hsum_split : ∑ g ∈ Finset.range m, truncBinomProb d m p g *
                (if g < m then (if k = g + 1 then p else 0) + (if k = g then 1 - p else 0)
                  else if k = g then 1 else 0) =
              (∑ g ∈ Finset.range m, if k = g + 1 then p * truncBinomProb d m p g else 0) +
                (∑ g ∈ Finset.range m, if k = g then (1 - p) * truncBinomProb d m p g else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            have hgm : g < m := Finset.mem_range.mp hg
            simp only [hgm, ↓reduceIte, mul_add]
            congr 1 <;> split_ifs <;> ring
          rw [hsum_split]
          congr 1
          · cases k with
            | zero => simp
            | succ k =>
              have hkm' : k < m := Nat.lt_of_succ_lt hkm
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ.injEq]
              rw [Finset.sum_eq_single k]
              · simp
              · intro g _ hne
                simp [Ne.symm hne]
              · intro hk'; exact absurd (Finset.mem_range.mpr hkm') hk'
          · rw [Finset.sum_ite_eq (Finset.range m) k]
            simp [hkm]
        · by_cases hkeq : k = m
          · subst hkeq
            simp only [lt_irrefl, ↓reduceIte]
            rw [Finset.sum_range_succ]
            simp only [lt_irrefl, ↓reduceIte, mul_one]
            congr 1
            cases k with
            | zero =>
              simp [truncBinomProb]
            | succ m =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              rw [Finset.sum_eq_single m]
              · simp [mul_comm]
              · intro g hg hne
                have hgm : g < m + 1 := Finset.mem_range.mp hg
                have hne2 : m + 1 ≠ g := by omega
                simp [hgm, hne.symm, hne2]
              · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm'
          · simp only [hkm, hkeq, ↓reduceIte]
            refine Finset.sum_eq_zero fun g hg ↦ ?_
            have hgm : g ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
            by_cases hglt : g < m
            · have hne1 : k ≠ g + 1 := by omega
              have hne2 : k ≠ g := by omega
              simp [hglt, hne1, hne2]
            · have hne2 : k ≠ g := by omega
              simp [hglt, hne2]
      refine ⟨hprob_succ, fun h' hh' ↦ ?_⟩
      simp only [runSegmentDist, PMF.mem_support_bind_iff] at hh'
      rcases hh' with ⟨h, hh, hstep⟩
      obtain ⟨hcap_h, hge_h, hle_m⟩ := hsupp_d h hh
      rw [A.stepPMF_eq_match] at hstep
      cases hc : admissibleStep G.cap (G.neighbors ⟨start + d, by omega⟩) (matchesOfHist h)
          (A.choose ⟨start + d, by omega⟩ h) with
      | none =>
        simp only [hc, PMF.mem_support_pure_iff] at hstep
        subst hstep
        have heq (s : S) : matchesOfHist (h ++ [(none, false)]) s = matchesOfHist h s := by
          simp [matchesOfHist_append, matchesOfHist_singleton]
        exact ⟨fun s hs ↦ by rw [heq]; exact hcap_h s hs,
          by simp only [heq]; exact hge_h, by simp only [gained, heq]; exact hle_m⟩
      | some s₀ =>
        simp only [hc, PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨ok, _, rfl⟩
        have hs₀_mem : s₀ ∈ Active := hrN ▸ (admissibleStep_eq_some_iff.mp hc).2.1
        have hs₀_lt : matchesOfHist h s₀ < G.cap s₀ := (admissibleStep_eq_some_iff.mp hc).2.2
        have hcap' : ∀ s ∈ Active, matchesOfHist (h ++ [(some s₀, ok)]) s ≤ G.cap s := by
          intro s hs
          rw [matchesOfHist_append, matchesOfHist_singleton]
          split_ifs with hcond
          · rcases hcond with ⟨hss, _⟩
            injection hss with hss'
            subst hss'
            omega
          · simpa using hcap_h s hs
        have hle_tot : ∑ s ∈ Active, matchesOfHist (h ++ [(some s₀, ok)]) s ≤
            ∑ s ∈ Active, G.cap s :=
          Finset.sum_le_sum fun s hs ↦ hcap' s hs
        refine ⟨hcap', by rw [hsum_upd h hs₀_mem ok]; omega, ?_⟩
        dsimp only [gained]
        omega
  exact (hinv len le_rfl).1

/-- Expectation of `min(Bin(K, p), m)` is at most `K * p`. -/
theorem expect_truncBinomProb_le (K m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∑ k ∈ Finset.range (m + 1), (k : ℝ) * truncBinomProb K m p k ≤ (K : ℝ) * p := by
  have hmean : ∑ k ∈ Finset.range (K + 1), (k : ℝ) * binomProb K p k = (K : ℝ) * p := by
    induction K with
    | zero => simp [binomProb]
    | succ K ih =>
      simp_rw [binomProb_succ, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k ∈ Finset.range (K + 2),
            (k : ℝ) * (if k = 0 then 0 else p * binomProb K p (k - 1)) =
          p * (∑ k ∈ Finset.range (K + 1), (k : ℝ) * binomProb K p k) +
            p * (∑ k ∈ Finset.range (K + 1), binomProb K p k) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, ↓reduceIte, mul_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
          add_zero, Nat.cast_add, Nat.cast_one, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : ∑ k ∈ Finset.range (K + 2), (k : ℝ) * ((1 - p) * binomProb K p k) =
          (1 - p) * ∑ k ∈ Finset.range (K + 1), (k : ℝ) * binomProb K p k := by
        rw [Finset.sum_range_succ]
        have h0 : binomProb K p (K + 1) = 0 := by simp [binomProb]
        rw [h0, mul_zero, mul_zero, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2, ih, sum_binomProb_range_succ]
      push_cast
      ring
  have hK_le_max : K + 1 ≤ max K m + 1 := Nat.add_le_add_right (Nat.le_max_left K m) 1
  have hm_le_max : m ≤ max K m + 1 := le_trans (Nat.le_max_right K m) (Nat.le_succ _)
  have hle : ∑ k ∈ Finset.range (m + 1), (k : ℝ) * truncBinomProb K m p k ≤
      ∑ k ∈ Finset.range (max K m + 1), (k : ℝ) * binomProb K p k := by
    rw [Finset.sum_range_succ]
    have hlt_part : ∑ k ∈ Finset.range m, (k : ℝ) * truncBinomProb K m p k =
        ∑ k ∈ Finset.range m, (k : ℝ) * binomProb K p k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [truncBinomProb, Finset.mem_range.mp hk]
    have htail : truncBinomProb K m p m =
        ∑ k ∈ Finset.Ico m (max K m + 1), binomProb K p k := by
      simp only [truncBinomProb, lt_irrefl, ↓reduceIte]
      have htot : ∑ k ∈ Finset.range (max K m + 1), binomProb K p k = 1 := by
        rw [← sum_binomProb_range_succ K p]
        refine (Finset.sum_subset (Finset.range_mono hK_le_max) fun k _ hk ↦ ?_).symm
        have hgt : K < k := by simp only [Finset.mem_range] at hk; omega
        simp [binomProb, Nat.choose_eq_zero_of_lt hgt]
      rw [← htot, ← Finset.sum_range_add_sum_Ico _ hm_le_max]
      ring
    rw [hlt_part, htail, Finset.mul_sum,
      ← Finset.sum_range_add_sum_Ico (fun k ↦ (k : ℝ) * binomProb K p k) hm_le_max]
    gcongr with k hk
    · exact binomProb_nonneg K hp k
    · exact (Finset.mem_Ico.mp hk).1
  have hmax : ∑ k ∈ Finset.range (max K m + 1), (k : ℝ) * binomProb K p k =
      ∑ k ∈ Finset.range (K + 1), (k : ℝ) * binomProb K p k := by
    refine (Finset.sum_subset (Finset.range_mono hK_le_max) fun k _ hk ↦ ?_).symm
    have hgt : K < k := by simp only [Finset.mem_range] at hk; omega
    simp [binomProb, Nat.choose_eq_zero_of_lt hgt]
  linarith [hle, hmax, hmean]

/-- Convergence of a finite sum of real-valued functions along a filter. -/
theorem tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Lemma 2 (`lem:round`, Poisson limit theorem)**: as `K → ∞` with `K * p K → b` (e.g.
`p = b / K → 0`), the truncated binomial distribution `truncBinomProb K m (p K)` converges to
`truncPoisProb b m` (`min(Pois(b), m)`). -/
theorem tendsto_truncBinomProb_pois {p : ℕ → ℝ} {b : ℝ}
    (hr : Tendsto (fun K : ℕ ↦ (K : ℝ) * p K) atTop (𝓝 b)) (m k : ℕ) :
    Tendsto (fun K ↦ truncBinomProb K m (p K) k) atTop (𝓝 (truncPoisProb b m k)) := by
  have hterm (j : ℕ) : Tendsto (fun K ↦ binomProb K (p K) j) atTop (𝓝 (poisProb b j)) := by
    have hlim := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j hr
    have hEq : Real.exp (-b) * b ^ j / (j.factorial : ℝ) = poisProb b j := by
      unfold poisProb
      rw [Real.exp_neg]
      field_simp
    rw [hEq] at hlim
    exact hlim
  unfold truncBinomProb truncPoisProb
  split_ifs with hlt heq
  · exact hterm k
  · exact tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun j _ ↦ hterm j)
  · exact tendsto_const_nhds

/-- **Lemma 2 (`lem:round`, expectation bound in the Poisson limit)**:
`E[min(Pois(b), m)] ≤ b` for all `b ≥ 0` and `m : ℕ`. -/
theorem expect_truncPoisProb_le {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k : ℝ) * truncPoisProb b m k ≤ b := by
  let p : ℕ → ℝ := fun K ↦ if K = 0 then 0 else b / K
  have hr : Tendsto (fun K : ℕ ↦ (K : ℝ) * p K) atTop (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : K ≠ 0 := by omega
    have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
    simp [p, hK0, mul_div_cancel₀ _ hKR]
  have hlim : Tendsto (fun K ↦ ∑ k ∈ Finset.range (m + 1), (k : ℝ) * truncBinomProb K m (p K) k)
      atTop (𝓝 (∑ k ∈ Finset.range (m + 1), (k : ℝ) * truncPoisProb b m k)) :=
    tendsto_finset_sum_real _ fun k _ ↦ (tendsto_truncBinomProb_pois hr m k).const_mul (k : ℝ)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max 1 ⌈b⌉₊)] with K hK
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hKb : b ≤ K := le_trans (Nat.le_ceil b) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hK))
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hpIcc : p K ∈ Set.Icc 0 1 := by
    have hK0 : K ≠ 0 := by omega
    simp only [p, hK0, ↓reduceIte, Set.mem_Icc]
    exact ⟨div_nonneg hb hKpos.le, (div_le_one hKpos).mpr hKb⟩
  have hKp : (K : ℝ) * p K = b := by
    have hK0 : K ≠ 0 := by omega
    simp [p, hK0, mul_div_cancel₀ _ hKpos.ne']
  simpa only [hKp] using expect_truncBinomProb_le K m hpIcc

/-! ### Lemma 3 (`lem:sbalserver`) and Lemma 4 (`lem:sbal`) for ALL online algorithms -/

/-- Number of matches of server `s` during round `i : Fin n` on `n * K` requests. -/
@[expose] def serverRoundMatches {S : Type*} [DecidableEq S] {n K : ℕ}
    (A : DetOfflineAlg S (n * K)) (G : BMatchingInstance S (n * K))
    (Z : S × Fin (n * K) → Bool) (i : Fin n) (s : S) : ℕ :=
  ∑ r : Fin (n * K),
    if r.1 / K = i.1 ∧ A.assignmentAt G Z r = some s ∧ Z (s, r) = true then 1 else 0

/-- Total number of matches across all servers during round `i : Fin n`. -/
@[expose] def roundMatches {S : Type*} [Fintype S] [DecidableEq S] {n K : ℕ}
    (A : DetOfflineAlg S (n * K)) (G : BMatchingInstance S (n * K))
    (Z : S × Fin (n * K) → Bool) (i : Fin n) : ℕ :=
  ∑ s : S, serverRoundMatches A G Z i s

/-- Expected total matches of rank-`j` server (`σ j`) averaged uniformly over server permutations
`σ : Equiv.Perm (Fin n)` of `G_n^b(K, p)`. -/
@[expose] noncomputable def avgRankMatches {n : ℕ} (A : DetOnlineAlg (Fin n)) (b K : ℕ) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (j : Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n),
      pmfExpect (permInstance σ (upperGraph n b K p hp)).edgePMF
        fun Z ↦ ((A.toOffline (permInstance σ (upperGraph n b K p hp))).matchCount
          (permInstance σ (upperGraph n b K p hp)) Z (σ j) : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- **Universal Lemma 3 (`lem:sbalserver` generalized to ALL online algorithms)**:
for EVERY deterministic online algorithm `A` on random-permutation `G_n^b(K, p)` with `K * p = b`,
the expected matches of rank-`j` server `σ(j)` satisfy
`E[S_j] ≤ min (∑_{i ≤ j} b / (n - i)) b = b * min (∑_{i ≤ j} 1 / (n - i)) 1`. -/
theorem lemma_online_server_bound {n : ℕ} (A : DetOnlineAlg (Fin n)) (b K : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hKp : (K : ℝ) * p = b) (j : Fin n) :
    avgRankMatches A b K p hp j ≤
      min (∑ i ∈ Finset.range (j.1 + 1), (b : ℝ) / ((n - i : ℕ) : ℝ)) (b : ℝ) := by
  let G0 := upperGraph n b K p hp
  let cardP : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hcardP_pos : 0 < cardP := Nat.cast_pos.mpr Fintype.card_pos
  -- Bound 1: trivially `≤ b` because every server has capacity `b`.
  have hle_b : avgRankMatches A b K p hp j ≤ (b : ℝ) := by
    unfold avgRankMatches
    rw [div_le_iff₀ hcardP_pos]
    calc ∑ σ : Equiv.Perm (Fin n),
            pmfExpect (permInstance σ G0).edgePMF
              (fun Z ↦ ((A.toOffline (permInstance σ G0)).matchCount
                (permInstance σ G0) Z (σ j) : ℝ))
        ≤ ∑ _σ : Equiv.Perm (Fin n), (b : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          calc pmfExpect (permInstance σ G0).edgePMF
                  (fun Z ↦ ((A.toOffline (permInstance σ G0)).matchCount
                    (permInstance σ G0) Z (σ j) : ℝ))
              ≤ pmfExpect (permInstance σ G0).edgePMF (fun _ ↦ (b : ℝ)) :=
                pmfExpect_mono _ fun Z ↦ by
                  have hcap := (A.toOffline (permInstance σ G0)).matchCount_le_cap
                    (permInstance σ G0) Z (σ j)
                  simpa [permInstance, G0, upperGraph] using
                    (Nat.cast_le (α := ℝ)).mpr hcap
            _ = (b : ℝ) := pmfExpect_const _ _
      _ = (b : ℝ) * cardP := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  -- Bound 2: sum over rounds `0 .. j` using permutation symmetry.
  let avgRoundRank (i j' : Fin n) : ℝ :=
    (∑ σ : Equiv.Perm (Fin n),
        pmfExpect (permInstance σ G0).edgePMF
          fun Z ↦ (serverRoundMatches (A.toOffline (permInstance σ G0))
            (permInstance σ G0) Z i (σ j') : ℝ)) / cardP
  -- Symmetry: for fixed round `i`, all ranks `j₁, j₂ ≥ i` have equal expected matches in round `i`.
  have hsymm (i j₁ j₂ : Fin n) (h₁ : i.1 ≤ j₁.1) (h₂ : i.1 ≤ j₂.1) :
      avgRoundRank i j₁ = avgRoundRank i j₂ := by
    unfold avgRoundRank
    congr 1
    let τ : Equiv.Perm (Fin n) := Equiv.swap j₁ j₂
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
    let G₁ := permInstance σ G0
    let G₂ := permInstance (σ * τ) G0
    have hpmf : G₁.edgePMF = G₂.edgePMF := BMatchingInstance.edgePMF_congr fun _ _ ↦ rfl
    rw [hpmf]
    refine pmfExpect_congr fun Z ↦ ?_
    congr 1
    unfold serverRoundMatches
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r.1 / K = i.1
    · have hN_pref : ∀ r' : Fin (n * K), r'.1 < r.1 + 1 → G₁.neighbors r' = G₂.neighbors r' := by
        intro r' hr'
        have hdiv_le : r'.1 / K ≤ i.1 := by
          have : r'.1 / K ≤ r.1 / K := Nat.div_le_div_right (Nat.le_of_lt_succ hr')
          omega
        ext s
        simp only [G₁, G₂, permInstance_neighbors, G0, upperGraph_neighbors,
          Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        have hτ (k : Fin n) : i.1 ≤ (τ k).1 ∨ τ k = k := by
          by_cases hkj₁ : k = j₁
          · left; subst hkj₁; simp [τ, h₂]
          · by_cases hkj₂ : k = j₂
            · left; subst hkj₂; simp [τ, h₁]
            · right; simp [τ, Equiv.swap_apply_of_ne_of_ne hkj₁ hkj₂]
        constructor
        · rintro ⟨k, hk, rfl⟩
          refine ⟨τ.symm k, ?_, by simp⟩
          rcases hτ k with hle | heq
          · simp only [τ, Equiv.symm_swap] at hle ⊢; omega
          · simp only [τ, Equiv.symm_swap] at heq ⊢; rw [heq]; exact hk
        · rintro ⟨k, hk, rfl⟩
          refine ⟨τ k, ?_, by simp⟩
          rcases hτ k with hle | heq
          · omega
          · rw [heq]; exact hk
      have hhist_eq : (A.toOffline G₁).runHistoryUpTo G₁ Z r.1 (Nat.le_of_lt r.2) =
          (A.toOffline G₂).runHistoryUpTo G₂ Z r.1 (Nat.le_of_lt r.2) :=
        A.runHistoryUpTo_congr_prefix (G₁ := G₁) (G₂ := G₂) rfl rfl (Nat.le_of_lt r.2)
          (fun r' hr' ↦ hN_pref r' (Nat.lt_succ_of_lt hr'))
          (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have hassign_eq : (A.toOffline G₁).assignmentAt G₁ Z r =
          (A.toOffline G₂).assignmentAt G₂ Z r := by
        have hlen : ((A.toOffline G₂).runHistoryUpTo G₂ Z r.1 (Nat.le_of_lt r.2)).length = r.1 :=
          (A.toOffline G₂).length_runHistoryUpTo G₂ Z r.1 _
        have henrich : DetOnlineAlg.enrichHist G₁
              ((A.toOffline G₂).runHistoryUpTo G₂ Z r.1 (Nat.le_of_lt r.2)) =
            DetOnlineAlg.enrichHist G₂
              ((A.toOffline G₂).runHistoryUpTo G₂ Z r.1 (Nat.le_of_lt r.2)) :=
          DetOnlineAlg.enrichHist_congr_prefix G₁ G₂ _ (by omega) (by omega)
            (fun m h₁ _ hm ↦ hN_pref ⟨m, h₁⟩ (Nat.lt_succ_of_lt (by simpa [hlen] using hm)))
            (fun _ _ _ _ _ ↦ rfl)
        have hNr : G₁.neighbors r = G₂.neighbors r := hN_pref r (Nat.lt_succ_self r.1)
        rw [DetOfflineAlg.assignmentAt_eq_admissibleStep,
          DetOfflineAlg.assignmentAt_eq_admissibleStep, hhist_eq]
        change admissibleStep G₁.cap (G₁.neighbors r) _
            (A.choose G₁.cap G₁.weight
              (DetOnlineAlg.enrichHist G₁
                ((A.toOffline G₂).runHistoryUpTo G₂ Z r.1 (Nat.le_of_lt r.2)))
              (G₁.neighbors r) (fun s ↦ G₁.prob s r)) =
          admissibleStep G₂.cap (G₂.neighbors r) _
            (A.choose G₂.cap G₂.weight
              (DetOnlineAlg.enrichHist G₂
                ((A.toOffline G₂).runHistoryUpTo G₂ Z r.1 (Nat.le_of_lt r.2)))
              (G₂.neighbors r) (fun s ↦ G₂.prob s r))
        rw [henrich, hNr]
        rfl
      have hσ_eq : (σ * τ) j₂ = σ j₁ := by simp [τ]
      simp only [hr, true_and]
      change (if (A.toOffline G₁).assignmentAt G₁ Z r = some (σ j₁) ∧ Z (σ j₁, r) = true
          then 1 else 0) =
        (if (A.toOffline G₂).assignmentAt G₂ Z r = some ((σ * τ) j₂) ∧ Z ((σ * τ) j₂, r) = true
          then 1 else 0)
      rw [hassign_eq, hσ_eq]
    · simp [hr]
  -- Total expected matches in round `i` is at most `K * p = b`.
  have hround_le (i : Fin n) : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1),
      avgRoundRank i k ≤ (b : ℝ) := by
    unfold avgRoundRank
    rw [← Finset.sum_div, div_le_iff₀ hcardP_pos]
    rw [Finset.sum_comm]
    calc ∑ σ : Equiv.Perm (Fin n),
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1),
              pmfExpect (permInstance σ G0).edgePMF
                (fun Z ↦ (serverRoundMatches (A.toOffline (permInstance σ G0))
                  (permInstance σ G0) Z i (σ k) : ℝ))
        ≤ ∑ _σ : Equiv.Perm (Fin n), (b : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [← pmfExpect_sum]
          let G₁ := permInstance σ G0
          let Ao := A.toOffline G₁
          have hsum_le (Z : Fin n × Fin (n * K) → Bool) :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1),
                (serverRoundMatches Ao G₁ Z i (σ k) : ℝ) ≤
              ∑ r ∈ Finset.univ.filter (fun r : Fin (n * K) ↦ r.1 / K = i.1),
                ∑ s : Fin n, (if Z (s, r) then (1 : ℝ) else 0) *
                  (if Ao.assignmentAt G₁ Z r = some s then (1 : ℝ) else 0) := by
            have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1),
                  (serverRoundMatches Ao G₁ Z i (σ k) : ℝ) ≤
                ∑ s : Fin n, (serverRoundMatches Ao G₁ Z i s : ℝ) := by
              have hinj : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1),
                  σ k ∈ (Finset.univ : Finset (Fin n)) := fun _ _ ↦ Finset.mem_univ _
              calc ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1),
                      (serverRoundMatches Ao G₁ Z i (σ k) : ℝ)
                  = ∑ s ∈ (Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1)).image σ,
                      (serverRoundMatches Ao G₁ Z i s : ℝ) :=
                    (Finset.sum_image (f := fun s ↦ (serverRoundMatches Ao G₁ Z i s : ℝ))
                      fun _ _ _ _ h ↦ σ.injective h).symm
                _ ≤ ∑ s : Fin n, (serverRoundMatches Ao G₁ Z i s : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun _ _ _ ↦ Nat.cast_nonneg _)
            refine le_trans h1 ?_
            unfold serverRoundMatches
            simp_rw [Nat.cast_sum]
            rw [Finset.sum_comm, Finset.sum_filter]
            refine Finset.sum_le_sum fun r _ ↦ ?_
            by_cases hr : r.1 / K = i.1
            · simp only [hr, true_and, ↓reduceIte]
              refine Finset.sum_le_sum fun s _ ↦ ?_
              by_cases ha : Ao.assignmentAt G₁ Z r = some s <;> cases Z (s, r) <;> simp [ha]
            · simp [hr]
          calc pmfExpect G₁.edgePMF (fun Z ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1),
                  (serverRoundMatches Ao G₁ Z i (σ k) : ℝ))
              ≤ pmfExpect G₁.edgePMF (fun Z ↦
                  ∑ r ∈ Finset.univ.filter (fun r : Fin (n * K) ↦ r.1 / K = i.1),
                    ∑ s : Fin n, (if Z (s, r) then (1 : ℝ) else 0) *
                      (if Ao.assignmentAt G₁ Z r = some s then (1 : ℝ) else 0)) :=
                pmfExpect_mono _ hsum_le
            _ = ∑ r ∈ Finset.univ.filter (fun r : Fin (n * K) ↦ r.1 / K = i.1),
                  ∑ s : Fin n, p * pmfExpect G₁.edgePMF
                    (fun Z ↦ if Ao.assignmentAt G₁ Z r = some s then (1 : ℝ) else 0) := by
                rw [pmfExpect_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [pmfExpect_sum]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                have hind : ∀ (z : Fin n × Fin (n * K) → Bool) (ok : Bool),
                    (if Ao.assignmentAt G₁ (Function.update z (s, r) ok) r = some s
                      then (1 : ℝ) else 0) =
                    (if Ao.assignmentAt G₁ z r = some s then (1 : ℝ) else 0) := by
                  intro z ok
                  have hEq := Ao.assignmentAt_congr_lt G₁ r
                    (Z₁ := Function.update z (s, r) ok) (Z₂ := z) fun s' r' hr' ↦ by
                      have hne : (s', r') ≠ (s, r) := fun h ↦
                        (ne_of_lt hr') (congrArg Fin.val (congrArg Prod.snd h))
                      exact Function.update_of_ne hne ok z
                  rw [hEq]
                have hcoord := pmfExpect_pi_coord_mul
                  (p := fun e : Fin n × Fin (n * K) ↦
                    bernoulliReal (G₁.prob e.1 e.2) (G₁.prob_mem_Icc e.1 e.2))
                  (s, r) (fun Z ↦ if Ao.assignmentAt G₁ Z r = some s then (1 : ℝ) else 0) hind
                rw [← G₁.edgePMF_eq_pi] at hcoord
                simpa only [toReal_bernoulliReal_true, G₁, permInstance_prob, G0, upperGraph_prob]
                  using hcoord
            _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (n * K) ↦ r.1 / K = i.1), p := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                rw [← Finset.mul_sum, ← pmfExpect_sum]
                calc p * pmfExpect G₁.edgePMF
                        (fun Z ↦ ∑ s : Fin n, if Ao.assignmentAt G₁ Z r = some s
                          then (1 : ℝ) else 0)
                    ≤ p * pmfExpect G₁.edgePMF (fun _ ↦ (1 : ℝ)) := by
                      refine mul_le_mul_of_nonneg_left (pmfExpect_mono _ fun Z ↦ ?_) hp.1
                      cases hc : Ao.assignmentAt G₁ Z r with
                      | none => simp
                      | some s₀ =>
                        simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ,
                          ↓reduceIte, le_refl]
                  _ = p := by rw [pmfExpect_const, mul_one]
            _ ≤ (b : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← hKp]
                refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hp.1
                by_cases hK0 : K = 0
                · subst hK0
                  have : (Finset.univ.filter (fun r : Fin (n * 0) ↦ r.1 / 0 = i.1)).card = 0 := by
                    simp
                  omega
                · have hsub : (Finset.univ.filter (fun r : Fin (n * K) ↦ r.1 / K = i.1)) ⊆
                      Finset.univ.image (fun t : Fin K ↦ (⟨i.1 * K + t.1, by
                        have hi : i.1 + 1 ≤ n := i.2
                        have ht : t.1 < K := t.2
                        nlinarith⟩ : Fin (n * K))) := by
                    intro r hr
                    have hdiv : r.1 / K = i.1 := (Finset.mem_filter.mp hr).2
                    refine Finset.mem_image.mpr ⟨⟨r.1 % K, Nat.mod_lt _ (Nat.pos_of_ne_zero hK0)⟩,
                      Finset.mem_univ _, Fin.ext ?_⟩
                    have hdm := Nat.div_add_mod r.1 K
                    rw [hdiv, mul_comm] at hdm
                    exact hdm
                  exact le_trans (Finset.card_le_card hsub)
                    (le_trans Finset.card_image_le (by simp))
      _ = (b : ℝ) * cardP := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  -- Deduce per-round per-rank bound `avgRoundRank i j ≤ b / (n - i)` for `i ≤ j`.
  have hround_rank_le (i : Fin n) (hij : i.1 ≤ j.1) :
      avgRoundRank i j ≤ (b : ℝ) / ((n - i.1 : ℕ) : ℝ) := by
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1)).card = n - i.1 := by
      let e : Fin (n - i.1) ≃ { k : Fin n // i.1 ≤ k.1 } :=
        { toFun := fun t ↦ ⟨⟨i.1 + t.1, by omega⟩, Nat.le_add_right _ _⟩
          invFun := fun k ↦ ⟨k.1.1 - i.1, by omega⟩
          left_inv := fun t ↦ Fin.ext (by simp)
          right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.ext (by dsimp only; omega)) }
      rw [← Fintype.card_coe]
      simpa using Fintype.card_congr e.symm
    have hpos : (0 : ℝ) < ((n - i.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hpos]
    have hconst : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1), avgRoundRank i k =
        avgRoundRank i j * ((n - i.1 : ℕ) : ℝ) := by
      have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1), avgRoundRank i k =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1), avgRoundRank i j :=
        Finset.sum_congr rfl fun k hk ↦ hsymm i k j (Finset.mem_filter.mp hk).2 hij
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    exact hround_le i
  -- Server `σ j` is only adjacent to requests in rounds `i ≤ j`, so its matches sum over `0 .. j`.
  have hle_sum : avgRankMatches A b K p hp j ≤
      ∑ i ∈ Finset.range (j.1 + 1), (b : ℝ) / ((n - i : ℕ) : ℝ) := by
    have hsplit : avgRankMatches A b K p hp j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1), avgRoundRank i j := by
      unfold avgRankMatches avgRoundRank
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← pmfExpect_sum]
      refine pmfExpect_congr fun Z ↦ ?_
      set G₁ := permInstance σ G0
      set Ao := A.toOffline G₁
      rw [Ao.matchCount_eq_sum G₁ Z (σ j), Nat.cast_sum]
      unfold serverRoundMatches
      simp_rw [Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hcond : Ao.assignmentAt G₁ Z r = some (σ j) ∧ Z (σ j, r) = true
      · have hmem : σ j ∈ G₁.neighbors r := Ao.assignmentAt_mem_neighbors G₁ Z hcond.1
        have hr_le : r.1 / K ≤ j.1 := by
          simp only [G₁, permInstance_neighbors, G0, upperGraph_neighbors,
            Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.coe_toEmbedding] at hmem
          rcases hmem with ⟨k, hk, hσ⟩
          have hkj : k = j := σ.injective hσ
          subst hkj
          exact hk
        have hr_lt : r.1 / K < n := lt_of_le_of_lt hr_le j.2
        let i₀ : Fin n := ⟨r.1 / K, hr_lt⟩
        rw [Finset.sum_eq_single i₀]
        · simp [i₀, hcond]
        · intro i _ hne
          have hne' : r.1 / K ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [hne']
        · intro hi₀
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hr_le⟩) hi₀
      · simp only [hcond, ↓reduceIte, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hsplit]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1), avgRoundRank i j
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1),
            (b : ℝ) / ((n - i.1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ hround_rank_le i (Finset.mem_filter.mp hi).2
      _ = ∑ i ∈ Finset.range (j.1 + 1), (b : ℝ) / ((n - i : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
          · have hm_le : m ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact ⟨⟨m, lt_of_le_of_lt hm_le j.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_le⟩, rfl⟩
  exact le_min hle_sum hle_b

/-- **Lemma 3 (`lem:sbalserver`)**: instantiation of `lemma_online_server_bound` to
`stochasticBalanceMinLoad`. -/
theorem lemma_sbalserver {n : ℕ} (b K : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hKp : (K : ℝ) * p = b)
    (j : Fin n) :
    avgRankMatches (stochasticBalanceMinLoad (S := Fin n)) b K p hp j ≤
      (b : ℝ) * min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 := by
  have h := lemma_online_server_bound (stochasticBalanceMinLoad (S := Fin n)) b K hp hKp j
  have hmul : min (∑ i ∈ Finset.range (j.1 + 1), (b : ℝ) / ((n - i : ℕ) : ℝ)) (b : ℝ) =
      (b : ℝ) * min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg b), mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hmul]
  exact h

/-- Combinatorial core of **Lemma 4 (`lem:sbal`)**:
`∑_{j = 1}^n min(∑_{i = 1}^j 1 / (n - i + 1), 1) ≤ ⌈(1 - 1/e)(n + 1)⌉` for all `n ≥ 1`. -/
theorem waterFilling_sum_le_ceil {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 ≤
      (⌈(1 - Real.exp (-1)) * (n + 1 : ℝ)⌉₊ : ℝ) := by
  set c : ℝ := 1 - Real.exp (-1)
  set k : ℕ := ⌈c * (n + 1 : ℝ)⌉₊
  have hc_pos : 0 < c := by
    have : Real.exp (-1 : ℝ) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    linarith
  have hk_ge : c * (n + 1 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by
      have he : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        linarith
      have h2 : (1 : ℝ) ≤ c * ((1 : ℕ) + 1 : ℝ) := by
        simp only [Nat.cast_one]
        linarith
      linarith
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Finset.sum_range_one, Nat.sub_zero,
      Nat.cast_one, div_one, min_self]
    exact h1
  · have hn2 : 2 ≤ n := by omega
    have hk_le_n : k ≤ n := by
      refine Nat.ceil_le.mpr ?_
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hmul : (1 - (Real.exp 1)⁻¹) * (n + 1 : ℝ) ≤ (n : ℝ) := by
        have hstep : (Real.exp 1 - 1) * (n + 1 : ℝ) ≤ (n : ℝ) * Real.exp 1 := by
          have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
          have h5 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          nlinarith
        have hdiv := (div_le_iff₀ he_pos).mpr hstep
        have heq : (1 - (Real.exp 1)⁻¹) * (n + 1 : ℝ) =
            (Real.exp 1 - 1) * (n + 1 : ℝ) / Real.exp 1 := by
          field_simp
        rw [heq]
        exact hdiv
      simpa only [c, Real.exp_neg] using hmul
    have hk_pos : 1 ≤ k := by
      have hpos : 0 < c * (n + 1 : ℝ) := mul_pos hc_pos (by positivity)
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    -- Lower bound the tail harmonic sum `∑_{i=0}^{k-1} 1/(n - i) ≥ 1`.
    have hharm_ge_one : (1 : ℝ) ≤ ∑ i ∈ Finset.range k, (1 : ℝ) / ((n - i : ℕ) : ℝ) := by
      have hshift : ∑ i ∈ Finset.range k, (1 : ℝ) / ((n - i : ℕ) : ℝ) =
          ∑ m ∈ Finset.Ico (n - k + 1) (n + 1), (1 : ℝ) / (m : ℝ) := by
        refine Finset.sum_bij (fun i _ ↦ n - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
        · have hi' := Finset.mem_range.mp hi
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · have h₁ := Finset.mem_range.mp hi₁
          have h₂ := Finset.mem_range.mp hi₂
          omega
        · have ⟨hm₁, hm₂⟩ := Finset.mem_Ico.mp hm
          exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hshift]
      have hterm (m : ℕ) (hm : 1 ≤ m) :
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        rw [← Real.log_div (by positivity) hmpos.ne']
        have hle := Real.log_le_sub_one_of_pos hpos
        have heq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (1 : ℝ) / (m : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have htelesc : Real.log ((n + 1 : ℕ) : ℝ) - Real.log ((n - k + 1 : ℕ) : ℝ) ≤
          ∑ m ∈ Finset.Ico (n - k + 1) (n + 1), (1 : ℝ) / (m : ℝ) := by
        have hsum_log : ∑ m ∈ Finset.Ico (n - k + 1) (n + 1),
              (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
            Real.log ((n + 1 : ℕ) : ℝ) - Real.log ((n - k + 1 : ℕ) : ℝ) :=
          Finset.sum_Ico_sub (fun m ↦ Real.log (m : ℝ)) (by omega)
        rw [← hsum_log]
        exact Finset.sum_le_sum fun m hm ↦ hterm m (by have := (Finset.mem_Ico.mp hm).1; omega)
      have hlog_ge : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log ((n - k + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Real.log_div hpos2.ne' hpos1.ne', Real.le_log_iff_exp_le (div_pos hpos2 hpos1),
          le_div_iff₀ hpos1]
        have hcast : ((n - k + 1 : ℕ) : ℝ) = (n + 1 : ℝ) - (k : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub hk_le_n, Nat.cast_one]
          ring
        rw [hcast]
        have hmul : (n + 1 : ℝ) - (k : ℝ) ≤ Real.exp (-1 : ℝ) * (n + 1 : ℝ) := by
          simp only [c] at hk_ge
          linarith
        calc Real.exp 1 * ((n + 1 : ℝ) - (k : ℝ))
            ≤ Real.exp 1 * (Real.exp (-1 : ℝ) * (n + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_pos 1).le
          _ = ((n + 1 : ℕ) : ℝ) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
              push_cast; rfl
      linarith
    -- Split the sum over `j : Fin n` at `k` and apply Fubini.
    have hsplit : ∑ j : Fin n,
          min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 ≤
        (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) +
          ((n - k : ℕ) : ℝ) := by
      have hrew : ∑ j : Fin n,
            min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 =
          ∑ j ∈ Finset.range n,
            min (∑ i ∈ Finset.range (j + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 :=
        Fin.sum_univ_eq_sum_range
          (fun j ↦ min (∑ i ∈ Finset.range (j + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1) n
      rw [hrew, ← Finset.sum_range_add_sum_Ico _ hk_le_n]
      refine add_le_add (Finset.sum_le_sum fun j _ ↦ min_le_left _ _) ?_
      calc ∑ j ∈ Finset.Ico k n,
              min (∑ i ∈ Finset.range (j + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1
          ≤ ∑ _j ∈ Finset.Ico k n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ min_le_right _ _
        _ = ((n - k : ℕ) : ℝ) := by simp
    have hfubini : ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1),
          (1 : ℝ) / ((n - i : ℕ) : ℝ) =
        ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
      have hinner (j : ℕ) (hj : j < k) :
          ∑ i ∈ Finset.range (j + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ) =
          ∑ i ∈ Finset.range k, if i ≤ j then (1 : ℝ) / ((n - i : ℕ) : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
      calc ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)
          = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range k,
              if i ≤ j then (1 : ℝ) / ((n - i : ℕ) : ℝ) else 0 :=
            Finset.sum_congr rfl fun j hj ↦ hinner j (Finset.mem_range.mp hj)
        _ = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
              if i ≤ j then (1 : ℝ) / ((n - i : ℕ) : ℝ) else 0 := Finset.sum_comm
        _ = ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hik : i < k := Finset.mem_range.mp hi
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.filter (fun j ↦ i ≤ j) (Finset.range k)).card = k - i := by
              have hset : Finset.filter (fun j ↦ i ≤ j) (Finset.range k) = Finset.Ico i k := by
                ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
              rw [hset, Nat.card_Ico]
            rw [hcard]
            ring
    calc ∑ j : Fin n, min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1
        ≤ (∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) + ((n - k : ℕ) : ℝ) := by
          rw [← hfubini]; exact hsplit
      _ ≤ (∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) +
            ((n - k : ℕ) : ℝ) * ∑ i ∈ Finset.range k, (1 : ℝ) / ((n - i : ℕ) : ℝ) := by
          gcongr
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hharm_ge_one (Nat.cast_nonneg (n - k))
      _ = ∑ i ∈ Finset.range k, (1 : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          have hin : i < n := lt_of_lt_of_le hik hk_le_n
          have hpos : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hadd : ((k - i : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (k - i) + (n - k) = n - i)
          field_simp [hpos]
          linarith
      _ = (k : ℝ) := by simp

/-- **Universal Lemma 4 (`lem:sbal` generalized to ALL randomized online algorithms)**:
on random-permutation `G_n^b(K, p)` with `K * p = b`, every randomized online algorithm `μ` has
average expected matches at most `⌈(1 - 1/e)(n + 1)⌉ * b`. -/
theorem lemma_online_total_bound {n b K : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hKp : (K : ℝ) * p = b) (μ : RandOnlineAlg (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), μ.expectedReward (permInstance σ (upperGraph n b K p hp))) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (⌈(1 - Real.exp (-1)) * (n + 1 : ℝ)⌉₊ : ℝ) * (b : ℝ) := by
  let G0 := upperGraph n b K p hp
  have hdet (A : DetOnlineAlg (Fin n)) :
      (∑ σ : Equiv.Perm (Fin n), A.expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        (⌈(1 - Real.exp (-1)) * (n + 1 : ℝ)⌉₊ : ℝ) * (b : ℝ) := by
    have hsum_eq : (∑ σ : Equiv.Perm (Fin n), A.expectedReward (permInstance σ G0)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        ∑ j : Fin n, avgRankMatches A b K p hp j := by
      unfold avgRankMatches
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [DetOnlineAlg.expectedReward_eq_toOffline, DetOfflineAlg.expectedReward_eq_pmfExpect]
      simp_rw [DetOfflineAlg.totalReward_eq_sum]
      rw [← pmfExpect_sum]
      refine pmfExpect_congr fun Z ↦ ?_
      refine (Fintype.sum_equiv σ _ _ fun j ↦ ?_).symm
      simp [G0]
    rw [hsum_eq]
    calc ∑ j : Fin n, avgRankMatches A b K p hp j
        ≤ ∑ j : Fin n,
            (b : ℝ) * min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h := lemma_online_server_bound A b K hp hKp j
          have hmul : min (∑ i ∈ Finset.range (j.1 + 1), (b : ℝ) / ((n - i : ℕ) : ℝ)) (b : ℝ) =
              (b : ℝ) * min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 := by
            rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg b), mul_one, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [← hmul]
          exact h
      _ = (b : ℝ) * ∑ j : Fin n,
            min (∑ i ∈ Finset.range (j.1 + 1), (1 : ℝ) / ((n - i : ℕ) : ℝ)) 1 := by
          rw [← Finset.mul_sum]
      _ ≤ (b : ℝ) * (⌈(1 - Real.exp (-1)) * (n + 1 : ℝ)⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left (waterFilling_sum_le_ceil hn) (Nat.cast_nonneg b)
      _ = (⌈(1 - Real.exp (-1)) * (n + 1 : ℝ)⌉₊ : ℝ) * (b : ℝ) := mul_comm _ _
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ν : PMF (Equiv.Perm (Fin n)) :=
    PMF.ofFintype (fun _ ↦ (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard_ne
        (ENNReal.natCast_ne_top _)])
  have hν (f : Equiv.Perm (Fin n) → ℝ) :
      pmfExpect ν f = (∑ σ, f σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    simp only [pmfExpect_eq_sum, ν, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div, ← Finset.sum_div]
  rw [← hν]
  exact RandOnlineAlg.avg_expectedReward_le ν (fun σ ↦ permInstance σ G0)
    (fun A ↦ by rw [hν]; exact hdet A) μ

/-- **Lemma 4 (`lem:sbal`)**: normalized expected-match upper bound for `StochasticBalance`
(and every randomized online algorithm), together with convergence to `1 - 1/e` as `n → ∞`. -/
theorem lemma_sbal {n b K : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hKp : (K : ℝ) * p = b) :
    ((∑ σ : Equiv.Perm (Fin n),
        (stochasticBalanceMinLoad (S := Fin n)).expectedReward
          (permInstance σ (upperGraph n b K p hp))) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) / ((n : ℝ) * (b : ℝ)) ≤
      ((⌈(1 - Real.exp (-1)) * (n + 1 : ℝ)⌉₊ : ℝ) * (b : ℝ)) / ((n : ℝ) * (b : ℝ)) := by
  have hnb : (0 : ℝ) < (n : ℝ) * (b : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega))
  exact div_le_div_of_nonneg_right
    (by simpa only [RandOnlineAlg.expectedReward_pure] using
      lemma_online_total_bound hn hp hKp (PMF.pure stochasticBalanceMinLoad))
    hnb.le

/-- Limit of the Lemma 4 upper-bound ratio `⌈(1 - 1/e)(n + 1)⌉ / n → 1 - 1/e` as `n → ∞`. -/
theorem tendsto_lemma_sbal_bound :
    Tendsto (fun n : ℕ ↦ (⌈(1 - Real.exp (-1)) * (n + 1 : ℝ)⌉₊ : ℝ) / (n : ℝ))
      atTop (𝓝 (1 - Real.exp (-1))) := by
  set c : ℝ := 1 - Real.exp (-1)
  have hc_nonneg : 0 ≤ c := by
    have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hlow : Tendsto (fun n : ℕ ↦ c * ((n + 1 : ℝ) / (n : ℝ))) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hcongr : (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnR]
    simpa only [mul_one] using (h1.congr' hcongr.symm).const_mul c
  have hhigh : Tendsto (fun n : ℕ ↦ c * ((n + 1 : ℝ) / (n : ℝ)) + (1 : ℝ) / (n : ℝ))
      atTop (𝓝 c) := by
    simpa only [add_zero] using hlow.add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hnpos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (⌈c * (n + 1 : ℝ)⌉₊ : ℝ) ≤ c * (n + 1 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hc_nonneg (by positivity))).le
    have hdiv := div_le_div_of_nonneg_right hlt hnpos.le
    rw [add_div, mul_div_assoc] at hdiv
    exact hdiv

end Papers.arxiv_2411_16947
