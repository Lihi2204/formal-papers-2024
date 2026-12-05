module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan
   Zhang, Ben Fisch, Benjamin Livshits, "$Prooφ$: A ZKP Market Mechanism", arXiv:2404.06495,
   https://arxiv.org/abs/2404.06495. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06495.CoreMechanism
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Capacity Misreporting and Sybil Analysis (Propositions 4–6)

This module formalizes Sections 5.2–5.4 of *"$Proo\varphi$: A ZKP Market Mechanism"*
(`arXiv:2404.06495`, `main.tex:585-673`):

* **Proposition 4** (`prop:capacity-misreport-fail`, `main.tex:604-608`): underreporting capacity
  always risks strictly lower utility under some honest market bids.
* **Proposition 5** (`prop:prover-sybil-user`, `main.tex:634-637`): we prove both a counterexample
  to the unrestricted literal statement (when all Sybil user bids are at most the prover's unit
  cost, e.g. `0` or `5 < 10`), the exact characterization that such low Sybil bids are never
  profitable, and the sharp repair that whenever at least one Sybil user bid exceeds the prover's
  unit cost (necessary for profitability), there exist honest bids causing strictly lower utility.
* **Proposition 6** (`prop:sybil-good`, `main.tex:668-672`): we prove a counterexample to the
  unrestricted literal statement (an already-allocated prover splitting its capacity can profit
  while strictly reducing classical social welfare, user utility, and non-attacker utility — which
  also refutes `IsProverSybilProof prooPhiMechanism`), together with the sharp repair that when an
  initially unallocated prover profits from splitting, classical social welfare strictly increases
  and every user and other prover weakly improves.

We also provide reusable monotone/antitone ranking and threshold-cutoff evaluation lemmas used here
and in `Collusion.lean`.

## Main results

* `proverRank_eq_val_of_monotone`, `userRank_eq_val_of_antitone`: exact rank evaluation on sorted
  profiles.
* `allocProverCount_threshold_eq`: threshold-cutoff market evaluation lemma.
* `capacity_misreport_can_lose`: Proposition 4 (`prop:capacity-misreport-fail`).
* `prover_sybil_user_unprofitable_of_le_cost`, `prover_sybil_user_counterexample`,
  `prover_sybil_user_can_lose`: Proposition 5 (`prop:prover-sybil-user`) characterization,
  counterexample, and sharp repair.
* `prover_sybil_welfare_counterexample`, `prooPhi_not_isProverSybilProof`,
  `prover_sybil_unallocated_welfare_increases`: Proposition 6 (`prop:sybil-good`) counterexample
  and sharp repair.
-/

public section

namespace Papers.arxiv_2404_06495

open Cslib.GameTheory.SingleParameter
open Cslib.GameTheory.SingleParameter.MultiUnit

/-! ### Reusable Sorted-Profile and Threshold-Cutoff Helpers -/

/-- If `users : Fin n → ℝ` is antitone (nonincreasing), then `userRank users i = i.val`. -/
theorem userRank_eq_val_of_antitone {n : ℕ} {users : Fin n → ℝ} (hanti : Antitone users)
    (i : Fin n) : userRank users i = i.val := by
  classical
  rw [userRank_eq_rank, MultiUnit.rank_def]
  have hfilt : (Finset.univ.filter fun j : Fin n => MultiUnit.Beats users j i) =
      Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, MultiUnit.Beats]
    constructor
    · rintro (hlt | ⟨_, hji⟩)
      · by_contra hge
        push Not at hge
        have : users j ≤ users i := hanti hge
        linarith
      · exact hji
    · intro hlt
      have hle : users i ≤ users j := hanti hlt.le
      rcases hle.lt_or_eq with hlt' | heq
      · exact Or.inl hlt'
      · exact Or.inr ⟨heq, hlt⟩
  rw [hfilt]
  have hcard : (Finset.univ.filter fun j : Fin n => j.val < i.val).card = i.val := by
    have hbij : (Finset.univ.filter fun j : Fin n => j.val < i.val).image Fin.val =
        Finset.range i.val := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hm; exact ⟨⟨m, hm.trans i.isLt⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  exact hcard

/-- If `users : Fin n → ℝ` is antitone and `r < n`, then `feeAtRank users r = users ⟨r, hr⟩`. -/
theorem feeAtRank_eq_of_antitone {n : ℕ} {users : Fin n → ℝ} (hanti : Antitone users)
    {r : ℕ} (hr : r < n) : feeAtRank users r = users ⟨r, hr⟩ :=
  feeAtRank_eq_of_rank (userRank_eq_val_of_antitone hanti ⟨r, hr⟩)

/-- For a constant user bid profile `fun _ => v`, every valid rank `r < n` has fee `v`. -/
theorem feeAtRank_const {n : ℕ} (v : ℝ) {r : ℕ} (hr : r < n) :
    feeAtRank (fun _ : Fin n => v) r = v :=
  feeAtRank_eq_of_antitone (fun _ _ _ => le_rfl) hr

/-- If prover costs are nondecreasing (`Monotone`), then `proverRank provers j = j.val`. -/
theorem proverRank_eq_val_of_monotone {N : ℕ} {provers : Fin N → ProverBid}
    (hmono : Monotone fun k => (provers k).cost) (j : Fin N) :
    proverRank provers j = j.val := by
  have hanti : Antitone fun k : Fin N => -(provers k).cost := fun a b hab =>
    neg_le_neg (hmono hab)
  rw [proverRank_eq_rank, ← userRank_eq_rank]
  exact userRank_eq_val_of_antitone hanti j

/-- If prover costs are nondecreasing and `r < N`, then
`costAtRank provers r = (provers ⟨r, hr⟩).cost`. -/
theorem costAtRank_eq_of_monotone {N : ℕ} {provers : Fin N → ProverBid}
    (hmono : Monotone fun k => (provers k).cost) {r : ℕ} (hr : r < N) :
    costAtRank provers r = (provers ⟨r, hr⟩).cost :=
  costAtRank_eq_of_rank (proverRank_eq_val_of_monotone hmono ⟨r, hr⟩)

/-- Cumulative capacity of a cost-sorted prover profile is the prefix sum over `k.val < m`. -/
theorem cumCap_eq_of_monotone {N : ℕ} {provers : Fin N → ProverBid}
    (hmono : Monotone fun k => (provers k).cost) (m : ℕ) :
    cumCap provers m =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < m), (provers k).capacity := by
  classical
  rw [cumCap_eq_sum]
  congr 1
  ext k
  simp [proverRank_eq_val_of_monotone hmono k]

/-- **Threshold-cutoff ranking lemma**: if prover `k₁` has cost `t` and every other prover has cost
strictly below `t` or strictly above `t`, then `k₁`'s rank is the exact count `L` of provers with
cost `< t`, and the provers of rank `< L` are precisely those with cost `< t`. -/
theorem threshold_proverRank_props {N : ℕ} {provers : Fin N → ProverBid} {k₁ : Fin N} {t : ℝ}
    (hk₁ : (provers k₁).cost = t)
    (hsep : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < t ∨ t < (provers k).cost) :
    let _ : DecidablePred (fun k : Fin N => (provers k).cost < t) := Classical.decPred _
    let L := (Finset.univ.filter fun k : Fin N => (provers k).cost < t).card
    proverRank provers k₁ = L ∧
    costAtRank provers L = t ∧
    (∀ k : Fin N, proverRank provers k < L ↔ (provers k).cost < t) ∧
    cumCap provers L =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => (provers k).cost < t), (provers k).capacity := by
  classical
  set Slt := Finset.univ.filter fun k : Fin N => (provers k).cost < t
  have hrank_k₁ : proverRank provers k₁ = Slt.card := by
    rw [proverRank_eq_rank, MultiUnit.rank_def]
    congr 1
    ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, MultiUnit.Beats]
    constructor
    · rintro (hlt | ⟨heq, hlt⟩)
      · linarith
      · have hne : k ≠ k₁ := ne_of_lt hlt
        rcases hsep k hne with h1 | h2 <;> linarith
    · intro hlt
      exact Or.inl (by linarith)
  have hcost : costAtRank provers Slt.card = t := by
    rw [costAtRank_eq_of_rank hrank_k₁, hk₁]
  have hlt_iff : ∀ k : Fin N, proverRank provers k < Slt.card ↔ (provers k).cost < t := by
    intro k
    rw [← hrank_k₁, proverRank_lt_iff, hk₁]
    constructor
    · rintro (h | ⟨heq, hlt⟩)
      · exact h
      · rcases hsep k (ne_of_lt hlt) with h1 | h2 <;> linarith
    · intro h; exact Or.inl h
  have hcap : cumCap provers Slt.card = ∑ k ∈ Slt, (provers k).capacity := by
    rw [cumCap_eq_sum]
    congr 1
    ext k
    simp [hlt_iff, Slt]
  exact ⟨hrank_k₁, hcost, hlt_iff, hcap⟩

/-- **Threshold-cutoff allocation lemma**: in a threshold-separated prover profile where every
prover with cost `> t` actually has cost `> v`, and every user fee is `≤ v`, the clearing count
`\ell` is at most `L = |{k | cost k < t}|`, and equals `L` whenever `cumCap L < n` and
`t ≤ feeAtRank users (cumCap L)`. -/
theorem allocProverCount_threshold_le {n N : ℕ} {users : Fin n → ℝ} {provers : Fin N → ProverBid}
    {k₁ : Fin N} {t v : ℝ} (hk₁ : (provers k₁).cost = t)
    (hsep : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < t ∨ v < (provers k).cost)
    (htv : t ≤ v) (husers : ∀ i : Fin n, users i ≤ v) :
    let _ : DecidablePred (fun k : Fin N => (provers k).cost < t) := Classical.decPred _
    allocProverCount users provers ≤
      (Finset.univ.filter fun k : Fin N => (provers k).cost < t).card := by
  classical
  have hsep' : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < t ∨ t < (provers k).cost := fun k hk =>
    (hsep k hk).imp id (lt_of_le_of_lt htv)
  obtain ⟨hrk₁, _, hlt_iff, _⟩ := threshold_proverRank_props hk₁ hsep'
  set L := (Finset.univ.filter fun k : Fin N => (provers k).cost < t).card
  refine allocProverCount_le_of_not_feasible fun r hrL hfr => ?_
  obtain ⟨k, hk⟩ := exists_proverRank_eq provers hfr.1
  have hkne : k ≠ k₁ := fun h => by subst h; omega
  have hk_not_lt : ¬ (provers k).cost < t := fun hlt => by
    have := (hlt_iff k).2 hlt
    omega
  have hk_gt : v < (provers k).cost := (hsep k hkne).resolve_left hk_not_lt
  obtain ⟨i, hi⟩ := exists_userRank_eq users hfr.2.1
  have hcost_eq : costAtRank provers r = (provers k).cost := costAtRank_eq_of_rank hk
  have hfee_eq : feeAtRank users (cumCap provers r) = users i := feeAtRank_eq_of_rank hi
  have := hfr.2.2
  have := husers i
  linarith

/-- Equality case of `allocProverCount_threshold_le`. -/
theorem allocProverCount_threshold_eq {n N : ℕ} {users : Fin n → ℝ} {provers : Fin N → ProverBid}
    {k₁ : Fin N} {t v : ℝ} (hk₁ : (provers k₁).cost = t)
    (hsep : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < t ∨ v < (provers k).cost)
    (htv : t ≤ v) (husers : ∀ i : Fin n, users i ≤ v)
    (hcap_lt : cumCap provers
      ((@Finset.filter _ (fun k : Fin N => (provers k).cost < t)
        (Classical.decPred _) Finset.univ).card) < n)
    (hfee_ge : t ≤ feeAtRank users (cumCap provers
      ((@Finset.filter _ (fun k : Fin N => (provers k).cost < t)
        (Classical.decPred _) Finset.univ).card))) :
    let _ : DecidablePred (fun k : Fin N => (provers k).cost < t) := Classical.decPred _
    allocProverCount users provers =
      (Finset.univ.filter fun k : Fin N => (provers k).cost < t).card := by
  classical
  have hsep' : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < t ∨ t < (provers k).cost := fun k hk =>
    (hsep k hk).imp id (lt_of_le_of_lt htv)
  obtain ⟨hrk₁, hcostL, _, _⟩ := threshold_proverRank_props hk₁ hsep'
  set L := (Finset.univ.filter fun k : Fin N => (provers k).cost < t).card
  have hle : allocProverCount users provers ≤ L :=
    allocProverCount_threshold_le hk₁ hsep htv husers
  have hL_lt : L < N := hrk₁ ▸ proverRank_lt provers k₁
  have hfeas : IsFeasibleIndex users provers L := by
    refine ⟨hL_lt, ?_, ?_⟩
    · convert hcap_lt using 2
    · rw [hcostL]; convert hfee_ge using 3
  exact le_antisymm hle (le_allocProverCount_of_feasible hfeas)

/-! ### Proposition 4: Misreporting Capacity (`prop:capacity-misreport-fail`) -/

/-- **Proposition 4 (`prop:capacity-misreport-fail`, `main.tex:604-608`)**:
Whenever prover `j : Fin N` with `j.val + 1 < N` (1-indexed `j < N`), true capacity `s_j`, and
nonnegative true cost `p_j` submits a smaller capacity bid `s_j' < s_j` (and any cost bid `p_j'`),
there exist nonnegative honest bids for all other provers (with positive capacities, placing `j`
at sorted rank `j.val < N - 1`) and nonnegative honest user bids under which prover `j` receives
strictly lower utility than if it had bid honestly. -/
theorem capacity_misreport_can_lose {N : ℕ} (j : Fin N) (hj : j.val + 1 < N)
    {s s' : ℕ} (hs' : s' < s) {p p' : ℝ} (hp : 0 ≤ p) :
    ∃ (n : ℕ) (users : Fin n → ℝ) (provers : Fin N → ProverBid),
      (∀ i, 0 ≤ users i) ∧
      (∀ k, k ≠ j → 1 ≤ (provers k).capacity ∧ 0 ≤ (provers k).cost) ∧
      provers j = ⟨s, p⟩ ∧
      proverRank provers j = j.val ∧
      outcomeProverUtility
        (prooPhiOutcome users (Function.update provers j ⟨s', p'⟩)) j p <
      outcomeProverUtility (prooPhiOutcome users provers) j p := by
  classical
  -- Construct `n = j.val + s + 1` users all with fee `p + 2`
  let n : ℕ := j.val + s + 1
  let users : Fin n → ℝ := fun _ => p + 2
  -- Construct cost-sorted provers: ranks `< j` at `(1, p)`, `j` at `(s, p)`,
  -- rank `j + 1` at `(1, p + 1)`, ranks `> j + 1` at `(1, p + 10)`
  let provers : Fin N → ProverBid := fun k =>
    if k = j then ⟨s, p⟩
    else if k.val < j.val then ⟨1, p⟩
    else if k.val = j.val + 1 then ⟨1, p + 1⟩
    else ⟨1, p + 10⟩
  have hmono : Monotone fun k : Fin N => (provers k).cost := by
    intro a b hab
    dsimp only [provers]
    by_cases ha : a = j <;> by_cases hb : b = j
    · subst ha hb; exact le_rfl
    · subst ha
      have hlt : ¬ b.val < a.val := by omega
      simp only [ite_eq_right hb, ite_eq_right hlt]
      split_ifs <;> linarith
    · subst hb
      have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
      simp only [ite_eq_right ha, ite_eq_left hlt]; exact le_rfl
    · simp only [ite_eq_right ha, ite_eq_right hb]
      split_ifs <;> first | exact le_rfl | linarith | omega
  have hprovers_j : provers j = ⟨s, p⟩ := by simp [provers]
  have hrank_j : proverRank provers j = j.val := proverRank_eq_val_of_monotone hmono j
  -- Compute cumulative capacity up to `j.val + 1` for honest and capacity-only-deviated profiles
  let provers_cap : Fin N → ProverBid := Function.update provers j ⟨s', p⟩
  have hmono_cap : Monotone fun k : Fin N => (provers_cap k).cost := by
    intro a b hab
    dsimp only
    have hc : ∀ k, (provers_cap k).cost = (provers k).cost := fun k => by
      by_cases hk : k = j
      · subst hk; simp [provers_cap, provers]
      · simp [provers_cap, hk]
    rw [hc a, hc b]
    exact hmono hab
  have hcum_hon : cumCap provers (j.val + 1) = j.val + s := by
    rw [cumCap_eq_of_monotone hmono]
    have hsplit : (Finset.univ.filter fun k : Fin N => k.val < j.val + 1) =
        insert j (Finset.univ.filter fun k : Fin N => k.val < j.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Nat.lt_succ_iff]
      constructor
      · intro hle
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact hlt.le
    have hj_not : j ∉ Finset.univ.filter (fun k : Fin N => k.val < j.val) := by simp
    rw [hsplit, Finset.sum_insert hj_not, hprovers_j]
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val),
        (provers k).capacity = j.val := by
      have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val),
          (provers k).capacity =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val), 1 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k.val < j.val := (Finset.mem_filter.1 hk).2
        have hne : k ≠ j := fun h => by subst h; omega
        dsimp only [provers]
        rw [ite_eq_right hne, ite_eq_left hlt]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter fun k : Fin N => k.val < j.val).image Fin.val =
          Finset.range j.val := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨k, hk, heq⟩ => heq ▸ hk, fun hm => ⟨⟨m, hm.trans j.isLt⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    rw [hsum1]; dsimp only; omega
  have hcum_cap : cumCap provers_cap (j.val + 1) = j.val + s' := by
    rw [cumCap_eq_of_monotone hmono_cap]
    have hsplit : (Finset.univ.filter fun k : Fin N => k.val < j.val + 1) =
        insert j (Finset.univ.filter fun k : Fin N => k.val < j.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Nat.lt_succ_iff]
      constructor
      · intro hle
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact hlt.le
    have hj_not : j ∉ Finset.univ.filter (fun k : Fin N => k.val < j.val) := by simp
    rw [hsplit, Finset.sum_insert hj_not]
    have hcap_j : (provers_cap j).capacity = s' := by simp [provers_cap]
    rw [hcap_j]
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val),
        (provers_cap k).capacity = j.val := by
      have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val),
          (provers_cap k).capacity =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val), 1 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k.val < j.val := (Finset.mem_filter.1 hk).2
        have hne : k ≠ j := fun h => by subst h; omega
        dsimp only [provers_cap]
        rw [Function.update_of_ne hne]
        dsimp only [provers]
        rw [ite_eq_right hne, ite_eq_left hlt]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter fun k : Fin N => k.val < j.val).image Fin.val =
          Finset.range j.val := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨k, hk, heq⟩ => heq ▸ hk, fun hm => ⟨⟨m, hm.trans j.isLt⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    rw [hsum1]; omega
  have hcost_next : costAtRank provers (j.val + 1) = p + 1 := by
    rw [costAtRank_eq_of_monotone hmono hj]
    have hne : (⟨j.val + 1, hj⟩ : Fin N) ≠ j := fun h => by
      have := congrArg Fin.val h; simp at this
    have hnotlt : ¬ j.val + 1 < j.val := by omega
    dsimp only [provers]
    rw [ite_eq_right hne, ite_eq_right hnotlt, ite_eq_left rfl]
  have hcost_next_cap : costAtRank provers_cap (j.val + 1) = p + 1 := by
    rw [costAtRank_eq_of_monotone hmono_cap hj]
    have hne : (⟨j.val + 1, hj⟩ : Fin N) ≠ j := fun h => by
      have := congrArg Fin.val h; simp at this
    have hnotlt : ¬ j.val + 1 < j.val := by omega
    dsimp only [provers_cap]
    rw [Function.update_of_ne hne]
    dsimp only [provers]
    rw [ite_eq_right hne, ite_eq_right hnotlt, ite_eq_left rfl]
  have hℓ_hon : allocProverCount users provers = j.val + 1 := by
    rw [allocProverCount_eq_iff_of_pos (Nat.succ_pos _)]
    refine ⟨⟨hj, by rw [hcum_hon]; omega, ?_⟩, fun hf => ?_⟩
    · rw [hcost_next, hcum_hon, feeAtRank_const (p + 2) (by omega)]
      linarith
    · have hcost2 : costAtRank provers (j.val + 2) = p + 10 := by
        rw [costAtRank_eq_of_monotone hmono hf.1]
        have hne : (⟨j.val + 2, hf.1⟩ : Fin N) ≠ j := fun h => by
          have := congrArg Fin.val h; simp at this
        have hnotlt : ¬ j.val + 2 < j.val := by omega
        have hnoteq : j.val + 2 ≠ j.val + 1 := by omega
        dsimp only [provers]
        rw [ite_eq_right hne, ite_eq_right hnotlt, ite_eq_right hnoteq]
      have hfee2 : feeAtRank users (cumCap provers (j.val + 2)) = p + 2 :=
        feeAtRank_const (p + 2) hf.2.1
      have := hf.2.2
      linarith
  have hℓ_cap : allocProverCount users provers_cap = j.val + 1 := by
    rw [allocProverCount_eq_iff_of_pos (Nat.succ_pos _)]
    refine ⟨⟨hj, by rw [hcum_cap]; omega, ?_⟩, fun hf => ?_⟩
    · rw [hcost_next_cap, hcum_cap, feeAtRank_const (p + 2) (by omega)]
      linarith
    · have hcost2 : costAtRank provers_cap (j.val + 2) = p + 10 := by
        rw [costAtRank_eq_of_monotone hmono_cap hf.1]
        have hne : (⟨j.val + 2, hf.1⟩ : Fin N) ≠ j := fun h => by
          have := congrArg Fin.val h; simp at this
        have hnotlt : ¬ j.val + 2 < j.val := by omega
        have hnoteq : j.val + 2 ≠ j.val + 1 := by omega
        dsimp only [provers_cap]
        rw [Function.update_of_ne hne]
        dsimp only [provers]
        rw [ite_eq_right hne, ite_eq_right hnotlt, ite_eq_right hnoteq]
      have hfee2 : feeAtRank users (cumCap provers_cap (j.val + 2)) = p + 2 :=
        feeAtRank_const (p + 2) hf.2.1
      have := hf.2.2
      linarith
  refine ⟨n, users, provers, fun _ => by linarith, fun k hk => ?_, hprovers_j, hrank_j, ?_⟩
  · simp only [provers, ite_eq_right hk]
    split_ifs <;> exact ⟨le_rfl, by linarith⟩
  · -- By PDSIC (Proposition 3), changing cost to `p'` cannot beat bidding true cost `p` with `s'`
    have hpdsic := isProverDSIC_iff.1 prooPhi_isProverDSIC users
      (Function.update provers j ⟨s', p'⟩) j p
    have hupd_eq : Function.update (Function.update provers j ⟨s', p'⟩) j
        ⟨(Function.update provers j ⟨s', p'⟩ j).capacity, p⟩ = provers_cap := by
      ext k <;> by_cases hk : k = j
      · subst hk; simp [provers_cap]
      · simp [provers_cap, hk]
      · subst hk; simp [provers_cap]
      · simp [provers_cap, hk]
    rw [prooPhiMechanism_run, prooPhiMechanism_run, hupd_eq] at hpdsic
    have hutil_hon : outcomeProverUtility (prooPhiOutcome users provers) j p = (s : ℝ) := by
      have hall : proverRank provers j < allocProverCount users provers := by omega
      rw [prooPhi_proverUtility_of_lt hall, hℓ_hon, hcost_next, hprovers_j]
      linarith
    have hutil_cap : outcomeProverUtility (prooPhiOutcome users provers_cap) j p = (s' : ℝ) := by
      have hrank_cap : proverRank provers_cap j = j.val := proverRank_eq_val_of_monotone hmono_cap j
      have hall : proverRank provers_cap j < allocProverCount users provers_cap := by omega
      rw [prooPhi_proverUtility_of_lt hall, hℓ_cap, hcost_next_cap]
      simp only [provers_cap, Function.update_self]
      linarith
    have hlt_real : (s' : ℝ) < (s : ℝ) := Nat.cast_lt.2 hs'
    calc outcomeProverUtility (prooPhiOutcome users (Function.update provers j ⟨s', p'⟩)) j p
        ≤ outcomeProverUtility (prooPhiOutcome users provers_cap) j p := hpdsic
      _ = (s' : ℝ) := hutil_cap
      _ < (s : ℝ) := hlt_real
      _ = outcomeProverUtility (prooPhiOutcome users provers) j p := hutil_hon.symm

/-! ### Proposition 5: User Sybil Bids by a Prover (`prop:prover-sybil-user`) -/

/-- Adding Sybil user bids can never lower the `r`-th highest user fee for `r < n`. -/
theorem feeAtRank_le_userSybilProfile {n m : ℕ} (users : Fin n → ℝ) (sybils : Fin m → ℝ)
    {r : ℕ} (hr : r < n) :
    feeAtRank users r ≤ feeAtRank (userSybilProfile users sybils) r := by
  classical
  have hr' : r < n + m := Nat.lt_of_lt_of_le hr (Nat.le_add_right n m)
  refine le_feeAtRank_of_card_ge hr' ?_
  set c := feeAtRank users r
  let S := Finset.univ.filter fun i : Fin n => userRank users i ≤ r
  have hS_card : S.card = r + 1 := by
    have h := MultiUnit.card_wins (r + 1) users
    rw [Fintype.card_fin, min_eq_left hr] at h
    refine Eq.trans ?_ h
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, userRank_eq_rank, MultiUnit.Wins, Nat.lt_succ_iff]
  have himg_sub : S.image (Fin.castAdd m) ⊆
      Finset.univ.filter (fun x : Fin (n + m) => c ≤ userSybilProfile users sybils x) := by
    intro x hx
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hi_le : userRank users i ≤ r := (Finset.mem_filter.1 hiS).2
    rw [userSybilProfile_castAdd]
    exact feeAtRank_le_of_rank_le hi_le hr
  have hle := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m), hS_card] at hle
  omega

/-- Adding Sybil user bids can never decrease the clearing prover count `\ell`. -/
theorem allocProverCount_le_userSybilProfile {n m N : ℕ} (users : Fin n → ℝ)
    (sybils : Fin m → ℝ) (provers : Fin N → ProverBid) :
    allocProverCount users provers ≤ allocProverCount (userSybilProfile users sybils) provers := by
  rcases Nat.eq_zero_or_pos (allocProverCount users provers) with h0 | hpos
  · omega
  · have hf := feasible_allocProverCount_of_pos hpos
    refine le_allocProverCount_of_feasible ⟨hf.1, Nat.lt_of_lt_of_le hf.2.1 (Nat.le_add_right _ _),
      hf.2.2.trans (feeAtRank_le_userSybilProfile users sybils hf.2.1)⟩

/-- Adding Sybil user bids can never decrease prover `j`'s prover-side utility (before subtracting
Sybil task payments). -/
theorem proverUtility_le_userSybilProfile {n m N : ℕ} (users : Fin n → ℝ)
    (sybils : Fin m → ℝ) (provers : Fin N → ProverBid) (j : Fin N) :
    outcomeProverUtility (prooPhiOutcome users provers) j (provers j).cost ≤
      outcomeProverUtility (prooPhiOutcome (userSybilProfile users sybils) provers) j
        (provers j).cost := by
  have hℓ_le := allocProverCount_le_userSybilProfile users sybils provers
  by_cases hj0 : proverRank provers j < allocProverCount users provers
  · have hj1 : proverRank provers j < allocProverCount (userSybilProfile users sybils) provers :=
      hj0.trans_le hℓ_le
    rw [prooPhi_proverUtility_of_lt hj0, prooPhi_proverUtility_of_lt hj1]
    have hf1 := feasible_allocProverCount_of_pos (Nat.zero_lt_of_lt hj1)
    have hcost_le := costAtRank_monotone (provers := provers) hℓ_le hf1.1
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · rw [prooPhi_proverUtility_of_not_lt hj0]
    simpa only [prooPhiMechanism_run] using
      isProverIR_iff.1 prooPhi_isProverIR (userSybilProfile users sybils) provers j

/-- **Exact characterization for Proposition 5**: if all Sybil user bids submitted by prover `j`
are at most prover `j`'s own cost (`∀ t, sybils t ≤ (provers j).cost`), then under ANY nonnegative
honest user and prover bids the Sybil attack is NEVER strictly profitable for prover `j`. -/
theorem prover_sybil_user_unprofitable_of_le_cost {n m N : ℕ} (users : Fin n → ℝ)
    (provers : Fin N → ProverBid) (j : Fin N) (sybils : Fin m → ℝ)
    (husers_nn : ∀ i, 0 ≤ users i) (hsyb_nn : ∀ t, 0 ≤ sybils t)
    (hsyb_le : ∀ t, sybils t ≤ (provers j).cost) :
    proverWithUserSybilsUtility
        (prooPhiOutcome (userSybilProfile users sybils) provers) j (provers j).cost ≤
      outcomeProverUtility (prooPhiOutcome users provers) j (provers j).cost := by
  classical
  set u' := userSybilProfile users sybils
  set ℓ₀ := allocProverCount users provers
  set ℓ₁ := allocProverCount u' provers
  -- Sybil user payments are always nonnegative
  have hpay_nn : 0 ≤ ∑ t : Fin m, (prooPhiOutcome u' provers).userPayment (Fin.natAdd n t) := by
    refine Finset.sum_nonneg fun t _ => ?_
    by_cases hsel : userRank u' (Fin.natAdd n t) < cumCap provers ℓ₁
    · rw [prooPhi_userPayment_of_selected hsel]
      have hℓ₁_pos : 0 < ℓ₁ := by
        by_contra h0; have : ℓ₁ = 0 := by omega
        rw [this, cumCap_zero] at hsel; omega
      have hf1 := feasible_allocProverCount_of_pos hℓ₁_pos
      obtain ⟨x, hx⟩ := exists_userRank_eq u' hf1.2.1
      rw [feeAtRank_eq_of_rank hx]
      refine Fin.addCases (fun i => ?_) (fun t' => ?_) x
      · rw [show u' (Fin.castAdd m i) = users i from userSybilProfile_castAdd _ _ _]
        exact husers_nn i
      · rw [show u' (Fin.natAdd n t') = sybils t' from userSybilProfile_natAdd _ _ _]
        exact hsyb_nn t'
    · rw [prooPhi_userPayment_of_not_selected hsel]
  rw [proverWithUserSybilsUtility_eq_sub]
  -- Compare prover-side utilities before and after
  by_cases hj1 : proverRank provers j < ℓ₁
  · have hℓ₁_pos : 0 < ℓ₁ := Nat.zero_lt_of_lt hj1
    have hf1 := feasible_allocProverCount_of_pos hℓ₁_pos
    rcases lt_or_ge (provers j).cost (costAtRank provers ℓ₁) with hlt_p | hge_p
    · -- Since `costAtRank provers ℓ₁ > p_j ≥ sybils t`, every top `(cumCap ℓ₁ + 1)` task is honest!
      have hS_sub : (Finset.univ.filter fun x : Fin (n + m) =>
          userRank u' x ≤ cumCap provers ℓ₁) ⊆
          Finset.univ.image (Fin.castAdd m) := by
        intro x hx
        have hle : userRank u' x ≤ cumCap provers ℓ₁ := (Finset.mem_filter.1 hx).2
        have hux : costAtRank provers ℓ₁ ≤ u' x :=
          hf1.2.2.trans (feeAtRank_le_of_rank_le hle hf1.2.1)
        cases x using Fin.addCases with
        | left i => exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
        | right t =>
          exfalso
          have hval : u' (Fin.natAdd n t) = sybils t := userSybilProfile_natAdd _ _ _
          have hst := hsyb_le t
          linarith
      have hcard_top : (Finset.univ.filter fun x : Fin (n + m) =>
          userRank u' x ≤ cumCap provers ℓ₁).card = cumCap provers ℓ₁ + 1 := by
        have h := MultiUnit.card_wins (cumCap provers ℓ₁ + 1) u'
        rw [Fintype.card_fin, min_eq_left hf1.2.1] at h
        refine Eq.trans ?_ h
        congr 1; ext x; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, userRank_eq_rank, MultiUnit.Wins, Nat.lt_succ_iff]
      -- Count honest tasks with fee `≥ costAtRank provers ℓ₁`
      have hhon_card : cumCap provers ℓ₁ + 1 ≤
          (Finset.univ.filter fun i : Fin n => costAtRank provers ℓ₁ ≤ users i).card := by
        have hsub2 : (Finset.univ.filter fun x : Fin (n + m) =>
            userRank u' x ≤ cumCap provers ℓ₁) ⊆
            (Finset.univ.filter fun i : Fin n =>
              costAtRank provers ℓ₁ ≤ users i).image (Fin.castAdd m) := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (hS_sub hx)
          refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩, rfl⟩
          have hle : userRank u' (Fin.castAdd m i) ≤ cumCap provers ℓ₁ :=
            (Finset.mem_filter.1 hx).2
          have hux : costAtRank provers ℓ₁ ≤ u' (Fin.castAdd m i) :=
            hf1.2.2.trans (feeAtRank_le_of_rank_le hle hf1.2.1)
          rwa [show u' (Fin.castAdd m i) = users i from userSybilProfile_castAdd _ _ _] at hux
        have hle := Finset.card_le_card hsub2
        rw [hcard_top, Finset.card_image_of_injective _ (Fin.castAdd_injective n m)] at hle
        exact hle
      have hcap_lt_n : cumCap provers ℓ₁ < n := by
        have hle_n : (Finset.univ.filter fun i : Fin n =>
            costAtRank provers ℓ₁ ≤ users i).card ≤ n := by
          simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) _
        omega
      have hfee_hon : costAtRank provers ℓ₁ ≤ feeAtRank users (cumCap provers ℓ₁) :=
        le_feeAtRank_of_card_ge hcap_lt_n (by omega)
      have hℓ₁_le_ℓ₀ : ℓ₁ ≤ ℓ₀ :=
        le_allocProverCount_of_feasible ⟨hf1.1, hcap_lt_n, hfee_hon⟩
      have hℓ_eq : ℓ₁ = ℓ₀ := le_antisymm hℓ₁_le_ℓ₀
        (allocProverCount_le_userSybilProfile users sybils provers)
      have hj0 : proverRank provers j < ℓ₀ := hℓ_eq ▸ hj1
      rw [prooPhi_proverUtility_of_lt hj1, prooPhi_proverUtility_of_lt hj0]
      change ((provers j).capacity : ℝ) * (costAtRank provers ℓ₁ - (provers j).cost) -
          ∑ t : Fin m, (prooPhiOutcome u' provers).userPayment (Fin.natAdd n t) ≤
        ((provers j).capacity : ℝ) * (costAtRank provers ℓ₀ - (provers j).cost)
      rw [hℓ_eq]
      linarith
    · -- Otherwise `costAtRank provers ℓ₁ ≤ (provers j).cost`, so prover-side utility is `≤ 0`
      rw [prooPhi_proverUtility_of_lt hj1]
      have hnonpos : ((provers j).capacity : ℝ) *
          (costAtRank provers ℓ₁ - (provers j).cost) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      have hir := isProverIR_iff.1 prooPhi_isProverIR users provers j
      rw [prooPhiMechanism_run] at hir
      linarith
  · rw [prooPhi_proverUtility_of_not_lt hj1]
    have hir := isProverIR_iff.1 prooPhi_isProverIR users provers j
    rw [prooPhiMechanism_run] at hir
    linarith

/-- **Counterexample to the literal unrestricted statement of Proposition 5
(`prop:prover-sybil-user`, `main.tex:634-637`)**:
With `N = 2` provers, prover `j = 0` (`j.val + 1 < 2`, i.e., 1-indexed `j = 1 < N`) having
capacity `1` and unit cost `10`, submitting a positive Sybil user bid of `5 < 10` NEVER lowers
prover `0`'s utility for ANY honest other-prover bid and ANY honest user bids! -/
theorem prover_sybil_user_counterexample :
    ∃ (j : Fin 2) (s : ℕ) (p : ℝ) (sybils : Fin 1 → ℝ),
      j.val + 1 < 2 ∧ 1 ≤ s ∧ 0 ≤ p ∧ (∀ t, 0 < sybils t) ∧
      ∀ {n : ℕ} (users : Fin n → ℝ) (provers : Fin 2 → ProverBid),
        provers j = ⟨s, p⟩ →
        outcomeProverUtility (prooPhiOutcome users provers) j p ≤
          proverWithUserSybilsUtility
            (prooPhiOutcome (userSybilProfile users sybils) provers) j p := by
  refine ⟨0, 1, 10, fun _ => 5, by omega, le_rfl, by norm_num, fun _ => by norm_num, ?_⟩
  intro n users provers hp0
  set u' := userSybilProfile users (fun _ : Fin 1 => (5 : ℝ))
  have hprover_le := proverUtility_le_userSybilProfile users (fun _ : Fin 1 => (5 : ℝ)) provers 0
  rw [hp0] at hprover_le
  -- Show the Sybil task (bid 5) is NEVER selected, so its payment is 0!
  have hsyb_pay : (prooPhiOutcome u' provers).userPayment (Fin.natAdd n 0) = 0 := by
    refine prooPhi_userPayment_of_not_selected fun hsel => ?_
    set ℓ₁ := allocProverCount u' provers
    have hℓ₁_pos : 0 < ℓ₁ := by
      by_contra h0; have : ℓ₁ = 0 := by omega
      rw [this, cumCap_zero] at hsel; omega
    have hf1 := feasible_allocProverCount_of_pos hℓ₁_pos
    -- Since `N = 2` and `0 < ℓ₁ < 2`, we must have `ℓ₁ = 1`, so `costAtRank provers 1 ≥ 10`
    have hℓ₁_lt2 : ℓ₁ < 2 := hf1.1
    have hℓ₁_eq : ℓ₁ = 1 := by omega
    have h10_le : (10 : ℝ) ≤ costAtRank provers ℓ₁ := by
      have hle : proverRank provers 0 ≤ ℓ₁ := by
        have := proverRank_lt provers 0; omega
      have hc := cost_le_costAtRank_of_rank_le hle hf1.1
      rw [hp0] at hc
      exact hc
    have h5_ge : costAtRank provers ℓ₁ ≤ u' (Fin.natAdd n 0) :=
      hf1.2.2.trans (feeAtRank_le_of_rank_le hsel.le hf1.2.1)
    have hval : u' (Fin.natAdd n 0) = 5 := userSybilProfile_natAdd _ _ _
    linarith
  rw [proverWithUserSybilsUtility_eq_sub]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hsyb_pay, sub_zero]
  exact hprover_le

/-- **Sharp repair of Proposition 5 (`prop:prover-sybil-user`, `main.tex:634-637`)**:
Whenever prover `j : Fin N` (`j.val + 1 < N`, i.e., 1-indexed `j < N`) with positive capacity
`1 ≤ s` and nonnegative cost `0 ≤ p` submits `m` Sybil user bids with at least one bid strictly
exceeding `p` (which by `prover_sybil_user_unprofitable_of_le_cost` is necessary for the attack to
ever be profitable), there exist nonnegative honest bids for all other provers (with positive
capacities, placing `j` at sorted rank `j.val < N - 1`) and nonnegative honest user bids under
which prover `j` receives strictly lower utility than if it had acted honestly. -/
theorem prover_sybil_user_can_lose {N m : ℕ} (j : Fin N) (hj : j.val + 1 < N)
    {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : 0 ≤ p) (sybils : Fin m → ℝ)
    (hsyb_gt : ∃ t : Fin m, p < sybils t) :
    ∃ (n : ℕ) (users : Fin n → ℝ) (provers : Fin N → ProverBid),
      (∀ i, 0 ≤ users i) ∧
      (∀ k, k ≠ j → 1 ≤ (provers k).capacity ∧ 0 ≤ (provers k).cost) ∧
      provers j = ⟨s, p⟩ ∧
      proverRank provers j = j.val ∧
      proverWithUserSybilsUtility
          (prooPhiOutcome (userSybilProfile users sybils) provers) j p <
        outcomeProverUtility (prooPhiOutcome users provers) j p := by
  classical
  -- Let `t_max` achieve the maximum of `sybils`
  obtain ⟨t₀, ht₀⟩ := hsyb_gt
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨t₀, Finset.mem_univ t₀⟩
  obtain ⟨t_max, -, ht_max⟩ := Finset.exists_max_image Finset.univ sybils hne_m
  set gMax := sybils t_max
  have hgMax_gt : p < gMax := lt_of_lt_of_le ht₀ (ht_max t₀ (Finset.mem_univ _))
  let δ := (gMax - p) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let v₀ := p + 2 * δ
  have hv₀_gt : p + δ < v₀ := by dsimp only [v₀]; linarith
  have hv₀_lt : v₀ < gMax := by dsimp only [v₀, δ]; linarith
  let C : ℕ := j.val + s
  let n : ℕ := C + 1
  let users : Fin n → ℝ := fun _ => v₀
  let provers : Fin N → ProverBid := fun k =>
    if k = j then ⟨s, p⟩
    else if k.val < j.val then ⟨1, p⟩
    else if k.val = j.val + 1 then ⟨1, p + δ⟩
    else ⟨1, gMax + 1⟩
  have hmono : Monotone fun k : Fin N => (provers k).cost := by
    intro a b hab
    dsimp only [provers]
    by_cases ha : a = j <;> by_cases hb : b = j
    · subst ha hb; exact le_rfl
    · subst ha
      have hlt : ¬ b.val < a.val := by omega
      simp only [ite_eq_right hb, ite_eq_right hlt]
      split_ifs <;> linarith
    · subst hb
      have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
      simp only [ite_eq_right ha, ite_eq_left hlt]; exact le_rfl
    · simp only [ite_eq_right ha, ite_eq_right hb]
      split_ifs <;> first | exact le_rfl | linarith | omega
  have hprovers_j : provers j = ⟨s, p⟩ := by simp [provers]
  have hrank_j : proverRank provers j = j.val := proverRank_eq_val_of_monotone hmono j
  have hcum : cumCap provers (j.val + 1) = C := by
    rw [cumCap_eq_of_monotone hmono]
    have hsplit : (Finset.univ.filter fun k : Fin N => k.val < j.val + 1) =
        insert j (Finset.univ.filter fun k : Fin N => k.val < j.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Nat.lt_succ_iff]
      exact ⟨fun hle => hle.lt_or_eq.elim Or.inr (fun heq => Or.inl (Fin.ext heq)),
        fun h => h.elim (fun heq => heq ▸ le_rfl) le_of_lt⟩
    have hj_not : j ∉ Finset.univ.filter (fun k : Fin N => k.val < j.val) := by simp
    rw [hsplit, Finset.sum_insert hj_not, hprovers_j]
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val),
        (provers k).capacity = j.val := by
      have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val),
          (provers k).capacity =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin N => k.val < j.val), 1 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k.val < j.val := (Finset.mem_filter.1 hk).2
        have hne : k ≠ j := fun h => by subst h; omega
        dsimp only [provers]
        rw [ite_eq_right hne, ite_eq_left hlt]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter fun k : Fin N => k.val < j.val).image Fin.val =
          Finset.range j.val := by
        ext r
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨k, hk, heq⟩ => heq ▸ hk, fun hr => ⟨⟨r, hr.trans j.isLt⟩, hr, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    rw [hsum1]; dsimp only [C]; omega
  have hcost_next : costAtRank provers (j.val + 1) = p + δ := by
    rw [costAtRank_eq_of_monotone hmono hj]
    have hne : (⟨j.val + 1, hj⟩ : Fin N) ≠ j := fun h => by
      have := congrArg Fin.val h; simp at this
    have hnotlt : ¬ j.val + 1 < j.val := by omega
    dsimp only [provers]
    rw [ite_eq_right hne, ite_eq_right hnotlt, ite_eq_left rfl]
  have hℓ_hon : allocProverCount users provers = j.val + 1 := by
    rw [allocProverCount_eq_iff_of_pos (Nat.succ_pos _)]
    refine ⟨⟨hj, by rw [hcum]; omega, ?_⟩, fun hf => ?_⟩
    · rw [hcost_next, hcum, feeAtRank_const v₀ (by omega)]; linarith
    · have hcost2 : costAtRank provers (j.val + 2) = gMax + 1 := by
        rw [costAtRank_eq_of_monotone hmono hf.1]
        have hne : (⟨j.val + 2, hf.1⟩ : Fin N) ≠ j := fun h => by
          have := congrArg Fin.val h; simp at this
        have hnotlt : ¬ j.val + 2 < j.val := by omega
        have hnoteq : j.val + 2 ≠ j.val + 1 := by omega
        dsimp only [provers]
        rw [ite_eq_right hne, ite_eq_right hnotlt, ite_eq_right hnoteq]
      have hfee2 : feeAtRank users (cumCap provers (j.val + 2)) = v₀ :=
        feeAtRank_const v₀ hf.2.1
      have := hf.2.2; linarith
  -- Under Sybil profile, every task has bid ≤ gMax, so `j.val + 2` is STILL infeasible!
  set u' := userSybilProfile users sybils
  have hu'_le : ∀ x : Fin (n + m), u' x ≤ gMax := by
    intro x
    refine Fin.addCases (fun i => ?_) (fun t => ?_) x
    · rw [show u' (Fin.castAdd m i) = users i from userSybilProfile_castAdd _ _ _]
      dsimp only [users]; linarith
    · rw [show u' (Fin.natAdd n t) = sybils t from userSybilProfile_natAdd _ _ _]
      exact ht_max t (Finset.mem_univ t)
  have hℓ_syb : allocProverCount u' provers = j.val + 1 := by
    refine le_antisymm ?_ (hℓ_hon ▸ allocProverCount_le_userSybilProfile users sybils provers)
    refine allocProverCount_le_of_not_feasible fun r hr hfr => ?_
    have hcost_r : gMax + 1 ≤ costAtRank provers r := by
      rw [costAtRank_eq_of_monotone hmono hfr.1]
      have hne : (⟨r, hfr.1⟩ : Fin N) ≠ j := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hnotlt : ¬ r < j.val := by omega
      have hnoteq : r ≠ j.val + 1 := by omega
      dsimp only [provers]
      rw [ite_eq_right hne, ite_eq_right hnotlt, ite_eq_right hnoteq]
    obtain ⟨x, hx⟩ := exists_userRank_eq u' hfr.2.1
    have hfee_r : feeAtRank u' (cumCap provers r) ≤ gMax := by
      rw [feeAtRank_eq_of_rank hx]; exact hu'_le x
    have := hfr.2.2; linarith
  -- In `u'`, the clearing fee `feeAtRank u' C` is at least `v₀ > 0`
  have hfee_syb_ge : v₀ ≤ feeAtRank u' C := by
    refine (feeAtRank_const v₀ (n := n) (r := C) (by omega)).symm.trans_le ?_
    exact feeAtRank_le_userSybilProfile users sybils (by omega)
  -- The rank-0 task in `u'` must be a Sybil task (since `gMax > v₀` and honest tasks are `v₀`)
  have h0_lt : 0 < n + m := by omega
  obtain ⟨x₀, hx₀⟩ := exists_userRank_eq u' h0_lt
  have hx₀_ge : gMax ≤ u' x₀ := by
    have hbeat : u' (Fin.natAdd n t_max) ≤ u' x₀ := by
      rw [← feeAtRank_eq_of_rank hx₀]
      exact le_feeAtRank_of_le_rank (Nat.zero_le _)
    rwa [show u' (Fin.natAdd n t_max) = gMax from userSybilProfile_natAdd _ _ _] at hbeat
  have hx₀_syb : ∃ t : Fin m, x₀ = Fin.natAdd n t := by
    cases x₀ using Fin.addCases with
    | left i =>
      exfalso
      have hval : u' (Fin.castAdd m i) = v₀ := userSybilProfile_castAdd _ _ _
      linarith
    | right t => exact ⟨t, rfl⟩
  obtain ⟨t_sel, ht_sel⟩ := hx₀_syb
  have ht_sel_rank :
      userRank u' (Fin.natAdd n t_sel) < cumCap provers (allocProverCount u' provers) := by
    have hC_pos : 0 < C := by omega
    rw [← ht_sel, hx₀, hℓ_syb, hcum]
    exact hC_pos
  have hsyb_pay_ge :
      v₀ ≤ ∑ t : Fin m, (prooPhiOutcome u' provers).userPayment (Fin.natAdd n t) := by
    have hterm_nn : ∀ t : Fin m,
        0 ≤ (prooPhiOutcome u' provers).userPayment (Fin.natAdd n t) := by
      intro t
      by_cases hsel : userRank u' (Fin.natAdd n t) < cumCap provers (allocProverCount u' provers)
      · rw [prooPhi_userPayment_of_selected hsel, hℓ_syb, hcum]; linarith
      · rw [prooPhi_userPayment_of_not_selected hsel]
    have hsel_pay : v₀ ≤ (prooPhiOutcome u' provers).userPayment (Fin.natAdd n t_sel) := by
      rw [prooPhi_userPayment_of_selected ht_sel_rank, hℓ_syb, hcum]
      exact hfee_syb_ge
    exact hsel_pay.trans (Finset.single_le_sum (fun t _ => hterm_nn t) (Finset.mem_univ t_sel))
  refine ⟨n, users, provers, fun _ => by linarith, fun k hk => ?_, hprovers_j, hrank_j, ?_⟩
  · simp only [provers, ite_eq_right hk]
    split_ifs <;> exact ⟨le_rfl, by linarith⟩
  · rw [proverWithUserSybilsUtility_eq_sub]
    have hall_hon : proverRank provers j < allocProverCount users provers := by omega
    have hall_syb : proverRank provers j < allocProverCount u' provers := by omega
    rw [prooPhi_proverUtility_of_lt hall_hon, prooPhi_proverUtility_of_lt hall_syb,
      hℓ_hon, hℓ_syb]
    linarith

/-! ### Proposition 6: Prover Sybil Splitting (`prop:sybil-good`) -/

/-- **Counterexample to the literal unrestricted statement of Proposition 6 (`prop:sybil-good`,
`main.tex:668-672`)**:
An already-allocated prover (`Prover 1` with `(4, 0)`) splitting into `(1, 0)` and `(3, 101)`
strictly increases its own utility (`4 → 100`) while strictly decreasing:
1. classical social welfare (`400 → 298`),
2. total user utility (`364 → 0`),
3. total participant (user + prover) utility (`368 → 298`), and
4. the utility of honest User 0 (`91 → 0`), refuting `IsProverSybilProof prooPhiMechanism`. -/
theorem prover_sybil_welfare_counterexample :
    ∃ (users : Fin 8 → ℝ) (provers : Fin 3 → ProverBid) (j : Fin 3) (splits : Fin 2 → ProverBid),
      (∀ i, 0 ≤ users i) ∧
      (∀ k, 0 ≤ (provers k).cost) ∧
      (∀ t, 0 ≤ (splits t).cost) ∧
      (∑ t : Fin 2, (splits t).capacity) = (provers j).capacity ∧
      let out₀ := prooPhiOutcome users provers
      let out₁ := prooPhiOutcome users (proverSybilProfile provers j splits)
      outcomeProverUtility out₀ j (provers j).cost <
        proverSybilTotalUtility out₁ (provers j).cost ∧
      socialWelfare users (proverSybilTrueCosts provers j) out₁ <
        socialWelfare users (fun k => (provers k).cost) out₀ ∧
      totalUserUtility users out₁ < totalUserUtility users out₀ ∧
      outcomeUserUtility out₁ 0 (users 0) < outcomeUserUtility out₀ 0 (users 0) := by
  classical
  let users : Fin 8 → ℝ := ![100, 100, 100, 100, 9, 9, 1, 1]
  let provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 1⟩, ⟨2, 100⟩]
  let splits : Fin 2 → ProverBid := ![⟨1, 0⟩, ⟨3, 101⟩]
  have husers_anti : Antitone users := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [users] <;> norm_num
  have hp_mono : Monotone fun k : Fin 3 => (provers k).cost := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [provers]
  have hℓ₀ : allocProverCount users provers = 1 := by
    rw [allocProverCount_eq_iff_of_pos Nat.one_pos]
    have hc1 : cumCap provers 1 = 4 := by
      rw [cumCap_eq_of_monotone hp_mono]; decide
    have hc2 : cumCap provers 2 = 6 := by
      rw [cumCap_eq_of_monotone hp_mono]; decide
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_monotone hp_mono (by omega), hc1,
        feeAtRank_eq_of_antitone husers_anti (by omega)]
      norm_num [provers, users]
    · have hf2 := hf.2.2
      rw [show (1 + 1 : ℕ) = 2 from rfl, costAtRank_eq_of_monotone hp_mono (by omega), hc2,
        feeAtRank_eq_of_antitone husers_anti (by omega)] at hf2
      norm_num [provers, users] at hf2
  -- Post-split prover profile: `![⟨2, 1⟩, ⟨2, 100⟩, ⟨1, 0⟩, ⟨3, 101⟩]`
  let p₁ : Fin (2 + 2) → ProverBid := proverSybilProfile provers 0 splits
  have hp₁_vals :
      p₁ 0 = ⟨2, 1⟩ ∧ p₁ 1 = ⟨2, 100⟩ ∧ p₁ 2 = ⟨1, 0⟩ ∧ p₁ 3 = ⟨3, 101⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
  -- Exact ranks in `p₁`: index 2 (`cost 0`) has rank 0, index 0 (`cost 1`) rank 1,
  -- index 1 (`cost 100`) rank 2, index 3 (`cost 101`) rank 3
  have hr2 : proverRank p₁ 2 = 0 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals]
  have hr0 : proverRank p₁ 0 = 1 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 =>
        MultiUnit.Beats (fun x => -(p₁ x).cost) k 0) = {2} := by
      ext k; fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals]
    rw [hfilt]; simp
  have hr1 : proverRank p₁ 1 = 2 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 =>
        MultiUnit.Beats (fun x => -(p₁ x).cost) k 1) = {0, 2} := by
      ext k; fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals]; norm_num
    rw [hfilt]; decide
  have hr3 : proverRank p₁ 3 = 3 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 =>
        MultiUnit.Beats (fun x => -(p₁ x).cost) k 3) = {0, 1, 2} := by
      ext k; fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals]; norm_num
    rw [hfilt]; decide
  have hcum₁2 : cumCap p₁ 2 = 3 := by
    rw [cumCap_eq_sum]
    have hfilt : (Finset.univ.filter fun k : Fin 4 => proverRank p₁ k < 2) = {0, 2} := by
      ext k; fin_cases k <;> simp [hr0, hr1, hr2, hr3]
    rw [hfilt, Finset.sum_pair (by decide), hp₁_vals.1, hp₁_vals.2.2.1]
    rfl
  have hcum₁3 : cumCap p₁ 3 = 5 := by
    rw [cumCap_eq_sum]
    have hfilt : (Finset.univ.filter fun k : Fin 4 => proverRank p₁ k < 3) = {0, 1, 2} := by
      ext k; fin_cases k <;> simp [hr0, hr1, hr2, hr3]
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hp₁_vals.1, hp₁_vals.2.1, hp₁_vals.2.2.1]
    rfl
  have hℓ₁ : allocProverCount users p₁ = 2 := by
    rw [allocProverCount_eq_iff_of_pos (by omega)]
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_rank hr1, hcum₁2, feeAtRank_eq_of_antitone husers_anti (by omega)]
      simp [hp₁_vals, users]
    · have hf3 := hf.2.2
      rw [show (2 + 1 : ℕ) = 3 from rfl, costAtRank_eq_of_rank hr3, hcum₁3,
        feeAtRank_eq_of_antitone husers_anti (by omega)] at hf3
      simp [hp₁_vals, users] at hf3
      linarith
  have hcum₀1 : cumCap provers 1 = 4 := by
    rw [cumCap_eq_of_monotone hp_mono]; decide
  -- Evaluate all four comparisons
  refine ⟨users, provers, 0, splits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [users]
  · intro k; fin_cases k <;> norm_num [provers]
  · intro t; fin_cases t <;> norm_num [splits]
  · simp [Fin.sum_univ_two, splits, provers]
  · -- Prover 0 utility: `4 < 100`
    have hu0 : outcomeProverUtility (prooPhiOutcome users provers) 0 (provers 0).cost = 4 := by
      have hall : proverRank provers 0 < allocProverCount users provers := by
        rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega
      rw [prooPhi_proverUtility_of_lt hall, hℓ₀, costAtRank_eq_of_monotone hp_mono (by omega)]
      norm_num [provers]
    have hu1 : proverSybilTotalUtility (prooPhiOutcome users p₁) (provers 0).cost = 100 := by
      rw [proverSybilTotalUtility_eq_sum, Fin.sum_univ_two]
      have hna0 : Fin.natAdd 2 (0 : Fin 2) = (2 : Fin 4) := rfl
      have hna1 : Fin.natAdd 2 (1 : Fin 2) = (3 : Fin 4) := rfl
      rw [hna0, hna1]
      have ha2 : proverRank p₁ 2 < allocProverCount users p₁ := by rw [hr2, hℓ₁]; omega
      have ha3 : ¬ proverRank p₁ 3 < allocProverCount users p₁ := by rw [hr3, hℓ₁]; omega
      rw [prooPhi_proverUtility_of_lt ha2, prooPhi_proverUtility_of_not_lt ha3,
        hℓ₁, costAtRank_eq_of_rank hr1, hp₁_vals.2.2.1, hp₁_vals.2.1]
      norm_num [provers]
    change outcomeProverUtility (prooPhiOutcome users provers) 0 (provers 0).cost <
      proverSybilTotalUtility (prooPhiOutcome users p₁) (provers 0).cost
    linarith
  · -- Classical social welfare: `298 < 400`
    have hsw0 : socialWelfare users (fun k => (provers k).cost) (prooPhiOutcome users provers) =
        400 := by
      rw [socialWelfare_eq_sub]
      have hU :
          (∑ i : Fin 8, if (prooPhiOutcome users provers).userSelected i then users i else 0) =
            400 := by
        rw [Fin.sum_univ_eight]
        have hs : ∀ i : Fin 8, (prooPhiOutcome users provers).userSelected i = decide (i.val < 4) :=
          fun i => by
            cases h : (prooPhiOutcome users provers).userSelected i
            · have hnot : ¬ userRank users i < cumCap provers (allocProverCount users provers) :=
                fun ht => by
                  rw [prooPhi_userSelected_eq_true_iff.2 ht] at h
                  exact Bool.noConfusion h
              rw [userRank_eq_val_of_antitone husers_anti, hℓ₀, hcum₀1] at hnot
              symm; simp [hnot]
            · have ht := prooPhi_userSelected_eq_true_iff.1 h
              rw [userRank_eq_val_of_antitone husers_anti, hℓ₀, hcum₀1] at ht
              symm; simp [ht]
        simp only [hs]
        norm_num [users]
      have hP : (∑ k : Fin 3, ((prooPhiOutcome users provers).proverAlloc k : ℝ) *
          (provers k).cost) = 0 := by
        rw [Fin.sum_univ_three]
        have ha0 : proverRank provers 0 < allocProverCount users provers := by
          rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega
        have ha1 : ¬ proverRank provers 1 < allocProverCount users provers := by
          rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega
        have ha2 : ¬ proverRank provers 2 < allocProverCount users provers := by
          rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega
        rw [prooPhi_proverAlloc_of_lt ha0, prooPhi_proverAlloc_of_not_lt ha1,
          prooPhi_proverAlloc_of_not_lt ha2]
        norm_num [provers]
      linarith
    have hsw1 : socialWelfare users (proverSybilTrueCosts provers 0) (prooPhiOutcome users p₁) =
        298 := by
      rw [socialWelfare_eq_sub]
      have hU : (∑ i : Fin 8, if (prooPhiOutcome users p₁).userSelected i then users i else 0) =
          300 := by
        rw [Fin.sum_univ_eight]
        have hs : ∀ i : Fin 8, (prooPhiOutcome users p₁).userSelected i = decide (i.val < 3) :=
          fun i => by
            cases h : (prooPhiOutcome users p₁).userSelected i
            · have hnot : ¬ userRank users i < cumCap p₁ (allocProverCount users p₁) :=
                fun ht => by
                  rw [prooPhi_userSelected_eq_true_iff.2 ht] at h
                  exact Bool.noConfusion h
              rw [userRank_eq_val_of_antitone husers_anti, hℓ₁, hcum₁2] at hnot
              symm; simp [hnot]
            · have ht := prooPhi_userSelected_eq_true_iff.1 h
              rw [userRank_eq_val_of_antitone husers_anti, hℓ₁, hcum₁2] at ht
              symm; simp [ht]
        simp only [hs]
        norm_num [users]
      have hP : (∑ k : Fin (2 + 2), ((prooPhiOutcome users p₁).proverAlloc k : ℝ) *
          proverSybilTrueCosts provers 0 k) = 2 := by
        rw [Fin.sum_univ_four]
        have ha0 : proverRank p₁ 0 < allocProverCount users p₁ := by rw [hr0, hℓ₁]; omega
        have ha1 : ¬ proverRank p₁ 1 < allocProverCount users p₁ := by rw [hr1, hℓ₁]; omega
        have ha2 : proverRank p₁ 2 < allocProverCount users p₁ := by rw [hr2, hℓ₁]; omega
        have ha3 : ¬ proverRank p₁ 3 < allocProverCount users p₁ := by rw [hr3, hℓ₁]; omega
        rw [prooPhi_proverAlloc_of_lt ha0, prooPhi_proverAlloc_of_not_lt ha1,
          prooPhi_proverAlloc_of_lt ha2, prooPhi_proverAlloc_of_not_lt ha3,
          hp₁_vals.1, hp₁_vals.2.2.1]
        have htc0 : proverSybilTrueCosts (m := 2) provers 0 0 = 1 := rfl
        have htc2 : proverSybilTrueCosts (m := 2) provers 0 2 = 0 := rfl
        rw [htc0, htc2]
        norm_num
      linarith
    change socialWelfare users (proverSybilTrueCosts provers 0) (prooPhiOutcome users p₁) <
      socialWelfare users (fun k => (provers k).cost) (prooPhiOutcome users provers)
    linarith
  · -- Total user utility: `0 < 364`
    have htu0 : totalUserUtility users (prooPhiOutcome users provers) = 364 := by
      rw [totalUserUtility_eq_sum, Fin.sum_univ_eight]
      have hval : ∀ i : Fin 8,
          outcomeUserUtility (prooPhiOutcome users provers) i (users i) =
            if i.val < 4 then users i - 9 else 0 := fun i => by
        by_cases hi : i.val < 4
        · have hs : userRank users i < cumCap provers (allocProverCount users provers) := by
            rw [userRank_eq_val_of_antitone husers_anti, hℓ₀, hcum₀1]; exact hi
          rw [ite_eq_left hi, prooPhi_userUtility_of_selected hs, hℓ₀, hcum₀1,
            feeAtRank_eq_of_antitone husers_anti (by omega)]
          norm_num [users]
        · have hs : ¬ userRank users i < cumCap provers (allocProverCount users provers) := by
            rw [userRank_eq_val_of_antitone husers_anti, hℓ₀, hcum₀1]; exact hi
          rw [ite_eq_right hi, prooPhi_userUtility_of_not_selected hs]
      simp only [hval]
      norm_num [users]
    have htu1 : totalUserUtility users (prooPhiOutcome users p₁) = 0 := by
      rw [totalUserUtility_eq_sum, Fin.sum_univ_eight]
      have hval : ∀ i : Fin 8,
          outcomeUserUtility (prooPhiOutcome users p₁) i (users i) =
            if i.val < 3 then users i - 100 else 0 := fun i => by
        by_cases hi : i.val < 3
        · have hs : userRank users i < cumCap p₁ (allocProverCount users p₁) := by
            rw [userRank_eq_val_of_antitone husers_anti, hℓ₁, hcum₁2]; exact hi
          rw [ite_eq_left hi, prooPhi_userUtility_of_selected hs, hℓ₁, hcum₁2,
            feeAtRank_eq_of_antitone husers_anti (by omega)]
          norm_num [users]
        · have hs : ¬ userRank users i < cumCap p₁ (allocProverCount users p₁) := by
            rw [userRank_eq_val_of_antitone husers_anti, hℓ₁, hcum₁2]; exact hi
          rw [ite_eq_right hi, prooPhi_userUtility_of_not_selected hs]
      simp only [hval]
      norm_num [users]
    change totalUserUtility users (prooPhiOutcome users p₁) <
      totalUserUtility users (prooPhiOutcome users provers)
    linarith
  · -- User 0 utility: `0 < 91`
    have hu0 : outcomeUserUtility (prooPhiOutcome users provers) 0 (users 0) = 91 := by
      have hs : userRank users 0 < cumCap provers (allocProverCount users provers) := by
        rw [userRank_eq_val_of_antitone husers_anti, hℓ₀, hcum₀1]; omega
      rw [prooPhi_userUtility_of_selected hs, hℓ₀, hcum₀1,
        feeAtRank_eq_of_antitone husers_anti (by omega)]
      norm_num [users]
    have hu1 : outcomeUserUtility (prooPhiOutcome users p₁) 0 (users 0) = 0 := by
      have hs : userRank users 0 < cumCap p₁ (allocProverCount users p₁) := by
        rw [userRank_eq_val_of_antitone husers_anti, hℓ₁, hcum₁2]; omega
      rw [prooPhi_userUtility_of_selected hs, hℓ₁, hcum₁2,
        feeAtRank_eq_of_antitone husers_anti (by omega)]
      norm_num [users]
    change outcomeUserUtility (prooPhiOutcome users p₁) 0 (users 0) <
      outcomeUserUtility (prooPhiOutcome users provers) 0 (users 0)
    linarith

/-- Corollary of `prover_sybil_welfare_counterexample`: the core $Proo\varphi$ mechanism is NOT
prover-Sybil-proof in the sense of Definition 5 (`def:prover-sybil-proof`, `main.tex:377-380`). -/
theorem prooPhi_not_isProverSybilProof : ¬ IsProverSybilProof prooPhiMechanism := by
  rw [isProverSybilProof_iff]
  intro h
  obtain ⟨users, provers, j, splits, hu, hp, hs, hcap, hprof, _, _, hu0⟩ :=
    prover_sybil_welfare_counterexample
  have hres :=
    h users provers j splits hu hp hs hcap (by simpa only [prooPhiMechanism_run] using hprof)
  have hle := hres.1 0
  rw [prooPhiMechanism_run, prooPhiMechanism_run] at hle
  exact not_le.2 hu0 hle

/-- **Sharp repair of Proposition 6 (`prop:sybil-good`, `main.tex:668-672`)**:
Suppose an initially **unallocated** prover `j`
(`allocProverCount users provers ≤ proverRank provers j`) splits into `m` Sybil provers `splits`.
If the Sybil attack is strictly profitable for prover `j`, then:
1. classical social welfare **strictly increases** (by at least prover `j`'s Sybil profit),
2. every user's utility weakly increases, and
3. every other prover's utility weakly increases. -/
theorem prover_sybil_unallocated_welfare_increases {n N m : ℕ}
    (users : Fin n → ℝ) (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) (splits : Fin m → ProverBid)
    (hunalloc : allocProverCount users provers ≤ proverRank provers j)
    (hprof : outcomeProverUtility (prooPhiOutcome users provers) j (provers j).cost <
      proverSybilTotalUtility (prooPhiOutcome users (proverSybilProfile provers j splits))
        (provers j).cost) :
    let out₀ := prooPhiOutcome users provers
    let provers' := proverSybilProfile provers j splits
    let out₁ := prooPhiOutcome users provers'
    socialWelfare users (fun k => (provers k).cost) out₀ <
      socialWelfare users (proverSybilTrueCosts provers j) out₁ ∧
    (∀ i : Fin n,
      outcomeUserUtility out₀ i (users i) ≤ outcomeUserUtility out₁ i (users i)) ∧
    (∀ k : Fin N,
      outcomeProverUtility out₀ (j.succAbove k) (provers (j.succAbove k)).cost ≤
        outcomeProverUtility out₁ (Fin.castAdd m k) (provers (j.succAbove k)).cost) := by
  classical
  set provers' := proverSybilProfile provers j splits
  set out₀ := prooPhiOutcome users provers
  set out₁ := prooPhiOutcome users provers'
  set ℓ₀ := allocProverCount users provers
  set ℓ₁ := allocProverCount users provers'
  -- Step 1: Express prover `j`'s positive Sybil profit to extract `0 < C_syb` and `p_j < p'_{ℓ₁}`
  have hj_zero : outcomeProverUtility out₀ j (provers j).cost = 0 :=
    prooPhi_proverUtility_of_not_lt (not_lt.2 hunalloc)
  set A_syb := Finset.univ.filter fun t : Fin m => proverRank provers' (Fin.natAdd N t) < ℓ₁
  set C_syb : ℕ := ∑ t ∈ A_syb, (splits t).capacity
  have hsyb_eq : proverSybilTotalUtility out₁ (provers j).cost =
      (C_syb : ℝ) * (costAtRank provers' ℓ₁ - (provers j).cost) := by
    rw [proverSybilTotalUtility_eq_sum]
    have hsum : ∑ t : Fin m, outcomeProverUtility out₁ (Fin.natAdd N t) (provers j).cost =
        ∑ t ∈ A_syb,
          ((splits t).capacity : ℝ) * (costAtRank provers' ℓ₁ - (provers j).cost) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : proverRank provers' (Fin.natAdd N t) < ℓ₁
      · rw [ite_eq_left ht, prooPhi_proverUtility_of_lt ht]
        have hcap_t : (provers' (Fin.natAdd N t)).capacity = (splits t).capacity :=
          congrArg ProverBid.capacity (proverSybilProfile_natAdd provers j splits t)
        rw [hcap_t]
      · rw [ite_eq_right ht, prooPhi_proverUtility_of_not_lt ht]
    rw [hsum, ← Finset.sum_mul]
    congr 1
    simp only [C_syb, Nat.cast_sum]
  have hprof_pos : 0 < (C_syb : ℝ) * (costAtRank provers' ℓ₁ - (provers j).cost) := by
    linarith
  have hCsyb_pos : 0 < C_syb := by
    by_contra h0
    have hzero : C_syb = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at hprof_pos
    exact lt_irrefl 0 hprof_pos
  have hp_lt : (provers j).cost < costAtRank provers' ℓ₁ := by
    by_contra hle
    push Not at hle
    have hnp : (C_syb : ℝ) * (costAtRank provers' ℓ₁ - (provers j).cost) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith
  have hℓ₁_pos : 0 < ℓ₁ := by
    by_contra h0
    have hzero : ℓ₁ = 0 := by omega
    have hA_emp : A_syb = ∅ := by
      ext t; simp [A_syb, hzero]
    have : C_syb = 0 := by simp [C_syb, hA_emp]
    omega
  have hf₁ : IsFeasibleIndex users provers' ℓ₁ := feasible_allocProverCount_of_pos hℓ₁_pos
  -- Step 2: Every previously allocated honest prover remains allocated after the split
  set A₀ := Finset.univ.filter fun k : Fin N => proverRank provers (j.succAbove k) < ℓ₀
  set A₁ := Finset.univ.filter fun k : Fin N => proverRank provers' (Fin.castAdd m k) < ℓ₁
  have hA₀_sub : A₀ ⊆ A₁ := by
    intro k hk
    have hk₀ : proverRank provers (j.succAbove k) < ℓ₀ := (Finset.mem_filter.1 hk).2
    have hlt_j : proverRank provers (j.succAbove k) < proverRank provers j :=
      hk₀.trans_le hunalloc
    have hcost_le : (provers (j.succAbove k)).cost ≤ (provers j).cost := by
      rcases proverRank_lt_iff.1 hlt_j with h | ⟨heq, _⟩
      · exact h.le
      · exact heq.le
    refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
    by_contra hge
    push Not at hge
    have hc := costAtRank_le_cost_of_le_rank hge
    have hpeq : (provers' (Fin.castAdd m k)).cost = (provers (j.succAbove k)).cost :=
      congrArg ProverBid.cost (proverSybilProfile_castAdd provers j splits k)
    linarith
  -- Step 3: Decompose cumulative capacities `C₀` and `C₁ = C₀ + C_new + C_syb`
  set A_new := A₁ \ A₀
  set C₀ : ℕ := cumCap provers ℓ₀
  set C₁ : ℕ := cumCap provers' ℓ₁
  set C_new : ℕ := ∑ k ∈ A_new, (provers (j.succAbove k)).capacity
  have hC₀_eq : C₀ = ∑ k ∈ A₀, (provers (j.succAbove k)).capacity := by
    dsimp only [C₀]
    rw [cumCap_eq_sum]
    have himg : (Finset.univ.filter fun x : Fin (N + 1) => proverRank provers x < ℓ₀) =
        A₀.image j.succAbove := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A₀]
      constructor
      · intro hx
        have hne : x ≠ j := fun h => by subst h; omega
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨k, hx, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact hk
    rw [himg, Finset.sum_image (fun a _ b _ h => j.succAbove_right_injective h)]
  have hC₁_eq : C₁ = C₀ + C_new + C_syb := by
    dsimp only [C₁]
    rw [cumCap_eq_sum]
    have himg : (Finset.univ.filter fun x : Fin (N + m) => proverRank provers' x < ℓ₁) =
        A₁.image (Fin.castAdd m) ∪ A_syb.image (Fin.natAdd N) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, A₁, A_syb]
      refine Fin.addCases (fun k => ?_) (fun t => ?_) x
      · constructor
        · intro hk; exact Or.inl ⟨k, hk, rfl⟩
        · rintro (⟨k', hk', heq⟩ | ⟨t, _, heq⟩)
          · exact Fin.castAdd_injective N m heq ▸ hk'
          · exfalso; have := congrArg Fin.val heq; simp at this; omega
      · constructor
        · intro ht; exact Or.inr ⟨t, ht, rfl⟩
        · rintro (⟨k, _, heq⟩ | ⟨t', ht', heq⟩)
          · exfalso; have := congrArg Fin.val heq; simp at this; omega
          · exact Fin.natAdd_injective m N heq ▸ ht'
    have hdisj : Disjoint (A₁.image (Fin.castAdd m)) (A_syb.image (Fin.natAdd N)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx1
      obtain ⟨t, _, heq⟩ := Finset.mem_image.1 hx2
      have := congrArg Fin.val heq; simp at this; omega
    rw [himg, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Fin.castAdd_injective N m h),
      Finset.sum_image (fun a _ b _ h => Fin.natAdd_injective m N h)]
    have hsum1 : ∑ k ∈ A₁, (provers' (Fin.castAdd m k)).capacity =
        ∑ k ∈ A₁, (provers (j.succAbove k)).capacity :=
      Finset.sum_congr rfl fun k _ =>
        congrArg ProverBid.capacity (proverSybilProfile_castAdd provers j splits k)
    have hsum2 : ∑ t ∈ A_syb, (provers' (Fin.natAdd N t)).capacity = C_syb :=
      Finset.sum_congr rfl fun t _ =>
        congrArg ProverBid.capacity (proverSybilProfile_natAdd provers j splits t)
    rw [hsum1, hsum2, ← Finset.sum_sdiff hA₀_sub, add_comm C_new, hC₀_eq]
  have hC₀_lt_C₁ : C₀ < C₁ := by omega
  -- Step 4: Lower-bound the social welfare change
  refine ⟨?_, ?_, ?_⟩
  · -- Classical social welfare strictly increases
    have hU_diff :
        (∑ i : Fin n, if out₁.userSelected i then users i else 0) -
          (∑ i : Fin n, if out₀.userSelected i then users i else 0) ≥
        ((C_new + C_syb : ℕ) : ℝ) * costAtRank provers' ℓ₁ := by
      set U₀ := Finset.univ.filter fun i : Fin n => userRank users i < C₀
      set U₁ := Finset.univ.filter fun i : Fin n => userRank users i < C₁
      have hU₀_sub : U₀ ⊆ U₁ := fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.trans hC₀_lt_C₁⟩
      have hsumU0 : (∑ i : Fin n, if out₀.userSelected i then users i else 0) =
          ∑ i ∈ U₀, users i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : userRank users i < C₀
        · rw [ite_eq_left hi, prooPhi_userSelected_eq_true_iff.2 hi]; simp
        · have hfalse : out₀.userSelected i = false := by
            cases h : out₀.userSelected i
            · rfl
            · exact absurd (prooPhi_userSelected_eq_true_iff.1 h) hi
          rw [ite_eq_right hi, hfalse]; simp
      have hsumU1 : (∑ i : Fin n, if out₁.userSelected i then users i else 0) =
          ∑ i ∈ U₁, users i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : userRank users i < C₁
        · rw [ite_eq_left hi, prooPhi_userSelected_eq_true_iff.2 hi]; simp
        · have hfalse : out₁.userSelected i = false := by
            cases h : out₁.userSelected i
            · rfl
            · exact absurd (prooPhi_userSelected_eq_true_iff.1 h) hi
          rw [ite_eq_right hi, hfalse]; simp
      rw [hsumU1, hsumU0, ← Finset.sum_sdiff hU₀_sub, add_sub_cancel_right]
      have hterm : ∀ i ∈ U₁ \ U₀, costAtRank provers' ℓ₁ ≤ users i := fun i hi => by
        have hi₁ : userRank users i < C₁ := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
        exact hf₁.2.2.trans (feeAtRank_le_of_rank_le hi₁.le hf₁.2.1)
      have hcard_diff : (U₁ \ U₀).card = C_new + C_syb := by
        have hcard0 : U₀.card = C₀ := by
          have h := MultiUnit.card_wins C₀ users
          rw [Fintype.card_fin, min_eq_left (hC₀_lt_C₁.le.trans hf₁.2.1.le)] at h
          refine Eq.trans ?_ h
          congr 1; ext i; rw [Finset.mem_filter, Finset.mem_filter]
          simp [userRank_eq_rank, MultiUnit.Wins]
        have hcard1 : U₁.card = C₁ := by
          have h := MultiUnit.card_wins C₁ users
          rw [Fintype.card_fin, min_eq_left hf₁.2.1.le] at h
          refine Eq.trans ?_ h
          congr 1; ext i; rw [Finset.mem_filter, Finset.mem_filter]
          simp [userRank_eq_rank, MultiUnit.Wins]
        rw [Finset.card_sdiff_of_subset hU₀_sub, hcard1, hcard0]
        omega
      calc ((C_new + C_syb : ℕ) : ℝ) * costAtRank provers' ℓ₁
          = ∑ _i ∈ U₁ \ U₀, costAtRank provers' ℓ₁ := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_diff]
        _ ≤ ∑ i ∈ U₁ \ U₀, users i := Finset.sum_le_sum hterm
    have hP_diff :
        (∑ x : Fin (N + m), (out₁.proverAlloc x : ℝ) * proverSybilTrueCosts provers j x) -
          (∑ x : Fin (N + 1), (out₀.proverAlloc x : ℝ) * (provers x).cost) ≤
        (C_new : ℝ) * costAtRank provers' ℓ₁ + (C_syb : ℝ) * (provers j).cost := by
      have hP0 : (∑ x : Fin (N + 1), (out₀.proverAlloc x : ℝ) * (provers x).cost) =
          ∑ k ∈ A₀, ((provers (j.succAbove k)).capacity : ℝ) * (provers (j.succAbove k)).cost := by
        have hfilt : (Finset.univ.filter fun x : Fin (N + 1) => proverRank provers x < ℓ₀) =
            A₀.image j.succAbove := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A₀]
          constructor
          · intro hx
            have hne : x ≠ j := fun h => by subst h; omega
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨k, hx, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact hk
        have hsum : (∑ x : Fin (N + 1), (out₀.proverAlloc x : ℝ) * (provers x).cost) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) => proverRank provers x < ℓ₀),
              ((provers x).capacity : ℝ) * (provers x).cost := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : proverRank provers x < ℓ₀
          · rw [ite_eq_left hx, prooPhi_proverAlloc_of_lt hx]
          · rw [ite_eq_right hx, prooPhi_proverAlloc_of_not_lt hx]; simp
        rw [hsum, hfilt, Finset.sum_image (fun a _ b _ h => j.succAbove_right_injective h)]
      have hP1 : (∑ x : Fin (N + m), (out₁.proverAlloc x : ℝ) * proverSybilTrueCosts provers j x) =
          (∑ k ∈ A₁, ((provers (j.succAbove k)).capacity : ℝ) * (provers (j.succAbove k)).cost) +
            (C_syb : ℝ) * (provers j).cost := by
        have hsum : (∑ x : Fin (N + m), (out₁.proverAlloc x : ℝ) *
              proverSybilTrueCosts provers j x) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin (N + m) => proverRank provers' x < ℓ₁),
              ((provers' x).capacity : ℝ) * proverSybilTrueCosts provers j x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : proverRank provers' x < ℓ₁
          · rw [ite_eq_left hx, prooPhi_proverAlloc_of_lt hx]
          · rw [ite_eq_right hx, prooPhi_proverAlloc_of_not_lt hx]; simp
        have himg : (Finset.univ.filter fun x : Fin (N + m) => proverRank provers' x < ℓ₁) =
            A₁.image (Fin.castAdd m) ∪ A_syb.image (Fin.natAdd N) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, A₁, A_syb]
          refine Fin.addCases (fun k => ?_) (fun t => ?_) x
          · exact ⟨fun hk => Or.inl ⟨k, hk, rfl⟩, fun h => h.elim
              (fun ⟨k', hk', heq⟩ => Fin.castAdd_injective N m heq ▸ hk')
              (fun ⟨t, _, heq⟩ => by have := congrArg Fin.val heq; simp at this; omega)⟩
          · exact ⟨fun ht => Or.inr ⟨t, ht, rfl⟩, fun h => h.elim
              (fun ⟨k, _, heq⟩ => by have := congrArg Fin.val heq; simp at this; omega)
              (fun ⟨t', ht', heq⟩ => Fin.natAdd_injective m N heq ▸ ht')⟩
        have hdisj : Disjoint (A₁.image (Fin.castAdd m)) (A_syb.image (Fin.natAdd N)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx1
          obtain ⟨t, _, heq⟩ := Finset.mem_image.1 hx2
          have := congrArg Fin.val heq; simp at this; omega
        rw [hsum, himg, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => Fin.castAdd_injective N m h),
          Finset.sum_image (fun a _ b _ h => Fin.natAdd_injective m N h)]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [show provers' (Fin.castAdd m k) = provers (j.succAbove k) from
            proverSybilProfile_castAdd provers j splits k,
            proverSybilTrueCosts_castAdd]
        · have hcongr : ∑ t ∈ A_syb, ((provers' (Fin.natAdd N t)).capacity : ℝ) *
              proverSybilTrueCosts provers j (Fin.natAdd N t) =
              ∑ t ∈ A_syb, ((splits t).capacity : ℝ) * (provers j).cost :=
            Finset.sum_congr rfl fun t _ => by
              rw [show provers' (Fin.natAdd N t) = splits t from
                proverSybilProfile_natAdd provers j splits t,
                proverSybilTrueCosts_natAdd]
          rw [hcongr, ← Finset.sum_mul]
          simp [C_syb]
      rw [hP1, hP0, ← Finset.sum_sdiff hA₀_sub]
      have hnew_le :
          ∑ k ∈ A_new, ((provers (j.succAbove k)).capacity : ℝ) *
              (provers (j.succAbove k)).cost ≤
            (C_new : ℝ) * costAtRank provers' ℓ₁ := by
        have hterm : ∀ k ∈ A_new,
            ((provers (j.succAbove k)).capacity : ℝ) * (provers (j.succAbove k)).cost ≤
              ((provers (j.succAbove k)).capacity : ℝ) * costAtRank provers' ℓ₁ := fun k hk => by
          have hk₁ : proverRank provers' (Fin.castAdd m k) < ℓ₁ :=
            (Finset.mem_filter.1 (Finset.mem_sdiff.1 hk).1).2
          have hc := cost_le_costAtRank_of_rank_le hk₁.le hf₁.1
          rw [show provers' (Fin.castAdd m k) = provers (j.succAbove k) from
            proverSybilProfile_castAdd provers j splits k] at hc
          exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
        calc ∑ k ∈ A_new, ((provers (j.succAbove k)).capacity : ℝ) *
                (provers (j.succAbove k)).cost
            ≤ ∑ k ∈ A_new, ((provers (j.succAbove k)).capacity : ℝ) * costAtRank provers' ℓ₁ :=
              Finset.sum_le_sum hterm
          _ = (C_new : ℝ) * costAtRank provers' ℓ₁ := by
              rw [← Finset.sum_mul]; simp [C_new]
      linarith
    rw [socialWelfare_eq_sub, socialWelfare_eq_sub]
    have hcast : ((C_new + C_syb : ℕ) : ℝ) = (C_new : ℝ) + (C_syb : ℝ) := by push_cast; rfl
    rw [hcast] at hU_diff
    linarith
  · -- Every user weakly improves
    intro i
    by_cases hi₀ : userRank users i < C₀
    · have hi₁ : userRank users i < C₁ := hi₀.trans hC₀_lt_C₁
      rw [prooPhi_userUtility_of_selected hi₀, prooPhi_userUtility_of_selected hi₁]
      have hfee_le : feeAtRank users C₁ ≤ feeAtRank users C₀ :=
        feeAtRank_antitone hC₀_lt_C₁.le hf₁.2.1
      linarith
    · rw [prooPhi_userUtility_of_not_selected hi₀]
      simpa only [prooPhiMechanism_run] using isUserIR_iff.1 prooPhi_isUserIR users provers' i
  · -- Every other honest prover weakly improves
    intro k
    by_cases hk₀ : proverRank provers (j.succAbove k) < ℓ₀
    · have hk₁ : proverRank provers' (Fin.castAdd m k) < ℓ₁ :=
        (Finset.mem_filter.1 (hA₀_sub (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk₀⟩))).2
      rw [prooPhi_proverUtility_of_lt hk₀, prooPhi_proverUtility_of_lt hk₁]
      have hcap_eq :
          (provers' (Fin.castAdd m k)).capacity = (provers (j.succAbove k)).capacity :=
        congrArg ProverBid.capacity (proverSybilProfile_castAdd provers j splits k)
      rw [hcap_eq]
      have hℓ₀_le_j : costAtRank provers ℓ₀ ≤ (provers j).cost :=
        costAtRank_le_cost_of_le_rank hunalloc
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [prooPhi_proverUtility_of_not_lt hk₀]
      have hir := isProverIR_iff.1 prooPhi_isProverIR users provers' (Fin.castAdd m k)
      have hcost_eq : (provers' (Fin.castAdd m k)).cost = (provers (j.succAbove k)).cost :=
        congrArg ProverBid.cost (proverSybilProfile_castAdd provers j splits k)
      simpa only [prooPhiMechanism_run, hcost_eq] using hir

end Papers.arxiv_2404_06495
