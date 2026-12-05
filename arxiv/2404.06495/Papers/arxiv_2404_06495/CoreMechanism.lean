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

public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedScheduling
public import CslibFrontier.GameTheory.Mechanism.MultiUnit
public import CslibFrontier.GameTheory.Mechanism.SingleParameter
public import Papers.arxiv_2404_06495.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Mechanism of $Proo\varphi$ and Propositions 1–3

This module formalizes the core double-auction mechanism $Proo\varphi$ (Section 1.2,
`sec:core-mechanism`, `main.tex:158-166`) and proves its game-theoretic properties from Section 4
(`sec:mechanism-double-auction`, `main.tex:399-563`) as well as the collateral refund bound of
Section 5.1 (`subsec:missing-zkp`, `main.tex:572-583`) of *"$Proo\varphi$: A ZKP Market Mechanism"*
(`arXiv:2404.06495`).

Rankings reuse `Cslib.GameTheory.SingleParameter.MultiUnit.Beats` and `MultiUnit.rank`. For fixed
prover bids, the user side embeds directly as a `Cslib.GameTheory.SingleParameter.Mechanism`; for
fixed user bids and prover capacities, the prover side embeds directly as a
`Cslib.GameTheory.Mechanism.RelatedScheduling.CostMechanism`.

## Main definitions

* `rawAtRank`: the unclamped value at 0-indexed rank `r` under `MultiUnit.rank`.
* `userRank`, `proverRank`, `feeAtRank`, `costAtRank`, `cumCap`: sorted order statistics and
  cumulative prover capacities `\bar{S}_m`.
* `IsFeasibleIndex`, `allocProverCount`: feasibility predicate `p_{j+1} ≤ f_{\bar{S}_j + 1}` and
  clearing prover count `\ell`.
* `prooPhiOutcome`, `prooPhiMechanism`: the core $Proo\varphi$ ZKP market mechanism.
* `prooPhiUserMechanism`, `prooPhiProverCostMechanism`: embeddings into `CslibFrontier` mechanism
  carriers.

## Main results

* `prooPhi_isBudgetBalanced`: Proposition 1 (`prop:new-wbb`, `main.tex:408-411`).
* `prooPhi_isUserDSIC`, `prooPhiUserMechanism_isDSIC`: Proposition 2 (`prop:new-duic`,
  `main.tex:422-425`).
* `prooPhi_isProverDSIC`, `prooPhiProverCostMechanism_isDSIC`: Proposition 3 (`prop:new-dpic`,
  `main.tex:503-506`).
* `prooPhi_isDSIC`, `prooPhi_isUserIR`, `prooPhi_isProverIR`: combined DSIC and individual
  rationality.
* `prooPhi_collateral_refund_covers_fee`: Section 5.1 refund coverage (`subsec:missing-zkp`).
-/

public section

namespace Papers.arxiv_2404_06495

open Cslib.GameTheory.SingleParameter
open Cslib.GameTheory.SingleParameter.MultiUnit

/-! ### Order-Statistic and Single-Update Rank Lemmas -/

section OrderStats

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Unclamped value at 0-indexed descending rank `r` under `MultiUnit.rank`, returning `0` when
`Fintype.card ι ≤ r`. -/
noncomputable def rawAtRank (b : ι → ℝ) (r : ℕ) : ℝ :=
  by
    classical
    exact if h : ∃ i, MultiUnit.rank b i = r then b (Classical.choose h) else 0

/-- If `i` has 0-indexed rank `r`, then `rawAtRank b r = b i`. -/
theorem rawAtRank_eq_of_rank {b : ι → ℝ} {r : ℕ} {i : ι} (hi : MultiUnit.rank b i = r) :
    rawAtRank b r = b i := by
  classical
  have hex : ∃ j, MultiUnit.rank b j = r := ⟨i, hi⟩
  unfold rawAtRank
  rw [dite_eq_left hex, MultiUnit.rank_injective b ((Classical.choose_spec hex).trans hi.symm)]

/-- `rawAtRank b` is antitone on valid ranks `< Fintype.card ι`. -/
theorem rawAtRank_antitone {b : ι → ℝ} {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂)
    (hr₂ : r₂ < Fintype.card ι) : rawAtRank b r₂ ≤ rawAtRank b r₁ := by
  obtain ⟨i₁, hi₁⟩ := MultiUnit.exists_rank_eq (b := b) (h12.trans_lt hr₂)
  obtain ⟨i₂, hi₂⟩ := MultiUnit.exists_rank_eq (b := b) hr₂
  rw [rawAtRank_eq_of_rank hi₁, rawAtRank_eq_of_rank hi₂]
  rcases h12.lt_or_eq with hlt | rfl
  · exact MultiUnit.le_of_beats (MultiUnit.beats_iff_rank_lt.2 (by omega))
  · rw [MultiUnit.rank_injective b (hi₁.trans hi₂.symm)]

/-- Any element at rank `≤ r < card ι` has value at least `rawAtRank b r`. -/
theorem rawAtRank_le_of_rank_le {b : ι → ℝ} {r : ℕ} {i : ι} (hir : MultiUnit.rank b i ≤ r)
    (hr : r < Fintype.card ι) : rawAtRank b r ≤ b i := by
  rw [← rawAtRank_eq_of_rank (r := MultiUnit.rank b i) rfl]
  exact rawAtRank_antitone hir hr

/-- Any element at rank `≥ r` has value at most `rawAtRank b r`. -/
theorem le_rawAtRank_of_le_rank {b : ι → ℝ} {r : ℕ} {i : ι} (hri : r ≤ MultiUnit.rank b i) :
    b i ≤ rawAtRank b r := by
  rw [← rawAtRank_eq_of_rank (r := MultiUnit.rank b i) rfl]
  exact rawAtRank_antitone hri (MultiUnit.rank_lt_card b i)

/-- If more than `r` elements have value at least `c`, then `c ≤ rawAtRank b r`. -/
theorem le_rawAtRank_of_card_ge {b : ι → ℝ} {r : ℕ} {c : ℝ} (hr : r < Fintype.card ι)
    (hcard : r < (Finset.univ.filter fun x => c ≤ b x).card) : c ≤ rawAtRank b r := by
  classical
  obtain ⟨i, hi⟩ := MultiUnit.exists_rank_eq (b := b) hr
  rw [rawAtRank_eq_of_rank hi]
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.univ.filter fun x => c ≤ b x) ⊆
      Finset.univ.filter (fun x => MultiUnit.Beats b x i) := by
    intro x hx
    have hcx : c ≤ b x := (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ x, Or.inl (hlt.trans_le hcx)⟩
  have hle := Finset.card_le_card hsub
  rw [← MultiUnit.rank_def, hi] at hle
  omega

/-- If more than `r` elements have value strictly greater than `c`, then `c < rawAtRank b r`. -/
theorem lt_rawAtRank_of_card_gt {b : ι → ℝ} {r : ℕ} {c : ℝ} (hr : r < Fintype.card ι)
    (hcard : r < (Finset.univ.filter fun x => c < b x).card) : c < rawAtRank b r := by
  classical
  obtain ⟨i, hi⟩ := MultiUnit.exists_rank_eq (b := b) hr
  rw [rawAtRank_eq_of_rank hi]
  by_contra hle
  push Not at hle
  have hsub : (Finset.univ.filter fun x => c < b x) ⊆
      Finset.univ.filter (fun x => MultiUnit.Beats b x i) := by
    intro x hx
    have hcx : c < b x := (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ x, Or.inl (hle.trans_lt hcx)⟩
  have hle' := Finset.card_le_card hsub
  rw [← MultiUnit.rank_def, hi] at hle'
  omega

/-- If at most `r` elements have value strictly greater than `c`, then `rawAtRank b r ≤ c`. -/
theorem rawAtRank_le_of_card_gt {b : ι → ℝ} {r : ℕ} {c : ℝ} (hr : r < Fintype.card ι)
    (hcard : (Finset.univ.filter fun x => c < b x).card ≤ r) : rawAtRank b r ≤ c := by
  classical
  obtain ⟨i, hi⟩ := MultiUnit.exists_rank_eq (b := b) hr
  rw [rawAtRank_eq_of_rank hi]
  by_contra hgt
  push Not at hgt
  have hsub : insert i (Finset.univ.filter fun x => MultiUnit.Beats b x i) ⊆
      Finset.univ.filter (fun x => c < b x) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hxb
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩
    · have hb : MultiUnit.Beats b x i := (Finset.mem_filter.1 hxb).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt.trans_le (MultiUnit.le_of_beats hb)⟩
  have hi_not : i ∉ Finset.univ.filter (fun x => MultiUnit.Beats b x i) := fun hm =>
    MultiUnit.beats_irrefl b i (Finset.mem_filter.1 hm).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi_not, ← MultiUnit.rank_def, hi] at hle
  omega

/-- If at most `r` elements have value at least `c`, then `rawAtRank b r < c`. -/
theorem rawAtRank_lt_of_card_ge {b : ι → ℝ} {r : ℕ} {c : ℝ} (hr : r < Fintype.card ι)
    (hcard : (Finset.univ.filter fun x => c ≤ b x).card ≤ r) : rawAtRank b r < c := by
  classical
  obtain ⟨i, hi⟩ := MultiUnit.exists_rank_eq (b := b) hr
  rw [rawAtRank_eq_of_rank hi]
  by_contra hge
  push Not at hge
  have hsub : insert i (Finset.univ.filter fun x => MultiUnit.Beats b x i) ⊆
      Finset.univ.filter (fun x => c ≤ b x) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hxb
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
    · have hb : MultiUnit.Beats b x i := (Finset.mem_filter.1 hxb).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hge.trans (MultiUnit.le_of_beats hb)⟩
  have hi_not : i ∉ Finset.univ.filter (fun x => MultiUnit.Beats b x i) := fun hm =>
    MultiUnit.beats_irrefl b i (Finset.mem_filter.1 hm).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi_not, ← MultiUnit.rank_def, hi] at hle
  omega

private theorem rank_eq_card_others_add_beats (b : ι → ℝ) (i x : ι)
    [DecidablePred fun y => MultiUnit.Beats b y x] [Decidable (MultiUnit.Beats b i x)] :
    MultiUnit.rank b x =
      ((Finset.univ.erase i).filter fun y => MultiUnit.Beats b y x).card +
        if MultiUnit.Beats b i x then 1 else 0 := by
  classical
  rw [MultiUnit.rank_def]
  have hconv : (Finset.univ.filter fun y => MultiUnit.Beats b y x) =
      (if MultiUnit.Beats b i x then {i} else ∅) ∪
        ((Finset.univ.erase i).filter fun y => MultiUnit.Beats b y x) := by
    ext y
    by_cases hyi : y = i
    · subst hyi
      by_cases hb : MultiUnit.Beats b y x <;> simp [hb]
    · by_cases hb : MultiUnit.Beats b i x <;> simp [hb, hyi]
  have heq_f : (@Finset.filter _ (fun j => MultiUnit.Beats b j x)
      (Classical.decPred _) Finset.univ) =
      (Finset.univ.filter fun y => MultiUnit.Beats b y x) := by
    ext y; simp
  rw [heq_f, hconv, Finset.card_union_of_disjoint]
  · by_cases hb : MultiUnit.Beats b i x
    · simp only [ite_eq_left hb, Finset.card_singleton]; omega
    · simp only [ite_eq_right hb, Finset.card_empty, zero_add, add_zero]
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyi : y = i := by
      by_cases hb : MultiUnit.Beats b i x
      · simpa [hb] using hy1
      · simp [hb] at hy1
    subst hyi
    simp at hy2

private theorem filter_beats_erase_update (b : ι → ℝ) (i : ι) (z : ℝ) {x : ι} (hxi : x ≠ i)
    [DecidablePred fun y => MultiUnit.Beats (Function.update b i z) y x]
    [DecidablePred fun y => MultiUnit.Beats b y x] :
    (Finset.univ.erase i).filter (fun y => MultiUnit.Beats (Function.update b i z) y x) =
      (Finset.univ.erase i).filter (fun y => MultiUnit.Beats b y x) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor <;> rintro ⟨hyi, hb⟩
  · refine ⟨hyi, ?_⟩
    simpa only [MultiUnit.Beats, Function.update_of_ne hyi, Function.update_of_ne hxi] using hb
  · refine ⟨hyi, ?_⟩
    simpa only [MultiUnit.Beats, Function.update_of_ne hyi, Function.update_of_ne hxi] using hb

/-- **Order-statistic invariance above `k`**: if bidder `i` stays strictly inside the top `k`
both before and after updating its bid to `z`, then every element of rank `≥ k` retains its exact
rank. -/
theorem rank_update_eq_of_le {b : ι → ℝ} {i : ι} {z : ℝ} {k : ℕ}
    (hi : MultiUnit.rank b i < k) (hi' : MultiUnit.rank (Function.update b i z) i < k)
    {x : ι} (hx : k ≤ MultiUnit.rank b x) :
    MultiUnit.rank (Function.update b i z) x = MultiUnit.rank b x := by
  classical
  have hxi : x ≠ i := fun h => by subst h; omega
  have hbi : MultiUnit.Beats b i x := MultiUnit.beats_iff_rank_lt.2 (hi.trans_le hx)
  have h1 := rank_eq_card_others_add_beats b i x
  have h2 := rank_eq_card_others_add_beats (Function.update b i z) i x
  rw [filter_beats_erase_update b i z hxi] at h2
  rw [ite_eq_left hbi] at h1
  have hbi' : MultiUnit.Beats (Function.update b i z) i x := by
    by_contra hnot
    have hlt : MultiUnit.rank (Function.update b i z) x <
        MultiUnit.rank (Function.update b i z) i :=
      MultiUnit.beats_iff_rank_lt.1 ((MultiUnit.beats_trichotomous hxi).resolve_right hnot)
    rw [ite_eq_right hnot, add_zero] at h2
    omega
  rw [ite_eq_left hbi'] at h2
  omega

/-- If bidder `i` stays strictly inside the top `k` before and after updating its bid to `z`, then
the top-`k` finset is unchanged. -/
theorem filter_rank_lt_update_eq {b : ι → ℝ} {i : ι} {z : ℝ} {k : ℕ}
    (hi : MultiUnit.rank b i < k) (hi' : MultiUnit.rank (Function.update b i z) i < k) :
    (Finset.univ.filter fun x => MultiUnit.rank (Function.update b i z) x < k) =
      (Finset.univ.filter fun x => MultiUnit.rank b x < k) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h'
    by_contra hge
    push Not at hge
    have heq := rank_update_eq_of_le hi hi' hge
    omega
  · intro h
    by_contra hge'
    push Not at hge'
    have hupd : Function.update (Function.update b i z) i (b i) = b := by
      ext y
      by_cases hy : y = i
      · subst hy; simp
      · simp [hy]
    have hi'' : MultiUnit.rank (Function.update (Function.update b i z) i (b i)) i < k := by
      simpa only [hupd] using hi
    have heq := rank_update_eq_of_le hi' hi'' hge'
    rw [hupd] at heq
    omega

/-- If bidder `i` stays strictly inside the top `k` before and after updating its bid to `z`, then
every order statistic at rank `r ≥ k` is unchanged. -/
theorem rawAtRank_update_eq {b : ι → ℝ} {i : ι} {z : ℝ} {k r : ℕ}
    (hi : MultiUnit.rank b i < k) (hi' : MultiUnit.rank (Function.update b i z) i < k)
    (hkr : k ≤ r) (hr : r < Fintype.card ι) :
    rawAtRank (Function.update b i z) r = rawAtRank b r := by
  obtain ⟨x, hx⟩ := MultiUnit.exists_rank_eq (b := b) hr
  have hx' : MultiUnit.rank (Function.update b i z) x = r :=
    (rank_update_eq_of_le hi hi' (hx ▸ hkr)).trans hx
  have hxi : x ≠ i := fun h => by subst h; omega
  rw [rawAtRank_eq_of_rank hx', rawAtRank_eq_of_rank hx, Function.update_of_ne hxi]

/-- **Critical threshold lemma**: if updating bidder `i` puts `i` inside the top `k` and the
`(k+1)`-st order statistic of the updated profile is strictly below `b i`, then `i` was already
inside the top `k` under `b`. -/
theorem rank_lt_of_rawAtRank_update_lt {b : ι → ℝ} {i : ι} {z : ℝ} {k : ℕ}
    (hi' : MultiUnit.rank (Function.update b i z) i < k)
    (hk : k < Fintype.card ι) (hlt : rawAtRank (Function.update b i z) k < b i) :
    MultiUnit.rank b i < k := by
  classical
  obtain ⟨x, hx⟩ := MultiUnit.exists_rank_eq (b := Function.update b i z) hk
  have hxi : x ≠ i := fun h => by subst h; omega
  have hbx : b x < b i := by
    rw [rawAtRank_eq_of_rank hx, Function.update_of_ne hxi] at hlt
    exact hlt
  have hbi' : MultiUnit.Beats (Function.update b i z) i x :=
    MultiUnit.beats_iff_rank_lt.2 (hx ▸ hi')
  have hx_card := rank_eq_card_others_add_beats (Function.update b i z) i x
  rw [hx, filter_beats_erase_update b i z hxi, ite_eq_left hbi'] at hx_card
  have hsub : (Finset.univ.filter fun y => MultiUnit.Beats b y i) ⊆
      (Finset.univ.erase i).filter (fun y => MultiUnit.Beats b y x) := by
    intro y hy
    have hbyi : MultiUnit.Beats b y i := (Finset.mem_filter.1 hy).2
    have hyi : y ≠ i := fun h => MultiUnit.beats_irrefl b i (h ▸ hbyi)
    refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyi, Finset.mem_univ y⟩, Or.inl ?_⟩
    exact hbx.trans_le (MultiUnit.le_of_beats hbyi)
  have hle := Finset.card_le_card hsub
  rw [← MultiUnit.rank_def] at hle
  omega

end OrderStats

/-! ### Core Mechanism of $Proo\varphi$ (Section 1.2) -/

/-- 0-indexed rank of user `i` in descending order of fee bids (smaller index breaks ties). -/
noncomputable def userRank {n : ℕ} (users : Fin n → ℝ) (i : Fin n) : ℕ :=
  MultiUnit.rank users i

/-- 0-indexed rank of prover `j` in ascending order of unit costs (smaller index breaks ties). -/
noncomputable def proverRank {N : ℕ} (provers : Fin N → ProverBid) (j : Fin N) : ℕ :=
  MultiUnit.rank (fun k => -(provers k).cost) j

/-- The `(r + 1)`-st highest user fee bid `f_{r+1}` (0-indexed). -/
noncomputable def feeAtRank {n : ℕ} (users : Fin n → ℝ) (r : ℕ) : ℝ :=
  rawAtRank users r

/-- The `(r + 1)`-st lowest prover unit cost `p_{r+1}` (0-indexed). -/
noncomputable def costAtRank {N : ℕ} (provers : Fin N → ProverBid) (r : ℕ) : ℝ :=
  -rawAtRank (fun k => -(provers k).cost) r

/-- Cumulative capacity `\bar{S}_m` of the `m` lowest-cost provers (`main.tex:160`). -/
noncomputable def cumCap {N : ℕ} (provers : Fin N → ProverBid) (m : ℕ) : ℕ :=
  by
    classical
    exact ∑ k ∈ Finset.univ.filter (fun k => proverRank provers k < m), (provers k).capacity

theorem userRank_lt {n : ℕ} (users : Fin n → ℝ) (i : Fin n) : userRank users i < n := by
  simpa [userRank] using MultiUnit.rank_lt_card users i

theorem userRank_eq_rank {n : ℕ} (users : Fin n → ℝ) (i : Fin n) :
    userRank users i = MultiUnit.rank users i := by
  rfl

theorem proverRank_eq_rank {N : ℕ} (provers : Fin N → ProverBid) (j : Fin N) :
    proverRank provers j = MultiUnit.rank (fun k => -(provers k).cost) j := by
  rfl

theorem cumCap_eq_sum {N : ℕ} (provers : Fin N → ProverBid) (m : ℕ) :
    cumCap provers m =
      ∑ k ∈ Finset.univ.filter (fun k => proverRank provers k < m), (provers k).capacity := by
  classical
  unfold cumCap
  rfl

theorem le_feeAtRank_of_card_ge {n : ℕ} {users : Fin n → ℝ} {r : ℕ} {c : ℝ}
    [DecidablePred fun x : Fin n => c ≤ users x] (hr : r < n)
    (hcard : r < (Finset.univ.filter fun x : Fin n => c ≤ users x).card) :
    c ≤ feeAtRank users r := by
  classical
  obtain ⟨i, hi⟩ := MultiUnit.exists_rank_eq (b := users) (by simpa using hr)
  rw [feeAtRank, rawAtRank_eq_of_rank hi]
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.univ.filter fun x : Fin n => c ≤ users x) ⊆
      Finset.univ.filter (fun x : Fin n => MultiUnit.Beats users x i) := by
    intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ x, Or.inl (hlt.trans_le (Finset.mem_filter.1 hx).2)⟩
  have hle := Finset.card_le_card hsub
  rw [← MultiUnit.rank_def, hi] at hle
  omega

theorem le_costAtRank_of_card_lt {N : ℕ} {provers : Fin N → ProverBid} {r : ℕ} {c : ℝ}
    [inst : DecidablePred fun k : Fin N => (provers k).cost < c] (hr : r < N)
    (hcard : (Finset.univ.filter fun k : Fin N => (provers k).cost < c).card ≤ r) :
    c ≤ costAtRank provers r := by
  classical
  have heq : (@Finset.filter _ (fun k : Fin N => -c < -(provers k).cost)
      (Classical.decPred _) Finset.univ) =
      @Finset.filter _ (fun k : Fin N => (provers k).cost < c) inst Finset.univ := by
    ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor <;> intro h <;> linarith
  have hgt_card : (@Finset.filter _ (fun k : Fin N => -c < -(provers k).cost)
      (Classical.decPred _) Finset.univ).card ≤ r :=
    (congrArg Finset.card heq).le.trans hcard
  have hraw := rawAtRank_le_of_card_gt (b := fun k : Fin N => -(provers k).cost)
    (by simpa using hr) (by convert hgt_card using 2)
  simp only [costAtRank]
  linarith

theorem proverRank_lt {N : ℕ} (provers : Fin N → ProverBid) (j : Fin N) :
    proverRank provers j < N := by
  simpa [proverRank] using MultiUnit.rank_lt_card (fun k => -(provers k).cost) j

theorem userRank_injective {n : ℕ} (users : Fin n → ℝ) : Function.Injective (userRank users) :=
  MultiUnit.rank_injective users

theorem proverRank_injective {N : ℕ} (provers : Fin N → ProverBid) :
    Function.Injective (proverRank provers) :=
  MultiUnit.rank_injective (fun k => -(provers k).cost)

theorem exists_userRank_eq {n : ℕ} (users : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    ∃ i : Fin n, userRank users i = r :=
  MultiUnit.exists_rank_eq (b := users) (by simpa using hr)

theorem exists_proverRank_eq {N : ℕ} (provers : Fin N → ProverBid) {r : ℕ} (hr : r < N) :
    ∃ j : Fin N, proverRank provers j = r :=
  MultiUnit.exists_rank_eq (b := fun k => -(provers k).cost) (by simpa using hr)

theorem proverRank_lt_iff {N : ℕ} {provers : Fin N → ProverBid} {j₁ j₂ : Fin N} :
    proverRank provers j₁ < proverRank provers j₂ ↔
      (provers j₁).cost < (provers j₂).cost ∨
        ((provers j₁).cost = (provers j₂).cost ∧ j₁ < j₂) := by
  rw [proverRank, proverRank, ← MultiUnit.beats_iff_rank_lt, MultiUnit.Beats]
  constructor
  · rintro (h | ⟨heq, hlt⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hlt⟩
  · rintro (h | ⟨heq, hlt⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hlt⟩

theorem feeAtRank_eq_of_rank {n : ℕ} {users : Fin n → ℝ} {r : ℕ} {i : Fin n}
    (hi : userRank users i = r) : feeAtRank users r = users i :=
  rawAtRank_eq_of_rank hi

theorem costAtRank_eq_of_rank {N : ℕ} {provers : Fin N → ProverBid} {r : ℕ} {j : Fin N}
    (hj : proverRank provers j = r) : costAtRank provers r = (provers j).cost := by
  simp [costAtRank, rawAtRank_eq_of_rank hj]

theorem feeAtRank_antitone {n : ℕ} {users : Fin n → ℝ} {r₁ r₂ : ℕ}
    (h12 : r₁ ≤ r₂) (hr₂ : r₂ < n) : feeAtRank users r₂ ≤ feeAtRank users r₁ :=
  rawAtRank_antitone h12 (by simpa using hr₂)

theorem costAtRank_monotone {N : ℕ} {provers : Fin N → ProverBid} {r₁ r₂ : ℕ}
    (h12 : r₁ ≤ r₂) (hr₂ : r₂ < N) : costAtRank provers r₁ ≤ costAtRank provers r₂ := by
  exact neg_le_neg (rawAtRank_antitone h12 (by simpa using hr₂))

theorem feeAtRank_le_of_rank_le {n : ℕ} {users : Fin n → ℝ} {r : ℕ} {i : Fin n}
    (hir : userRank users i ≤ r) (hr : r < n) : feeAtRank users r ≤ users i :=
  rawAtRank_le_of_rank_le hir (by simpa using hr)

theorem le_feeAtRank_of_le_rank {n : ℕ} {users : Fin n → ℝ} {r : ℕ} {i : Fin n}
    (hri : r ≤ userRank users i) : users i ≤ feeAtRank users r :=
  le_rawAtRank_of_le_rank hri

theorem cost_le_costAtRank_of_rank_le {N : ℕ} {provers : Fin N → ProverBid} {r : ℕ} {j : Fin N}
    (hjr : proverRank provers j ≤ r) (hr : r < N) : (provers j).cost ≤ costAtRank provers r := by
  have h := rawAtRank_le_of_rank_le (b := fun k => -(provers k).cost) hjr (by simpa using hr)
  simp only [costAtRank]
  linarith

theorem costAtRank_le_cost_of_le_rank {N : ℕ} {provers : Fin N → ProverBid} {r : ℕ} {j : Fin N}
    (hrj : r ≤ proverRank provers j) : costAtRank provers r ≤ (provers j).cost := by
  have h := le_rawAtRank_of_le_rank (b := fun k => -(provers k).cost) hrj
  simp only [costAtRank]
  linarith

@[simp]
theorem cumCap_zero {N : ℕ} (provers : Fin N → ProverBid) : cumCap provers 0 = 0 := by
  classical
  simp [cumCap]

theorem cumCap_mono {N : ℕ} (provers : Fin N → ProverBid) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    cumCap provers m₁ ≤ cumCap provers m₂ := by
  classical
  refine Finset.sum_le_sum_of_subset fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.trans_le h

theorem cumCap_succ_of_rank {N : ℕ} {provers : Fin N → ProverBid} {m : ℕ} {j : Fin N}
    (hj : proverRank provers j = m) :
    cumCap provers (m + 1) = cumCap provers m + (provers j).capacity := by
  classical
  unfold cumCap
  have hfilt : (Finset.univ.filter fun k => proverRank provers k < m + 1) =
      insert j (Finset.univ.filter fun k => proverRank provers k < m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Nat.lt_succ_iff]
    constructor
    · intro hle
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (proverRank_injective provers (heq.trans hj.symm))
    · rintro (rfl | hlt)
      · exact hj.le
      · exact hlt.le
  have hj_not : j ∉ Finset.univ.filter (fun k => proverRank provers k < m) := by
    simp [hj]
  rw [hfilt, Finset.sum_insert hj_not, add_comm]

/-- A 0-indexed count `j` is **feasible** in $Proo\varphi$ if prover `j + 1` (0-indexed `j`) and
task `\bar{S}_j + 1` (0-indexed `\bar{S}_j`) both exist and `p_{j+1} ≤ f_{\bar{S}_j + 1}`
(`main.tex:161, 180`). -/
@[expose] def IsFeasibleIndex {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid)
    (j : ℕ) : Prop :=
  j < N ∧ cumCap provers j < n ∧ costAtRank provers j ≤ feeAtRank users (cumCap provers j)

/-- Feasibility is downward-closed: if `j₂` is feasible and `j₁ ≤ j₂`, then `j₁` is feasible. -/
theorem IsFeasibleIndex.downward {n N : ℕ} {users : Fin n → ℝ} {provers : Fin N → ProverBid}
    {j₁ j₂ : ℕ} (h₂ : IsFeasibleIndex users provers j₂) (h12 : j₁ ≤ j₂) :
    IsFeasibleIndex users provers j₁ := by
  have hcap : cumCap provers j₁ ≤ cumCap provers j₂ := cumCap_mono provers h12
  refine ⟨h12.trans_lt h₂.1, hcap.trans_lt h₂.2.1, ?_⟩
  exact (costAtRank_monotone h12 h₂.1).trans
    (h₂.2.2.trans (feeAtRank_antitone hcap h₂.2.1))

/-- Number `\ell` of allocated provers in $Proo\varphi$: the largest feasible index `j < N`, or
`0` if no positive index is feasible (`main.tex:161`). -/
noncomputable def allocProverCount {n N : ℕ} (users : Fin n → ℝ)
    (provers : Fin N → ProverBid) : ℕ :=
  by
    classical
    exact ((Finset.range N).filter fun j => IsFeasibleIndex users provers j).sup id

theorem le_allocProverCount_of_feasible {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : ℕ} (hj : IsFeasibleIndex users provers j) :
    j ≤ allocProverCount users provers := by
  classical
  have hmem : j ∈ (Finset.range N).filter fun k => IsFeasibleIndex users provers k :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hj.1, hj⟩
  exact Finset.le_sup (f := id) hmem

theorem allocProverCount_le_of_not_feasible {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {k : ℕ}
    (h : ∀ j, k < j → ¬ IsFeasibleIndex users provers j) :
    allocProverCount users provers ≤ k := by
  classical
  refine Finset.sup_le fun j hj => ?_
  by_contra hgt
  push Not at hgt
  exact h j hgt (Finset.mem_filter.1 hj).2

theorem feasible_allocProverCount_of_pos {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} (hpos : 0 < allocProverCount users provers) :
    IsFeasibleIndex users provers (allocProverCount users provers) := by
  classical
  set S := (Finset.range N).filter fun j => IsFeasibleIndex users provers j
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : allocProverCount users provers = 0 := by simp [allocProverCount, S, hemp]
    omega
  obtain ⟨j, hjS, hjeq⟩ := Finset.exists_mem_eq_sup S hne id
  have hℓ : allocProverCount users provers = j := hjeq
  rw [hℓ]
  exact (Finset.mem_filter.1 hjS).2

theorem not_feasible_of_allocProverCount_lt {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : ℕ} (h : allocProverCount users provers < j) :
    ¬ IsFeasibleIndex users provers j := fun hf =>
  not_lt.2 (le_allocProverCount_of_feasible hf) h

theorem allocProverCount_eq_zero_iff {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} :
    allocProverCount users provers = 0 ↔ ¬ IsFeasibleIndex users provers 1 := by
  constructor
  · intro h0 hf
    have := le_allocProverCount_of_feasible hf
    omega
  · intro hnf
    have hle : allocProverCount users provers ≤ 0 :=
      allocProverCount_le_of_not_feasible fun j hj hf => hnf (hf.downward hj)
    omega

theorem allocProverCount_eq_iff_of_pos {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {k : ℕ} (hk : 0 < k) :
    allocProverCount users provers = k ↔
      IsFeasibleIndex users provers k ∧ ¬ IsFeasibleIndex users provers (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨feasible_allocProverCount_of_pos hk,
      not_feasible_of_allocProverCount_lt (Nat.lt_succ_self _)⟩
  · rintro ⟨hfk, hnfk⟩
    exact le_antisymm
      (allocProverCount_le_of_not_feasible fun j hj hf => hnfk (hf.downward hj))
      (le_allocProverCount_of_feasible hfk)

/-- Outcome of the core $Proo\varphi$ mechanism (`main.tex:158-166`). -/
noncomputable def prooPhiOutcome {n N : ℕ} (users : Fin n → ℝ)
    (provers : Fin N → ProverBid) : MarketOutcome n N :=
  let ℓ := allocProverCount users provers
  { userSelected := fun i =>
      @decide (userRank users i < cumCap provers ℓ) (Classical.propDecidable _)
    userPayment := fun i =>
      @ite ℝ (userRank users i < cumCap provers ℓ) (Classical.propDecidable _)
        (feeAtRank users (cumCap provers ℓ)) 0
    proverAlloc := fun j =>
      @ite ℕ (proverRank provers j < ℓ) (Classical.propDecidable _) (provers j).capacity 0
    proverPayment := fun j =>
      @ite ℝ (proverRank provers j < ℓ) (Classical.propDecidable _)
        (((provers j).capacity : ℝ) * costAtRank provers ℓ) 0 }

/-- The core $Proo\varphi$ ZKP market mechanism (`main.tex:158-166`). -/
noncomputable def prooPhiMechanism : ZKPMarketMechanism where
  run := prooPhiOutcome

@[simp]
theorem prooPhiMechanism_run {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) :
    prooPhiMechanism.run users provers = prooPhiOutcome users provers := by
  rfl

/-! ### Semantic Accessor Lemmas for `prooPhiOutcome` -/

theorem prooPhi_userSelected_eq_true_iff {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {i : Fin n} :
    (prooPhiOutcome users provers).userSelected i = true ↔
      userRank users i < cumCap provers (allocProverCount users provers) := by
  classical
  simp [prooPhiOutcome]

theorem prooPhi_userPayment_of_selected {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {i : Fin n}
    (hi : userRank users i < cumCap provers (allocProverCount users provers)) :
    (prooPhiOutcome users provers).userPayment i =
      feeAtRank users (cumCap provers (allocProverCount users provers)) := by
  classical
  simp [prooPhiOutcome, hi]

theorem prooPhi_userPayment_of_not_selected {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {i : Fin n}
    (hi : ¬ userRank users i < cumCap provers (allocProverCount users provers)) :
    (prooPhiOutcome users provers).userPayment i = 0 := by
  classical
  simp [prooPhiOutcome, hi]

theorem prooPhi_userUtility_of_selected {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {i : Fin n} {v : ℝ}
    (hi : userRank users i < cumCap provers (allocProverCount users provers)) :
    outcomeUserUtility (prooPhiOutcome users provers) i v =
      v - feeAtRank users (cumCap provers (allocProverCount users provers)) := by
  rw [outcomeUserUtility_of_selected (prooPhi_userSelected_eq_true_iff.2 hi),
    prooPhi_userPayment_of_selected hi]

theorem prooPhi_userUtility_of_not_selected {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {i : Fin n} {v : ℝ}
    (hi : ¬ userRank users i < cumCap provers (allocProverCount users provers)) :
    outcomeUserUtility (prooPhiOutcome users provers) i v = 0 := by
  have hsel : (prooPhiOutcome users provers).userSelected i = false := by
    cases h : (prooPhiOutcome users provers).userSelected i
    · rfl
    · exact absurd (prooPhi_userSelected_eq_true_iff.1 h) hi
  rw [outcomeUserUtility_of_not_selected hsel, prooPhi_userPayment_of_not_selected hi, neg_zero]

theorem prooPhi_proverAlloc_of_lt {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : Fin N}
    (hj : proverRank provers j < allocProverCount users provers) :
    (prooPhiOutcome users provers).proverAlloc j = (provers j).capacity := by
  classical
  simp [prooPhiOutcome, hj]

theorem prooPhi_proverAlloc_of_not_lt {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : Fin N}
    (hj : ¬ proverRank provers j < allocProverCount users provers) :
    (prooPhiOutcome users provers).proverAlloc j = 0 := by
  classical
  simp [prooPhiOutcome, hj]

theorem prooPhi_proverPayment_of_lt {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : Fin N}
    (hj : proverRank provers j < allocProverCount users provers) :
    (prooPhiOutcome users provers).proverPayment j =
      ((provers j).capacity : ℝ) * costAtRank provers (allocProverCount users provers) := by
  classical
  simp [prooPhiOutcome, hj]

theorem prooPhi_proverPayment_of_not_lt {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : Fin N}
    (hj : ¬ proverRank provers j < allocProverCount users provers) :
    (prooPhiOutcome users provers).proverPayment j = 0 := by
  classical
  simp [prooPhiOutcome, hj]

theorem prooPhi_proverUtility_of_lt {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : Fin N} {c : ℝ}
    (hj : proverRank provers j < allocProverCount users provers) :
    outcomeProverUtility (prooPhiOutcome users provers) j c =
      ((provers j).capacity : ℝ) * (costAtRank provers (allocProverCount users provers) - c) := by
  rw [outcomeProverUtility_eq_sub, prooPhi_proverAlloc_of_lt hj, prooPhi_proverPayment_of_lt hj]
  linarith

theorem prooPhi_proverUtility_of_not_lt {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {j : Fin N} {c : ℝ}
    (hj : ¬ proverRank provers j < allocProverCount users provers) :
    outcomeProverUtility (prooPhiOutcome users provers) j c = 0 := by
  rw [outcomeProverUtility_of_alloc_zero (prooPhi_proverAlloc_of_not_lt hj),
    prooPhi_proverPayment_of_not_lt hj]

/-! ### Individual Rationality and Proposition 1 (Budget Balance) -/

/-- Truthful users always receive nonnegative utility under $Proo\varphi$. -/
theorem prooPhi_isUserIR : IsUserIR prooPhiMechanism := by
  rw [isUserIR_iff]
  intro n N users provers i
  change 0 ≤ outcomeUserUtility (prooPhiOutcome users provers) i (users i)
  by_cases hsel : userRank users i < cumCap provers (allocProverCount users provers)
  · rw [prooPhi_userUtility_of_selected hsel]
    have hℓ_pos : 0 < allocProverCount users provers := by
      by_contra h0
      have hℓ0 : allocProverCount users provers = 0 := by omega
      rw [hℓ0, cumCap_zero] at hsel
      omega
    have hf := feasible_allocProverCount_of_pos hℓ_pos
    exact sub_nonneg.2 (feeAtRank_le_of_rank_le hsel.le hf.2.1)
  · rw [prooPhi_userUtility_of_not_selected hsel]

/-- Truthful provers always receive nonnegative utility under $Proo\varphi$. -/
theorem prooPhi_isProverIR : IsProverIR prooPhiMechanism := by
  rw [isProverIR_iff]
  intro n N users provers j
  change 0 ≤ outcomeProverUtility (prooPhiOutcome users provers) j (provers j).cost
  by_cases hall : proverRank provers j < allocProverCount users provers
  · rw [prooPhi_proverUtility_of_lt hall]
    have hℓ_pos : 0 < allocProverCount users provers := Nat.zero_lt_of_lt hall
    have hf := feasible_allocProverCount_of_pos hℓ_pos
    have hle : (provers j).cost ≤ costAtRank provers (allocProverCount users provers) :=
      cost_le_costAtRank_of_rank_le hall.le hf.1
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hle)
  · rw [prooPhi_proverUtility_of_not_lt hall]

/-- **Proposition 1 (`prop:new-wbb`, `main.tex:408-411`)**:
The $Proo\varphi$ core mechanism is budget-balanced. -/
theorem prooPhi_isBudgetBalanced : IsBudgetBalanced prooPhiMechanism := by
  classical
  rw [isBudgetBalanced_iff]
  intro n N users provers
  change totalProverPayments (prooPhiOutcome users provers) ≤
    totalUserPayments (prooPhiOutcome users provers)
  set ℓ := allocProverCount users provers
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓpos
  · have hU : totalUserPayments (prooPhiOutcome users provers) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      refine prooPhi_userPayment_of_not_selected ?_
      change ¬ userRank users i < cumCap provers ℓ
      rw [hℓ0, cumCap_zero]; omega
    have hP : totalProverPayments (prooPhiOutcome users provers) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      refine prooPhi_proverPayment_of_not_lt ?_
      change ¬ proverRank provers j < ℓ
      rw [hℓ0]; omega
    rw [hU, hP]
  · have hf : IsFeasibleIndex users provers ℓ := feasible_allocProverCount_of_pos hℓpos
    have hU : totalUserPayments (prooPhiOutcome users provers) =
        (cumCap provers ℓ : ℝ) * feeAtRank users (cumCap provers ℓ) := by
      rw [totalUserPayments_eq_sum]
      have hsum : ∑ i : Fin n, (prooPhiOutcome users provers).userPayment i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => userRank users i < cumCap provers ℓ),
            feeAtRank users (cumCap provers ℓ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : userRank users i < cumCap provers ℓ
        · rw [ite_eq_left hi]; exact prooPhi_userPayment_of_selected hi
        · rw [ite_eq_right hi]; exact prooPhi_userPayment_of_not_selected hi
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hcard :
          (Finset.univ.filter (fun i : Fin n => userRank users i < cumCap provers ℓ)).card =
            cumCap provers ℓ := by
        have h := MultiUnit.card_wins (cumCap provers ℓ) users
        rw [Fintype.card_fin, min_eq_left hf.2.1.le] at h
        refine Eq.trans ?_ h
        congr 1
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        simp [userRank, MultiUnit.Wins]
      rw [hcard]
    have hP : totalProverPayments (prooPhiOutcome users provers) =
        (cumCap provers ℓ : ℝ) * costAtRank provers ℓ := by
      rw [totalProverPayments_eq_sum]
      have hsum : ∑ j : Fin N, (prooPhiOutcome users provers).proverPayment j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => proverRank provers j < ℓ),
            ((provers j).capacity : ℝ) * costAtRank provers ℓ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : proverRank provers j < ℓ
        · rw [ite_eq_left hj]; exact prooPhi_proverPayment_of_lt hj
        · rw [ite_eq_right hj]; exact prooPhi_proverPayment_of_not_lt hj
      rw [hsum, ← Finset.sum_mul]
      congr 1
      unfold cumCap
      push_cast
      rfl
    rw [hU, hP]
    exact mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

/-! ### Proposition 2 (User DSIC) and `CslibFrontier` Single-Parameter Bridge -/

/-- **Proposition 2 (`prop:new-duic`, `main.tex:422-425`)**:
The $Proo\varphi$ core mechanism is User DSIC (UDSIC). -/
theorem prooPhi_isUserDSIC : IsUserDSIC prooPhiMechanism := by
  rw [isUserDSIC_iff]
  intro n N users provers i v
  change outcomeUserUtility (prooPhiOutcome users provers) i v ≤
    outcomeUserUtility (prooPhiOutcome (Function.update users i v) provers) i v
  set u := Function.update users i v
  set ℓ := allocProverCount u provers
  set ℓ' := allocProverCount users provers
  have hu_upd : Function.update u i (users i) = users := by
    ext x
    by_cases hx : x = i
    · subst hx; simp [u]
    · simp [u, hx]
  -- Case split on whether user `i` is selected under truthful profile `u`
  by_cases hsel_u : userRank u i < cumCap provers ℓ
  · -- Case 1 (`main.tex:438`): user `i` is selected when bidding truthfully
    rw [prooPhi_userUtility_of_selected hsel_u]
    have hℓ_pos : 0 < ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      rw [hℓ0, cumCap_zero] at hsel_u
      omega
    have hf_u : IsFeasibleIndex u provers ℓ := feasible_allocProverCount_of_pos hℓ_pos
    by_cases hsel_d : userRank users i < cumCap provers ℓ'
    · -- Subcase 1.1: user `i` remains selected under deviated profile `users`
      rw [prooPhi_userUtility_of_selected hsel_d]
      have hℓ'_pos : 0 < ℓ' := by
        by_contra h0
        have hℓ'0 : ℓ' = 0 := by omega
        rw [hℓ'0, cumCap_zero] at hsel_d
        omega
      have hf_d : IsFeasibleIndex users provers ℓ' := feasible_allocProverCount_of_pos hℓ'_pos
      have hℓ_eq : ℓ' = ℓ := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hsel_u' : userRank u i < cumCap provers ℓ' :=
            hsel_u.trans_le (cumCap_mono provers hgt.le)
          have hsel_d_u : userRank (Function.update u i (users i)) i < cumCap provers ℓ' := by
            simpa only [hu_upd] using hsel_d
          have hfee_eq : feeAtRank users (cumCap provers ℓ') =
              feeAtRank u (cumCap provers ℓ') := by
            simpa only [hu_upd, feeAtRank] using
              rawAtRank_update_eq (b := u) (i := i) (z := users i) (k := cumCap provers ℓ')
                (r := cumCap provers ℓ') hsel_u' hsel_d_u le_rfl (by simpa using hf_d.2.1)
          have hfeas_u : IsFeasibleIndex u provers ℓ' :=
            ⟨hf_d.1, hf_d.2.1, hfee_eq ▸ hf_d.2.2⟩
          exact not_lt.2 (le_allocProverCount_of_feasible hfeas_u) hgt
        · by_contra hgt
          push Not at hgt
          have hsel_d' : userRank users i < cumCap provers ℓ :=
            hsel_d.trans_le (cumCap_mono provers hgt.le)
          have hsel_d_u : userRank (Function.update u i (users i)) i < cumCap provers ℓ := by
            simpa only [hu_upd] using hsel_d'
          have hfee_eq : feeAtRank users (cumCap provers ℓ) =
              feeAtRank u (cumCap provers ℓ) := by
            simpa only [hu_upd, feeAtRank] using
              rawAtRank_update_eq (b := u) (i := i) (z := users i) (k := cumCap provers ℓ)
                (r := cumCap provers ℓ) hsel_u hsel_d_u le_rfl (by simpa using hf_u.2.1)
          have hfeas_d : IsFeasibleIndex users provers ℓ :=
            ⟨hf_u.1, hf_u.2.1, hfee_eq.symm ▸ hf_u.2.2⟩
          exact not_lt.2 (le_allocProverCount_of_feasible hfeas_d) hgt
      have hsel_d_u : userRank (Function.update u i (users i)) i < cumCap provers ℓ := by
        simpa only [hu_upd, hℓ_eq] using hsel_d
      have hfee_eq : feeAtRank users (cumCap provers ℓ') = feeAtRank u (cumCap provers ℓ) := by
        rw [hℓ_eq]
        simpa only [hu_upd, feeAtRank] using
          rawAtRank_update_eq (b := u) (i := i) (z := users i) (k := cumCap provers ℓ)
            (r := cumCap provers ℓ) hsel_u hsel_d_u le_rfl (by simpa using hf_u.2.1)
      rw [hfee_eq]
    · -- Subcase 1.2: user `i` is not selected under deviated profile `users`
      rw [prooPhi_userUtility_of_not_selected hsel_d]
      have hle : feeAtRank u (cumCap provers ℓ) ≤ u i :=
        feeAtRank_le_of_rank_le hsel_u.le hf_u.2.1
      have hui : u i = v := Function.update_self i v users
      linarith
  · -- Case 2 (`main.tex:496`): user `i` is not selected when bidding truthfully
    rw [prooPhi_userUtility_of_not_selected hsel_u]
    by_cases hsel_d : userRank users i < cumCap provers ℓ'
    · rw [prooPhi_userUtility_of_selected hsel_d]
      have hℓ'_pos : 0 < ℓ' := by
        by_contra h0
        have hℓ'0 : ℓ' = 0 := by omega
        rw [hℓ'0, cumCap_zero] at hsel_d
        omega
      have hf_d : IsFeasibleIndex users provers ℓ' := feasible_allocProverCount_of_pos hℓ'_pos
      have hv_le : v ≤ feeAtRank users (cumCap provers ℓ') := by
        by_contra hlt
        push Not at hlt
        have hui : u i = v := Function.update_self i v users
        have hsel_d_u : userRank (Function.update u i (users i)) i < cumCap provers ℓ' := by
          simpa only [hu_upd] using hsel_d
        have hlt' : rawAtRank (Function.update u i (users i)) (cumCap provers ℓ') < u i := by
          simpa only [hu_upd, hui, feeAtRank] using hlt
        have hr_u : userRank u i < cumCap provers ℓ' :=
          rank_lt_of_rawAtRank_update_lt hsel_d_u (by simpa using hf_d.2.1) hlt'
        have hfee_eq : feeAtRank users (cumCap provers ℓ') =
            feeAtRank u (cumCap provers ℓ') := by
          simpa only [hu_upd, feeAtRank] using
            rawAtRank_update_eq (b := u) (i := i) (z := users i) (k := cumCap provers ℓ')
              (r := cumCap provers ℓ') hr_u hsel_d_u le_rfl (by simpa using hf_d.2.1)
        have hfeas_u : IsFeasibleIndex u provers ℓ' :=
          ⟨hf_d.1, hf_d.2.1, hfee_eq ▸ hf_d.2.2⟩
        have hℓ'_le : ℓ' ≤ ℓ := le_allocProverCount_of_feasible hfeas_u
        exact hsel_u (hr_u.trans_le (cumCap_mono provers hℓ'_le))
      linarith
    · rw [prooPhi_userUtility_of_not_selected hsel_d]

/-- Embedding of the user side of $Proo\varphi$ (for fixed prover bids) as a
`Cslib.GameTheory.SingleParameter.Mechanism`. -/
noncomputable def prooPhiUserMechanism {n N : ℕ} (provers : Fin N → ProverBid) :
    Cslib.GameTheory.SingleParameter.Mechanism (Fin n) where
  allocation users i := if (prooPhiOutcome users provers).userSelected i then 1 else 0
  payment users i := (prooPhiOutcome users provers).userPayment i

/-- For any fixed prover bids, the user side of $Proo\varphi$ is DSIC in the canonical
`Cslib.GameTheory.SingleParameter.Mechanism.IsDSIC` sense. -/
theorem prooPhiUserMechanism_isDSIC {n N : ℕ} (provers : Fin N → ProverBid) :
    (prooPhiUserMechanism (n := n) provers).IsDSIC := by
  intro i users v _ _
  have h := isUserDSIC_iff.1 prooPhi_isUserDSIC users provers i v
  rw [prooPhiMechanism_run, prooPhiMechanism_run, outcomeUserUtility_eq_ite,
    outcomeUserUtility_eq_ite] at h
  simp only [Cslib.GameTheory.SingleParameter.Mechanism.utility, prooPhiUserMechanism]
  cases h1 : (prooPhiOutcome users provers).userSelected i <;>
    cases h2 : (prooPhiOutcome (Function.update users i v) provers).userSelected i <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero] at h ⊢ <;>
    linarith

/-- For any fixed prover bids, the user side of $Proo\varphi$ is individually rational in the
canonical `Cslib.GameTheory.SingleParameter.Mechanism.IsIR` sense. -/
theorem prooPhiUserMechanism_isIR {n N : ℕ} (provers : Fin N → ProverBid) :
    (prooPhiUserMechanism (n := n) provers).IsIR := by
  intro i users _
  have h := isUserIR_iff.1 prooPhi_isUserIR users provers i
  rw [prooPhiMechanism_run, outcomeUserUtility_eq_ite] at h
  simp only [Cslib.GameTheory.SingleParameter.Mechanism.utility, prooPhiUserMechanism]
  cases h1 : (prooPhiOutcome users provers).userSelected i <;>
    simp only [h1, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero] at h ⊢ <;>
    linarith

/-! ### Proposition 3 (Prover DSIC) and `CslibFrontier` CostMechanism Bridge -/

private theorem negCost_update_eq {N : ℕ} (provers : Fin N → ProverBid) (j : Fin N) (c : ℝ) :
    (fun k => -(Function.update provers j ⟨(provers j).capacity, c⟩ k).cost) =
      Function.update (fun k => -(provers k).cost) j (-c) := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

private theorem cumCap_update_cost_eq {N : ℕ} {provers : Fin N → ProverBid} {j : Fin N} {c : ℝ}
    {m : ℕ} (hj : proverRank provers j < m)
    (hj' : proverRank (Function.update provers j ⟨(provers j).capacity, c⟩) j < m) :
    cumCap (Function.update provers j ⟨(provers j).capacity, c⟩) m = cumCap provers m := by
  classical
  set p' := Function.update provers j ⟨(provers j).capacity, c⟩
  have hneg : (fun k => -(p' k).cost) = Function.update (fun k => -(provers k).cost) j (-c) :=
    negCost_update_eq provers j c
  have hfilt : (Finset.univ.filter fun k => proverRank p' k < m) =
      Finset.univ.filter (fun k => proverRank provers k < m) := by
    have h0 := filter_rank_lt_update_eq (b := fun k => -(provers k).cost) (i := j) (z := -c)
      (k := m) hj (by simpa only [proverRank, hneg] using hj')
    ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    have hk := Finset.ext_iff.1 h0 k
    rw [Finset.mem_filter, Finset.mem_filter] at hk
    simpa only [proverRank, hneg] using hk
  unfold cumCap
  rw [hfilt]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkj : k = j
  · subst hkj; simp [p']
  · simp [p', hkj]

private theorem costAtRank_update_cost_eq {N : ℕ} {provers : Fin N → ProverBid} {j : Fin N}
    {c : ℝ} {m : ℕ} (hj : proverRank provers j < m)
    (hj' : proverRank (Function.update provers j ⟨(provers j).capacity, c⟩) j < m)
    (hm : m < N) :
    costAtRank (Function.update provers j ⟨(provers j).capacity, c⟩) m =
      costAtRank provers m := by
  set p' := Function.update provers j ⟨(provers j).capacity, c⟩
  have hneg : (fun k => -(p' k).cost) = Function.update (fun k => -(provers k).cost) j (-c) :=
    negCost_update_eq provers j c
  have hraw := rawAtRank_update_eq (b := fun k => -(provers k).cost) (i := j) (z := -c)
    (k := m) (r := m) hj (by simpa only [proverRank, hneg] using hj') le_rfl (by simpa using hm)
  simp only [costAtRank, hneg, hraw]

/-- **Proposition 3 (`prop:new-dpic`, `main.tex:503-506`)**:
The $Proo\varphi$ core mechanism is Prover DSIC (PDSIC) for reporting proving costs honestly. -/
theorem prooPhi_isProverDSIC : IsProverDSIC prooPhiMechanism := by
  rw [isProverDSIC_iff]
  intro n N users provers j c
  change outcomeProverUtility (prooPhiOutcome users provers) j c ≤
    outcomeProverUtility
      (prooPhiOutcome users (Function.update provers j ⟨(provers j).capacity, c⟩)) j c
  set p := Function.update provers j ⟨(provers j).capacity, c⟩
  set ℓ := allocProverCount users p
  set ℓ' := allocProverCount users provers
  have hp_cap : (p j).capacity = (provers j).capacity := by simp [p]
  have hp_cost : (p j).cost = c := by simp [p]
  have hp_upd : Function.update p j ⟨(p j).capacity, (provers j).cost⟩ = provers := by
    ext k
    · by_cases hkj : k = j
      · subst hkj; simp [p]
      · simp [p, hkj]
    · by_cases hkj : k = j
      · subst hkj; simp [p]
      · simp [p, hkj]
  -- Case split on whether prover `j` is allocated under truthful cost profile `p`
  by_cases hall_p : proverRank p j < ℓ
  · -- Case 1 (`main.tex:521`): prover `j` is allocated when bidding true cost `c`
    rw [prooPhi_proverUtility_of_lt hall_p, hp_cap]
    have hℓ_pos : 0 < ℓ := Nat.zero_lt_of_lt hall_p
    have hf_p : IsFeasibleIndex users p ℓ := feasible_allocProverCount_of_pos hℓ_pos
    by_cases hall_d : proverRank provers j < ℓ'
    · -- Subcase 1.1: prover `j` remains allocated under deviated profile `provers`
      rw [prooPhi_proverUtility_of_lt hall_d]
      have hℓ'_pos : 0 < ℓ' := Nat.zero_lt_of_lt hall_d
      have hf_d : IsFeasibleIndex users provers ℓ' := feasible_allocProverCount_of_pos hℓ'_pos
      have hℓ_eq : ℓ' = ℓ := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hall_p' : proverRank p j < ℓ' := hall_p.trans hgt
          have hall_d_p :
              proverRank (Function.update p j ⟨(p j).capacity, (provers j).cost⟩) j < ℓ' := by
            simpa only [hp_upd] using hall_d
          have hcap_eq : cumCap provers ℓ' = cumCap p ℓ' := by
            simpa only [hp_upd] using cumCap_update_cost_eq hall_p' hall_d_p
          have hcost_eq : costAtRank provers ℓ' = costAtRank p ℓ' := by
            simpa only [hp_upd] using costAtRank_update_cost_eq hall_p' hall_d_p hf_d.1
          have hfeas_p : IsFeasibleIndex users p ℓ' :=
            ⟨hf_d.1, hcap_eq ▸ hf_d.2.1, hcost_eq ▸ hcap_eq ▸ hf_d.2.2⟩
          exact not_lt.2 (le_allocProverCount_of_feasible hfeas_p) hgt
        · by_contra hgt
          push Not at hgt
          have hall_d' : proverRank provers j < ℓ := hall_d.trans hgt
          have hall_d_p :
              proverRank (Function.update p j ⟨(p j).capacity, (provers j).cost⟩) j < ℓ := by
            simpa only [hp_upd] using hall_d'
          have hcap_eq : cumCap provers ℓ = cumCap p ℓ := by
            simpa only [hp_upd] using cumCap_update_cost_eq hall_p hall_d_p
          have hcost_eq : costAtRank provers ℓ = costAtRank p ℓ := by
            simpa only [hp_upd] using costAtRank_update_cost_eq hall_p hall_d_p hf_p.1
          have hfeas_d : IsFeasibleIndex users provers ℓ :=
            ⟨hf_p.1, hcap_eq.symm ▸ hf_p.2.1, hcost_eq.symm ▸ hcap_eq.symm ▸ hf_p.2.2⟩
          exact not_lt.2 (le_allocProverCount_of_feasible hfeas_d) hgt
      have hall_d_p :
          proverRank (Function.update p j ⟨(p j).capacity, (provers j).cost⟩) j < ℓ := by
        simpa only [hp_upd, hℓ_eq] using hall_d
      have hcost_eq : costAtRank provers ℓ' = costAtRank p ℓ := by
        rw [hℓ_eq]
        simpa only [hp_upd] using costAtRank_update_cost_eq hall_p hall_d_p hf_p.1
      rw [hcost_eq]
    · -- Subcase 1.2: prover `j` is not allocated under deviated profile `provers`
      rw [prooPhi_proverUtility_of_not_lt hall_d]
      have hle : c ≤ costAtRank p ℓ := by
        rw [← hp_cost]
        exact cost_le_costAtRank_of_rank_le hall_p.le hf_p.1
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hle)
  · -- Case 2 (`main.tex:561`): prover `j` is not allocated when bidding true cost `c`
    rw [prooPhi_proverUtility_of_not_lt hall_p]
    by_cases hall_d : proverRank provers j < ℓ'
    · rw [prooPhi_proverUtility_of_lt hall_d]
      have hℓ'_pos : 0 < ℓ' := Nat.zero_lt_of_lt hall_d
      have hf_d : IsFeasibleIndex users provers ℓ' := feasible_allocProverCount_of_pos hℓ'_pos
      have hprice_le : costAtRank provers ℓ' ≤ c := by
        by_contra hgt
        push Not at hgt
        have hneg : (fun k => -(provers k).cost) =
            Function.update (fun k => -(p k).cost) j (-(provers j).cost) := by
          simpa only [hp_upd] using negCost_update_eq p j (provers j).cost
        have hall_d_neg :
            MultiUnit.rank (Function.update (fun k => -(p k).cost) j (-(provers j).cost)) j <
              ℓ' := by
          simpa only [proverRank, hneg] using hall_d
        have hlt_raw :
            rawAtRank (Function.update (fun k => -(p k).cost) j (-(provers j).cost)) ℓ' <
              -(p j).cost := by
          rw [← hneg, hp_cost]
          simp only [costAtRank] at hgt
          linarith
        have hr_p : proverRank p j < ℓ' :=
          rank_lt_of_rawAtRank_update_lt hall_d_neg (by simpa using hf_d.1) hlt_raw
        have hall_d_p :
            proverRank (Function.update p j ⟨(p j).capacity, (provers j).cost⟩) j < ℓ' := by
          simpa only [hp_upd] using hall_d
        have hcap_eq : cumCap provers ℓ' = cumCap p ℓ' := by
          simpa only [hp_upd] using cumCap_update_cost_eq hr_p hall_d_p
        have hcost_eq : costAtRank provers ℓ' = costAtRank p ℓ' := by
          simpa only [hp_upd] using costAtRank_update_cost_eq hr_p hall_d_p hf_d.1
        have hfeas_p : IsFeasibleIndex users p ℓ' :=
          ⟨hf_d.1, hcap_eq ▸ hf_d.2.1, hcost_eq ▸ hcap_eq ▸ hf_d.2.2⟩
        have hℓ'_le : ℓ' ≤ ℓ := le_allocProverCount_of_feasible hfeas_p
        exact hall_p (hr_p.trans_le hℓ'_le)
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.2 hprice_le)
    · rw [prooPhi_proverUtility_of_not_lt hall_d]

/-- Combining Propositions 2 and 3: $Proo\varphi$ satisfies Definition 2 (`def:dsic`). -/
theorem prooPhi_isDSIC : IsDSIC prooPhiMechanism :=
  isDSIC_iff.2 ⟨prooPhi_isUserDSIC, prooPhi_isProverDSIC⟩

/-- Embedding of the prover side of $Proo\varphi$ (for fixed user bids and prover capacities) as a
`Cslib.GameTheory.Mechanism.RelatedScheduling.CostMechanism`. -/
noncomputable def prooPhiProverCostMechanism {n N : ℕ} (users : Fin n → ℝ) (caps : Fin N → ℕ) :
    Cslib.GameTheory.Mechanism.RelatedScheduling.CostMechanism (Fin N) where
  work costs j := ((prooPhiOutcome users (fun k => ⟨caps k, costs k⟩)).proverAlloc j : ℝ)
  payment costs j := (prooPhiOutcome users (fun k => ⟨caps k, costs k⟩)).proverPayment j

/-- For fixed user bids and prover capacities, the prover side of $Proo\varphi$ is DSIC in the
canonical `Cslib.GameTheory.Mechanism.RelatedScheduling.CostMechanism.IsDSIC` sense. -/
theorem prooPhiProverCostMechanism_isDSIC {n N : ℕ} (users : Fin n → ℝ) (caps : Fin N → ℕ) :
    (prooPhiProverCostMechanism users caps).IsDSIC := by
  intro costs _ j c _
  have h := isProverDSIC_iff.1 prooPhi_isProverDSIC users (fun k => ⟨caps k, costs k⟩) j c
  have hupd : Function.update (fun k => (⟨caps k, costs k⟩ : ProverBid)) j ⟨caps j, c⟩ =
      fun k => ⟨caps k, Function.update costs j c k⟩ := by
    ext k <;> by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
    · subst hkj; simp
    · simp [hkj]
  rw [prooPhiMechanism_run, prooPhiMechanism_run, hupd, outcomeProverUtility_eq_sub,
    outcomeProverUtility_eq_sub] at h
  simp only [Cslib.GameTheory.Mechanism.RelatedScheduling.CostMechanism.utility,
    prooPhiProverCostMechanism]
  linarith

/-- For fixed user bids and prover capacities, the prover side of $Proo\varphi$ is individually
rational in the canonical `CostMechanism.IsIR` sense. -/
theorem prooPhiProverCostMechanism_isIR {n N : ℕ} (users : Fin n → ℝ) (caps : Fin N → ℕ) :
    (prooPhiProverCostMechanism users caps).IsIR := by
  intro costs _ j
  have h := isProverIR_iff.1 prooPhi_isProverIR users (fun k => ⟨caps k, costs k⟩) j
  rw [prooPhiMechanism_run, outcomeProverUtility_eq_sub] at h
  simp only [Cslib.GameTheory.Mechanism.RelatedScheduling.CostMechanism.utility,
    prooPhiProverCostMechanism]
  linarith

/-! ### Section 5.1 Collateral Refund Guarantee (`subsec:missing-zkp`) -/

/-- **Section 5.1 (`subsec:missing-zkp`, `main.tex:577-581`)**:
If every user valuation is bounded above by the public refund cap `pBar` (`0 ≤ pBar`), then
every selected user's fee is at most `pBar`, and a prover deposit of at least `s_j * pBar`
covers refunding `pBar` to each of its allocated tasks. -/
theorem prooPhi_collateral_refund_covers_fee {n N : ℕ} {users : Fin n → ℝ}
    {provers : Fin N → ProverBid} {pBar : ℝ} (hpBar : 0 ≤ pBar)
    (hub : ∀ i : Fin n, users i ≤ pBar) :
    (∀ i : Fin n, (prooPhiOutcome users provers).userPayment i ≤ pBar) ∧
    (∀ (j : Fin N) (deposit : ℝ), ((provers j).capacity : ℝ) * pBar ≤ deposit →
      ((prooPhiOutcome users provers).proverAlloc j : ℝ) * pBar ≤ deposit) := by
  constructor
  · intro i
    by_cases hsel : userRank users i < cumCap provers (allocProverCount users provers)
    · rw [prooPhi_userPayment_of_selected hsel]
      have hℓ_pos : 0 < allocProverCount users provers := by
        by_contra h0
        have hℓ0 : allocProverCount users provers = 0 := by omega
        rw [hℓ0, cumCap_zero] at hsel
        omega
      have hf := feasible_allocProverCount_of_pos hℓ_pos
      exact (feeAtRank_le_of_rank_le hsel.le hf.2.1).trans (hub i)
    · rw [prooPhi_userPayment_of_not_selected hsel]
      exact hpBar
  · intro j deposit hdep
    by_cases hall : proverRank provers j < allocProverCount users provers
    · rw [prooPhi_proverAlloc_of_lt hall]
      exact hdep
    · rw [prooPhi_proverAlloc_of_not_lt hall]
      simp only [Nat.cast_zero, zero_mul]
      exact (mul_nonneg (Nat.cast_nonneg _) hpBar).trans hdep

end Papers.arxiv_2404_06495
