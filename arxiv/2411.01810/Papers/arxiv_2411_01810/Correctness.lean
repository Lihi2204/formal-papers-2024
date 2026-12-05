module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.Algorithms
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Invariants and Correctness Proofs for Algorithms 1, 2, and 3

Formalizes Lemma 3.3 (`lem:price`), Lemma 4.2 (`lem:mbb`), Lemma 4.3 (`lem:pEF1invariant`),
Corollary 4.4 (`cor:L={k}`), and the outer-iteration invariant transition of Theorem 4.1
(`thm:correctness`) from Ryoga Mahara,
*A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents*
(`arXiv:2411.01810`, Sections 3.2 and 4.1, `main.tex:405-441, 528-681`).

## Main definitions

* `Papers.«arxiv-2411.01810».StepInv`: joint loop invariant of `FindSolution` (active allocation
  completeness, strictly positive prices on active goods, `x_i ⊆ MBB_i`, and `pEF1` except for the
  most recently added agent).

## Main results

* `Papers.«arxiv-2411.01810».cor_minSpenderSet_eq_singleton_last`: Corollary 4.4 (`cor:L={k}`).
* `Papers.«arxiv-2411.01810».lem_betaVal_bounds`: Lemma 3.3 (`lem:price`) core bound
  `1 < β < ∞`.
* `Papers.«arxiv-2411.01810».stepInv_findSolutionStep`,
  `Papers.«arxiv-2411.01810».lem_mbb_invariant`,
  `Papers.«arxiv-2411.01810».lem_pEF1_except_last_invariant`,
  `Papers.«arxiv-2411.01810».lem_price_pos_and_monotone_findSolution`:
  Lemmas 3.3, 4.2, and 4.3 across every time-step `t` of `FindSolution`.
* `Papers.«arxiv-2411.01810».stepInv_addAgentInit`: outer-loop initialization transition
  (lines 3–5 of Algorithm 1).
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible

section Invariants

variable {k m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The most recently added agent `⟨k - 1, _⟩ : Fin k` when `0 < k`. -/
@[expose] def lastAgent (hk : 0 < k) : Fin k :=
  ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

/-- Joint invariant maintained throughout Algorithm 2 (`FindSolution`, `main.tex:447, 537`):
(1) `A.allocatedGoods = active`, (2) all active goods have positive price, (3) `x_i ⊆ MBB_i` for
all `i ∈ Fin k`, and (4) `p(x_i) ≥ max(x, p̂)` for every `i ≠ lastAgent hk`. -/
structure StepInv (W : AdditiveValuation k m K) (hk : 0 < k) (active : Finset (Fin m))
    (A : BundleAllocation k m) (p : Fin m → K) : Prop where
  /-- Allocated goods coincide with `active`. -/
  alloc_eq : A.allocatedGoods = active
  /-- Every active good has strictly positive price. -/
  price_pos : ∀ g ∈ active, 0 < p g
  /-- Every agent holds only MBB goods on `active`. -/
  mbb : IsMBBAllocationOn W active A p
  /-- `(A, p)` is `pEF1` except for `lastAgent hk`. -/
  pef1_except_last : ∀ i : Fin k, i ≠ lastAgent hk →
    maxViolation hk A p ≤ spending p (A.bundle i)

omit [IsStrictOrderedRing K] in
theorem StepInv.bundle_subset_active {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p) (i : Fin k) : A.bundle i ⊆ active := fun _ hg =>
  hinv.alloc_eq ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i, hg⟩

omit [IsStrictOrderedRing K] in
theorem StepInv.price_pos_bundle {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p) (i : Fin k) {g : Fin m} (hg : g ∈ A.bundle i) : 0 < p g :=
  hinv.price_pos g (hinv.bundle_subset_active i hg)

theorem StepInv.spending_nonneg {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p) (i : Fin k) : 0 ≤ spending p (A.bundle i) :=
  spending_nonneg_on (fun g hg => (hinv.price_pos g hg).le) (hinv.bundle_subset_active i)

theorem StepInv.isPriceEnvyFree1_iff {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p) :
    IsPriceEnvyFree1 A p ↔ maxViolation hk A p ≤ minSpending hk A p :=
  Papers.arxiv_2411_01810.isPriceEnvyFree1_iff hk A p
    fun i _g hg => (hinv.price_pos_bundle i hg).le

/-- **Corollary 4.4 (`cor:L={k}`, `main.tex:649-651`)**: whenever `StepInv` holds and `(A, p)` is
not `pEF1`, the unique minimum spender is the most recently added agent `lastAgent hk`, and
`lastAgent hk` is not a maximum violator. -/
theorem cor_minSpenderSet_eq_singleton_last {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p) (hnot : ¬ maxViolation hk A p ≤ minSpending hk A p) :
    spending p (A.bundle (lastAgent hk)) < maxViolation hk A p ∧
      minSpenderSet hk A p = {lastAgent hk} ∧
      lastAgent hk ∉ maxViolatorSet hk A p ∧
      (∀ i : Fin k, i ≠ lastAgent hk → (A.bundle i).Nonempty) ∧
      (∀ j ∈ maxViolatorSet hk A p, 2 ≤ (A.bundle j).card) := by
  have hlt_min : minSpending hk A p < maxViolation hk A p := not_le.1 hnot
  obtain ⟨i₀, hi₀⟩ := exists_eq_minSpending hk A p
  have hi₀_eq : i₀ = lastAgent hk := by
    by_contra hne
    have hge := hinv.pef1_except_last i₀ hne
    linarith
  have hmin_eq : spending p (A.bundle (lastAgent hk)) = minSpending hk A p := hi₀_eq ▸ hi₀
  have hlast_lt : spending p (A.bundle (lastAgent hk)) < maxViolation hk A p :=
    hmin_eq.symm ▸ hlt_min
  have hL : minSpenderSet hk A p = {lastAgent hk} := by
    ext i
    simp only [mem_minSpenderSet, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      have hge := hinv.pef1_except_last i hne
      linarith
    · intro hEq; exact hEq ▸ hmin_eq
  have hnotK : lastAgent hk ∉ maxViolatorSet hk A p := by
    rw [mem_maxViolatorSet]
    have hhat_le : hatPrice p (A.bundle (lastAgent hk)) ≤ spending p (A.bundle (lastAgent hk)) :=
      hatPrice_le_spending fun g hg => (hinv.price_pos_bundle _ hg).le
    linarith
  have hnonempty : ∀ i : Fin k, i ≠ lastAgent hk → (A.bundle i).Nonempty := by
    intro i hne
    have hpos : 0 < spending p (A.bundle i) :=
      lt_of_le_of_lt (hinv.spending_nonneg (lastAgent hk))
        (hlast_lt.trans_le (hinv.pef1_except_last i hne))
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, spending_empty] at hpos
    exact lt_irrefl _ hpos
  have hKcard : ∀ j ∈ maxViolatorSet hk A p, 2 ≤ (A.bundle j).card := by
    intro j hj
    have hpos : 0 < hatPrice p (A.bundle j) := by
      rw [mem_maxViolatorSet.1 hj]
      exact (hinv.spending_nonneg (lastAgent hk)).trans_lt hlast_lt
    exact (hatPrice_pos_iff fun g hg => hinv.price_pos_bundle j hg).1 hpos
  exact ⟨hlast_lt, hL, hnotK, hnonempty, hKcard⟩

/-! ### Price-increasing step analysis (`lem:price`, `lem:mbb`, `lem:pEF1invariant`) -/

omit [IsStrictOrderedRing K] in
private theorem card_reachableGoods_eq_sum {W : AdditiveValuation k m K} {active : Finset (Fin m)}
    {A : BundleAllocation k m} {p : Fin m → K} {L : Finset (Fin k)}
    (halloc : A.allocatedGoods = active) (hmbb : IsMBBAllocationOn W active A p) :
    (reachableGoods W active A p L).card =
      ∑ i ∈ reachableAgents W active A p L, (A.bundle i).card := by
  have hEq : reachableGoods W active A p L =
      (reachableAgents W active A p L).biUnion A.bundle := by
    ext g
    rw [mem_reachableGoods_iff_owner_reachable halloc hmbb, Finset.mem_biUnion]
  rw [hEq, Finset.card_biUnion]
  intro i _ j _ hij
  exact A.pairwiseDisjoint hij

/-- **Lemma 3.3 (`lem:price`, `main.tex:405-441`)** core bound: whenever `StepInv` holds,
`(A, p)` is not `pEF1`, `K ∩ R_N = ∅`, and `(Fin k, active)` satisfies Hall's condition, the
price-increase rate `betaVal` is finite and strictly greater than `1`. -/
theorem lem_betaVal_bounds {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    (hnot : ¬ maxViolation hk A p ≤ minSpending hk A p)
    (hdisj : ¬ (maxViolatorSet hk A p ∩
      reachableAgents W active A p (minSpenderSet hk A p)).Nonempty) :
    ∃ b : K, betaVal W hk active A p = (b : WithTop K) ∧ 1 < b := by
  obtain ⟨hlast_lt, hL, hnotK, _, _⟩ := cor_minSpenderSet_eq_singleton_last hinv hnot
  set L := minSpenderSet hk A p
  set Kset := maxViolatorSet hk A p
  set RN := reachableAgents W active A p L
  set RM := reachableGoods W active A p L
  have hKdisj : ∀ j ∈ RN, j ∉ Kset := fun j hjRN hjK =>
    hdisj ⟨j, Finset.mem_inter.2 ⟨hjK, hjRN⟩⟩
  -- Part 1: `(1 : WithTop K) < betaVal`
  have hgt1_b1 : ((1 : K) : WithTop K) < beta1 W active A p L := by
    rw [beta1_eq_inf]
    rw [Finset.lt_inf_iff (WithTop.coe_lt_top (1 : K))]
    intro jg hjg
    obtain ⟨hjg_prod, hpos_v⟩ := Finset.mem_filter.1 hjg
    obtain ⟨hjRN, hg_sdiff⟩ := Finset.mem_product.1 hjg_prod
    obtain ⟨hg_act, hg_notRM⟩ := Finset.mem_sdiff.1 hg_sdiff
    have hg_notMBB : jg.2 ∉ mbbSetOn W active p jg.1 := fun hmbb =>
      hg_notRM (mem_reachableGoods_iff.2 ⟨hg_act, jg.1, hjRN, hmbb⟩)
    have hle := bangPerBuck_le_mbbRatioOn W p jg.1 hg_act
    have hlt_bpb : bangPerBuck W p jg.1 jg.2 < mbbRatioOn W active p jg.1 :=
      lt_of_le_of_ne hle fun hEq => hg_notMBB (mem_mbbSetOn_iff.2 ⟨hg_act, hEq⟩)
    have hp_pos : 0 < p jg.2 := hinv.price_pos jg.2 hg_act
    rw [WithTop.coe_lt_coe, one_lt_div hpos_v]
    have hmul := (div_lt_iff₀ hp_pos).1 hlt_bpb
    linarith
  have hgt1_b2 : ((1 : K) : WithTop K) < beta2 W hk active A p L := by
    rw [beta2_eq_inf]
    rw [Finset.lt_inf_iff (WithTop.coe_lt_top (1 : K))]
    intro j hj
    obtain ⟨hjRN, hpos_hat⟩ := Finset.mem_filter.1 hj
    have hlt_hat : hatPrice p (A.bundle j) < maxViolation hk A p :=
      lt_of_le_of_ne (le_maxViolation hk A p j) fun hEq =>
        hKdisj j hjRN (mem_maxViolatorSet.2 hEq)
    rw [WithTop.coe_lt_coe, one_lt_div hpos_hat]
    exact hlt_hat
  have hgt1_b3 : ((1 : K) : WithTop K) < beta3 hk A p := by
    rw [beta3_eq_ite]
    dsimp only
    split_ifs with hpos_sp
    · rw [WithTop.coe_lt_coe, one_lt_div hpos_sp]
      exact hlast_lt
    · exact WithTop.coe_lt_top 1
  have hgt1 : ((1 : K) : WithTop K) < betaVal W hk active A p :=
    lt_min hgt1_b1 (lt_min hgt1_b2 hgt1_b3)
  -- Part 2: `betaVal < ⊤` (three cases of `main.tex:429-438`)
  have hlt_top : betaVal W hk active A p < ⊤ := by
    by_cases hcase1 : ∃ j ∈ RN, 2 ≤ (A.bundle j).card
    · obtain ⟨j, hjRN, hcard⟩ := hcase1
      have hpos_hat : 0 < hatPrice p (A.bundle j) :=
        (hatPrice_pos_iff fun g hg => hinv.price_pos_bundle j hg).2 hcard
      have hb2_lt : beta2 W hk active A p L < ⊤ := by
        rw [beta2_eq_inf]
        have hjmem : j ∈ RN.filter fun i => 0 < hatPrice p (A.bundle i) :=
          Finset.mem_filter.2 ⟨hjRN, hpos_hat⟩
        exact lt_of_le_of_lt (Finset.inf_le hjmem) (WithTop.coe_lt_top _)
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt hb2_lt)
    · push Not at hcase1
      by_cases hcase2 : ∀ j ∈ RN, (A.bundle j).card = 1
      · have hlast_RN : lastAgent hk ∈ RN :=
          subset_reachableAgents hk (hL.symm ▸ Finset.mem_singleton_self _)
        have hcard1 : (A.bundle (lastAgent hk)).card = 1 := hcase2 _ hlast_RN
        obtain ⟨g, hg⟩ := Finset.card_eq_one.1 hcard1
        have hpos_sp : 0 < spending p (A.bundle (lastAgent hk)) := by
          rw [hg, spending_singleton]
          exact hinv.price_pos_bundle _ (hg ▸ Finset.mem_singleton_self g)
        have hb3_lt : beta3 hk A p < ⊤ := by
          rw [beta3_eq_ite]
          dsimp only
          rw [ite_eq_left (by simpa [lastAgent] using hpos_sp)]
          exact WithTop.coe_lt_top _
        exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt hb3_lt)
      · push Not at hcase2
        obtain ⟨j₀, hj₀RN, hcard_ne1⟩ := hcase2
        have hcard_lt1 : (A.bundle j₀).card = 0 := by have := hcase1 j₀ hj₀RN; omega
        have hsum_lt : ∑ i ∈ RN, (A.bundle i).card < RN.card := by
          calc
            ∑ i ∈ RN, (A.bundle i).card < ∑ _i ∈ RN, 1 := by
              refine Finset.sum_lt_sum (fun i hi => by have := hcase1 i hi; omega) ?_
              exact ⟨j₀, hj₀RN, by omega⟩
            _ = RN.card := by simp
        have hRM_lt : RM.card < (valNeighborsOn W active RN).card := by
          rw [card_reachableGoods_eq_sum hinv.alloc_eq hinv.mbb]
          exact hsum_lt.trans_le (hhall RN)
        have hnot_sub : ¬ valNeighborsOn W active RN ⊆ RM := fun hsub =>
          not_le_of_gt hRM_lt (Finset.card_le_card hsub)
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨g, hg_nb, hg_notRM⟩ := hnot_sub
        obtain ⟨hg_act, j, hjRN, hpos_v⟩ := mem_valNeighborsOn.1 hg_nb
        have hb1_lt : beta1 W active A p L < ⊤ := by
          rw [beta1_eq_inf]
          have hmem : (j, g) ∈ (RN ×ˢ (active \ RM)).filter fun jg => 0 < W.weight jg.1 jg.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hjRN, Finset.mem_sdiff.2 ⟨hg_act, hg_notRM⟩⟩,
              hpos_v⟩
          exact lt_of_le_of_lt (Finset.inf_le hmem) (WithTop.coe_lt_top _)
        exact (min_le_left _ _).trans_lt hb1_lt
  cases hval : betaVal W hk active A p with
  | top => rw [hval] at hlt_top; exact (lt_irrefl _ hlt_top).elim
  | coe b =>
    rw [hval, WithTop.coe_lt_coe] at hgt1
    exact ⟨b, rfl, hgt1⟩

/-- Detailed structural consequences of a price-increase step, proving Lemma 3.3 (monotonicity and
positivity), Lemma 4.2 (`lem:mbb`), Lemma 4.3 (`lem:pEF1invariant`), and exact MBB-graph transition
facts used in Lemma 4.6 (`lem:find`). -/
theorem priceIncreaseStep_spec {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    (hnot : ¬ maxViolation hk A p ≤ minSpending hk A p)
    (hdisj : ¬ (maxViolatorSet hk A p ∩
      reachableAgents W active A p (minSpenderSet hk A p)).Nonempty) :
    let L := minSpenderSet hk A p
    let RN := reachableAgents W active A p L
    let RM := reachableGoods W active A p L
    let β := betaFactor W hk active A p
    let p' := priceIncreaseStep W hk active A p
    1 < β ∧
    (β : WithTop K) = betaVal W hk active A p ∧
    (∀ g ∈ active, p g ≤ p' g) ∧
    StepInv W hk active A p' ∧
    maxViolation hk A p' = maxViolation hk A p ∧
    (∀ j ∈ maxViolatorSet hk A p, j ∈ maxViolatorSet hk A p') ∧
    (∀ i ∈ RN, mbbRatioOn W active p' i = mbbRatioOn W active p i / β) ∧
    (∀ i ∈ RN, ∀ g ∈ RM, g ∈ mbbSetOn W active p' i ↔ g ∈ mbbSetOn W active p i) ∧
    (∀ i ∉ RN, ∀ g ∈ RM, g ∉ mbbSetOn W active p' i) := by
  obtain ⟨b, hb_eq, hb_gt1⟩ := lem_betaVal_bounds hinv hhall hnot hdisj
  obtain ⟨hlast_lt, hL, hnotK, hnonempty_other, _⟩ := cor_minSpenderSet_eq_singleton_last hinv hnot
  set L := minSpenderSet hk A p
  set Kset := maxViolatorSet hk A p
  set RN := reachableAgents W active A p L
  set RM := reachableGoods W active A p L
  set β := betaFactor W hk active A p
  set p' := priceIncreaseStep W hk active A p
  have hβ_eq_b : β = b := by dsimp only [β]; rw [betaFactor_eq_match, hb_eq]
  have hβ_gt1 : 1 < β := hβ_eq_b ▸ hb_gt1
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hβ_val : (β : WithTop K) = betaVal W hk active A p := hβ_eq_b ▸ hb_eq.symm
  have hβ_le1 : (β : WithTop K) ≤ beta1 W active A p L := hβ_val.symm ▸ min_le_left _ _
  have hβ_le2 : (β : WithTop K) ≤ beta2 W hk active A p L :=
    hβ_val.symm ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hp'_ge : ∀ g ∈ active, p g ≤ p' g := fun g hg => by
    dsimp only [p']
    rw [priceIncreaseStep_eq_ite]
    split_ifs
    · exact le_mul_of_one_le_left (hinv.price_pos g hg).le hβ_gt1.le
    · exact le_rfl
  have hp'_pos : ∀ g ∈ active, 0 < p' g := fun g hg => (hinv.price_pos g hg).trans_le (hp'_ge g hg)
  have hbun_in_RM : ∀ i ∈ RN, A.bundle i ⊆ RM := fun i hi g hg =>
    (mem_reachableGoods_iff_owner_reachable hinv.alloc_eq hinv.mbb).2 ⟨i, hi, hg⟩
  have hbun_disj_RM : ∀ i ∉ RN, Disjoint (A.bundle i) RM := fun i hi =>
    Finset.disjoint_left.2 fun g hgi hgRM => by
      obtain ⟨j, hjRN, hgj⟩ :=
        (mem_reachableGoods_iff_owner_reachable hinv.alloc_eq hinv.mbb).1 hgRM
      exact hi ((A.eq_of_mem_bundle hgi hgj) ▸ hjRN)
  have hα_pos : ∀ i : Fin k, 0 < mbbRatioOn W active p i := fun i => by
    have hcard : 1 ≤ (valNeighborsOn W active {i}).card := by simpa using hhall {i}
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
    obtain ⟨hg_act, j, hj, hpos_v⟩ := mem_valNeighborsOn.1 hg
    rw [Finset.mem_singleton.1 hj] at hpos_v
    exact mbbRatioOn_pos hg_act hpos_v (hinv.price_pos g hg_act)
  -- Step 1: MBB ratio for `i ∉ RN` is unchanged, and no `g ∈ RM` can be in `mbbSetOn p' i`.
  have hα_out : ∀ i ∉ RN, mbbRatioOn W active p' i = mbbRatioOn W active p i := by
    intro i hiRN
    have hi_ne : i ≠ lastAgent hk := fun hEq =>
      hiRN (subset_reachableAgents hk (hL.symm ▸ hEq ▸ Finset.mem_singleton_self _))
    obtain ⟨g₀, hg₀⟩ := hnonempty_other i hi_ne
    have hg₀_act : g₀ ∈ active := hinv.bundle_subset_active i hg₀
    have hg₀_notRM : g₀ ∉ RM := Finset.disjoint_left.1 (hbun_disj_RM i hiRN) hg₀
    have hp'_g₀ : p' g₀ = p g₀ := by
      dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_right hg₀_notRM]
    apply le_antisymm
    · obtain ⟨g, hg_act, hgmbb⟩ := exists_mem_mbbSetOn W ⟨g₀, hg₀_act⟩ p' i
      rw [← (mem_mbbSetOn_iff.1 hgmbb).2]
      calc
        bangPerBuck W p' i g = W.weight i g / p' g := rfl
        _ ≤ W.weight i g / p g :=
          div_le_div_of_nonneg_left (W.weight_nonneg i g)
            (hinv.price_pos g hg_act) (hp'_ge g hg_act)
        _ ≤ mbbRatioOn W active p i := bangPerBuck_le_mbbRatioOn W p i hg_act
    · have hEq₀ : bangPerBuck W p i g₀ = mbbRatioOn W active p i :=
        (mem_mbbSetOn_iff.1 (hinv.mbb i hg₀)).2
      rw [← hEq₀]
      have hEq' : bangPerBuck W p i g₀ = bangPerBuck W p' i g₀ := by
        simp [bangPerBuck_eq_div, hp'_g₀]
      rw [hEq']
      exact bangPerBuck_le_mbbRatioOn W p' i hg₀_act
  have hno_out_edge : ∀ i ∉ RN, ∀ g ∈ RM, g ∉ mbbSetOn W active p' i := by
    intro i hiRN g hgRM hmbb'
    obtain ⟨hg_act, hEq'⟩ := mem_mbbSetOn_iff.1 hmbb'
    rw [hα_out i hiRN] at hEq'
    have hp'_g : p' g = β * p g := by
      dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_left hgRM]
    have hle : W.weight i g / p g ≤ mbbRatioOn W active p i :=
      bangPerBuck_le_mbbRatioOn W p i hg_act
    have hlt : W.weight i g / (β * p g) < mbbRatioOn W active p i := by
      have hdiv : W.weight i g / (β * p g) = (W.weight i g / p g) / β := by
        rw [div_div, mul_comm]
      rw [hdiv, div_lt_iff₀ hβ_pos]
      have hlt_mul : mbbRatioOn W active p i * 1 < mbbRatioOn W active p i * β :=
        mul_lt_mul_of_pos_left hβ_gt1 (hα_pos i)
      linarith
    rw [bangPerBuck_eq_div, hp'_g] at hEq'
    linarith
  -- Step 2: MBB ratio for `i ∈ RN` scales by `1 / β`, and MBB edges inside `RM` are preserved.
  have hα_in : ∀ i ∈ RN, mbbRatioOn W active p' i = mbbRatioOn W active p i / β := by
    intro i hiRN
    have hact_ne : active.Nonempty := by
      have hcard : 1 ≤ (valNeighborsOn W active {i}).card := by simpa using hhall {i}
      obtain ⟨g, hg⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
      exact ⟨g, (mem_valNeighborsOn.1 hg).1⟩
    obtain ⟨g₀, hg₀_act, hg₀_mbb⟩ := exists_mem_mbbSetOn W hact_ne p i
    have hg₀_RM : g₀ ∈ RM := mem_reachableGoods_iff.2 ⟨hg₀_act, i, hiRN, hg₀_mbb⟩
    have hp'_g₀ : p' g₀ = β * p g₀ := by
      dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_left hg₀_RM]
    apply le_antisymm
    · obtain ⟨g, hg_act, hgmbb'⟩ := exists_mem_mbbSetOn W hact_ne p' i
      rw [← (mem_mbbSetOn_iff.1 hgmbb').2]
      by_cases hgRM : g ∈ RM
      · have hp'_g : p' g = β * p g := by
          dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_left hgRM]
        rw [bangPerBuck_eq_div, hp'_g, show W.weight i g / (β * p g) = (W.weight i g / p g) / β by
          rw [div_div, mul_comm]]
        exact div_le_div_of_nonneg_right (bangPerBuck_le_mbbRatioOn W p i hg_act) hβ_pos.le
      · have hp'_g : p' g = p g := by
          dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_right hgRM]
        rw [bangPerBuck_eq_div, hp'_g]
        rcases (W.weight_nonneg i g).eq_or_lt with h0 | hpos_v
        · rw [← h0, zero_div]
          exact div_nonneg (hα_pos i).le hβ_pos.le
        · have hmem_pair : (i, g) ∈ (RN ×ˢ (active \ RM)).filter fun jg => 0 < W.weight jg.1 jg.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hiRN, Finset.mem_sdiff.2 ⟨hg_act, hgRM⟩⟩,
              hpos_v⟩
          have hle_top : (β : WithTop K) ≤
              ((p g * mbbRatioOn W active p i / W.weight i g : K) : WithTop K) :=
            hβ_le1.trans (Finset.inf_le hmem_pair)
          have hle_K : β ≤ p g * mbbRatioOn W active p i / W.weight i g :=
            WithTop.coe_le_coe.1 hle_top
          have hmul : β * W.weight i g ≤ p g * mbbRatioOn W active p i :=
            (le_div_iff₀ hpos_v).1 hle_K
          rw [le_div_iff₀ hβ_pos, div_mul_eq_mul_div, div_le_iff₀ (hinv.price_pos g hg_act)]
          linarith
    · have hEq₀ : bangPerBuck W p' i g₀ = mbbRatioOn W active p i / β := by
        rw [bangPerBuck_eq_div, hp'_g₀, show W.weight i g₀ / (β * p g₀) =
          (W.weight i g₀ / p g₀) / β by rw [div_div, mul_comm], ← bangPerBuck_eq_div,
          (mem_mbbSetOn_iff.1 hg₀_mbb).2]
      rw [← hEq₀]
      exact bangPerBuck_le_mbbRatioOn W p' i hg₀_act
  have hmbb_in_iff : ∀ i ∈ RN, ∀ g ∈ RM,
      g ∈ mbbSetOn W active p' i ↔ g ∈ mbbSetOn W active p i := by
    intro i hiRN g hgRM
    have hg_act : g ∈ active := (mem_reachableGoods_iff.1 hgRM).1
    have hp'_g : p' g = β * p g := by
      dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_left hgRM]
    rw [mem_mbbSetOn_iff, mem_mbbSetOn_iff, hα_in i hiRN, bangPerBuck_eq_div, hp'_g,
      show W.weight i g / (β * p g) = (W.weight i g / p g) / β by rw [div_div, mul_comm],
      ← bangPerBuck_eq_div]
    constructor
    · rintro ⟨_, hEq⟩
      exact ⟨hg_act, (div_left_inj₀ hβ_pos.ne').1 hEq⟩
    · rintro ⟨_, hEq⟩
      exact ⟨hg_act, congrArg (· / β) hEq⟩
  -- Step 3: `IsMBBAllocationOn W active A p'`
  have hmbb' : IsMBBAllocationOn W active A p' := by
    intro i g hg
    by_cases hiRN : i ∈ RN
    · exact (hmbb_in_iff i hiRN g (hbun_in_RM i hiRN hg)).2 (hinv.mbb i hg)
    · have hg_act : g ∈ active := hinv.bundle_subset_active i hg
      have hg_notRM : g ∉ RM := Finset.disjoint_left.1 (hbun_disj_RM i hiRN) hg
      have hp'_g : p' g = p g := by
        dsimp only [p']; rw [priceIncreaseStep_eq_ite, ite_eq_right hg_notRM]
      rw [mem_mbbSetOn_iff, hα_out i hiRN, bangPerBuck_eq_div, hp'_g]
      exact mem_mbbSetOn_iff.1 (hinv.mbb i hg)
  -- Step 4: `maxViolation hk A p' = maxViolation hk A p` and `K ⊆ K'`
  have hhat_out : ∀ i ∉ RN, hatPrice p' (A.bundle i) = hatPrice p (A.bundle i) := fun i hiRN =>
    hatPrice_congr fun g hg => by
      dsimp only [p']
      rw [priceIncreaseStep_eq_ite, ite_eq_right (Finset.disjoint_left.1 (hbun_disj_RM i hiRN) hg)]
  have hhat_in : ∀ i ∈ RN, hatPrice p' (A.bundle i) = β * hatPrice p (A.bundle i) :=
    fun i hiRN => by
    rw [← hatPrice_smul hβ_pos.le]
    exact hatPrice_congr fun g hg => by
      dsimp only [p']
      rw [priceIncreaseStep_eq_ite, ite_eq_left (hbun_in_RM i hiRN hg)]
  have hmax_eq : maxViolation hk A p' = maxViolation hk A p := by
    apply le_antisymm
    · rw [maxViolation_le_iff]
      intro i
      by_cases hiRN : i ∈ RN
      · rw [hhat_in i hiRN]
        rcases (hatPrice_nonneg fun g hg => (hinv.price_pos_bundle i hg).le).eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero]
          exact (hinv.spending_nonneg (lastAgent hk)).trans hlast_lt.le
        · have hmem_c : i ∈ RN.filter fun j => 0 < hatPrice p (A.bundle j) :=
            Finset.mem_filter.2 ⟨hiRN, hpos⟩
          have hle_K : β ≤ maxViolation hk A p / hatPrice p (A.bundle i) :=
            WithTop.coe_le_coe.1 (hβ_le2.trans (Finset.inf_le hmem_c))
          exact (le_div_iff₀ hpos).1 hle_K
      · rw [hhat_out i hiRN]
        exact le_maxViolation hk A p i
    · obtain ⟨j₀, hj₀⟩ := exists_eq_maxViolation hk A p
      have hj₀_notRN : j₀ ∉ RN := fun hRN =>
        hdisj ⟨j₀, Finset.mem_inter.2 ⟨mem_maxViolatorSet.2 hj₀, hRN⟩⟩
      rw [← hj₀, ← hhat_out j₀ hj₀_notRN]
      exact le_maxViolation hk A p' j₀
  have hK_sub : ∀ j ∈ Kset, j ∈ maxViolatorSet hk A p' := by
    intro j hjK
    have hj_notRN : j ∉ RN := fun hRN => hdisj ⟨j, Finset.mem_inter.2 ⟨hjK, hRN⟩⟩
    rw [mem_maxViolatorSet, hmax_eq, hhat_out j hj_notRN]
    exact mem_maxViolatorSet.1 hjK
  have hpef1' : ∀ i : Fin k, i ≠ lastAgent hk →
      maxViolation hk A p' ≤ spending p' (A.bundle i) := by
    intro i hi
    rw [hmax_eq]
    calc
      maxViolation hk A p ≤ spending p (A.bundle i) := hinv.pef1_except_last i hi
      _ ≤ spending p' (A.bundle i) :=
        Finset.sum_le_sum fun g hg => hp'_ge g (hinv.bundle_subset_active i hg)
  exact ⟨hβ_gt1, hβ_val, hp'_ge, ⟨hinv.alloc_eq, hp'_pos, hmbb', hpef1'⟩,
    hmax_eq, hK_sub, hα_in, hmbb_in_iff, hno_out_edge⟩

/-! ### Transfer step analysis (`lem:mbb`, `lem:pEF1invariant`) -/

/-- Detailed structural consequences of a transfer step (Algorithm 3), proving Lemma 4.2
(`lem:mbb`) and Lemma 4.3 (`lem:pEF1invariant`) and exposing the exact path `P` and critical
indices `a, b` for Lemma 4.6 (`lem:find`). -/
theorem transferStep_spec {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (hinv : StepInv W hk active A p)
    (hnot : ¬ maxViolation hk A p ≤ minSpending hk A p)
    (hne : (maxViolatorSet hk A p ∩
      reachableAgents W active A p (minSpenderSet hk A p)).Nonempty) :
    let L := minSpenderSet hk A p
    let Kset := maxViolatorSet hk A p
    let P := findShortestPath W active A p L Kset hne
    let a := transferIndexA hk A p P
    let b := transferIndexB hk A p P a
    let A' := transferStep W hk active A p
    0 < P.len ∧ 1 ≤ a ∧ a ≤ P.len ∧ b < a ∧
      (∀ ha : a ≤ P.len, ∀ hba : b < a,
        let hP := isShortestAugPath_findShortestPath W active A p L Kset hne
        A' = applyPathTransfer A P b a hba ha hP.agent_injective hP.good_injective
          (fun r => (hP.step_valid r).2.2)) ∧
      StepInv W hk active A' p ∧
      maxViolation hk A' p ≤ maxViolation hk A p := by
  obtain ⟨hlast_lt, hL, hnotK, _, _⟩ := cor_minSpenderSet_eq_singleton_last hinv hnot
  set L := minSpenderSet hk A p
  set Kset := maxViolatorSet hk A p
  set P := findShortestPath W active A p L Kset hne
  have hP : IsShortestAugPath W active A p L Kset P :=
    isShortestAugPath_findShortestPath W active A p L Kset hne
  have hP0_eq : P.agent 0 = lastAgent hk := by
    have h0 := hP.start_mem
    rw [hL, Finset.mem_singleton] at h0
    exact h0
  have hPlen_pos : 0 < P.len := by
    by_contra h0
    have hlen0 : P.len = 0 := by omega
    have hend := hP.end_mem
    have hidx : (⟨P.len, Nat.lt_succ_self P.len⟩ : Fin (P.len + 1)) = 0 := Fin.ext hlen0
    rw [hidx, hP0_eq] at hend
    exact hnotK hend
  have hlast_ge : maxViolation hk A p ≤
      spending p (A.bundle (P.agent ⟨P.len, Nat.lt_succ_self P.len⟩) \
        {P.good ⟨P.len - 1, by omega⟩}) := by
    have hsu : (⟨P.len - 1, by omega⟩ : Fin P.len).succ = ⟨P.len, Nat.lt_succ_self P.len⟩ :=
      Fin.ext (by simp; omega)
    have hgood_mem : P.good ⟨P.len - 1, by omega⟩ ∈
        A.bundle (P.agent ⟨P.len, Nat.lt_succ_self P.len⟩) := hsu ▸ (hP.step_valid _).2.2
    calc
      maxViolation hk A p = hatPrice p (A.bundle (P.agent ⟨P.len, Nat.lt_succ_self P.len⟩)) :=
        (mem_maxViolatorSet.1 hP.end_mem).symm
      _ ≤ spending p (A.bundle (P.agent ⟨P.len, Nat.lt_succ_self P.len⟩) \
            {P.good ⟨P.len - 1, by omega⟩}) :=
        hatPrice_le_sdiff_singleton p hgood_mem
  set a := transferIndexA hk A p P
  obtain ⟨ha1, hale, ha_ge, ha_min⟩ := transferIndexA_spec hPlen_pos hlast_ge
  set b := transferIndexB hk A p P a
  obtain ⟨hba, hb_le, hb_max⟩ := transferIndexB_spec (hk := hk) (A := A) (p := p) (P := P) ha1
  have hA'_eq : transferStep W hk active A p =
      applyPathTransfer A P b a hba hale hP.agent_injective hP.good_injective
        (fun r => (hP.step_valid r).2.2) := by
    rw [transferStep_eq_dite]
    dsimp only
    rw [dite_eq_left hne, dite_eq_left ⟨hba, hale⟩]
  set A' := transferStep W hk active A p
  have halloc' : A'.allocatedGoods = active := by
    rw [hA'_eq, allocatedGoods_applyPathTransfer, hinv.alloc_eq]
  -- Helper: exact bundle formulas for `A'`
  have hbun_eq : ∀ i : Fin k, A'.bundle i = transferBundle A P b a hale i := fun i => by
    rw [hA'_eq]; rfl
  -- Part 1: MBB invariant `IsMBBAllocationOn W active A' p` (`lem:mbb`)
  have hmbb' : IsMBBAllocationOn W active A' p := by
    intro i g hg
    rw [hbun_eq] at hg
    by_cases hmov : ∃ c : Fin P.len, b ≤ c.val ∧ c.val < a ∧ P.good c = g
    · obtain ⟨c, hbc, hca, rfl⟩ := hmov
      have hi := (mem_transferBundle_moved hba hale hP.agent_injective hP.good_injective
        (fun r => (hP.step_valid r).2.2) hbc hca).1 hg
      rw [hi]
      exact (hP.step_valid c).2.1
    · push Not at hmov
      exact hinv.mbb i ((mem_transferBundle_unmoved hale hmov i).1 hg)
  -- Part 2: `∀ i ≠ lastAgent hk, maxViolation hk A p ≤ spending p (A'.bundle i)`
  -- (`main.tex:589-610`)
  have hspend_ge : ∀ i : Fin k, i ≠ lastAgent hk →
      maxViolation hk A p ≤ spending p (A'.bundle i) := by
    intro i hi_ne
    rw [hbun_eq, transferBundle_eq_match]
    cases hpos : pathPos P i with
    | none => exact hinv.pef1_except_last i hi_ne
    | some r =>
      have hri : P.agent r = i := (pathPos_eq_some_iff hP.agent_injective).1 hpos
      dsimp only
      split_ifs with h1 h2 h3
      · -- Case `i = i_a`: `r.val = a`
        have ha_lt : a - 1 < P.len := by omega
        have hr_eq : r = (⟨a - 1, ha_lt⟩ : Fin P.len).succ := Fin.ext (by simp; omega)
        have hagent_eq : P.agent (⟨a - 1, ha_lt⟩ : Fin P.len).succ = i := hr_eq ▸ hri
        simpa only [a, hagent_eq] using ha_ge ha_lt
      · -- Case `i = i_b` (with `i ≠ lastAgent hk`): acquires `g_{b+1}`
        have hgb_not : P.good ⟨b, by omega⟩ ∉ A.bundle i := by
          intro hmem
          have heq := A.eq_of_mem_bundle hmem (hP.step_valid ⟨b, by omega⟩).2.2
          have hr_eq := hP.agent_injective (hri.trans heq)
          have := congrArg Fin.val hr_eq
          simp only [Fin.val_succ] at this
          omega
        rw [spending_insert hgb_not]
        have hp_pos : 0 < p (P.good ⟨b, by omega⟩) :=
          hinv.price_pos _ (hP.step_valid ⟨b, by omega⟩).1
        linarith [hinv.pef1_except_last i hi_ne]
      · -- Case `i = i_c` with `b < c < a`: acquires `g_{c+1}`, relinquishes `g_c`
        have hr_lt : r.val < P.len := by omega
        have hr_eq : r = (⟨r.val, hr_lt⟩ : Fin P.len).castSucc := Fin.ext rfl
        have hagent_eq : P.agent (⟨r.val, hr_lt⟩ : Fin P.len).castSucc = i := hr_eq ▸ hri
        simpa only [hagent_eq] using (hb_max ⟨r.val, hr_lt⟩ h3.1 h3.2).le
      · exact hinv.pef1_except_last i hi_ne
  -- Part 3: `maxViolation hk A' p ≤ maxViolation hk A p` (`main.tex:612-643`)
  have hmax_le : maxViolation hk A' p ≤ maxViolation hk A p := by
    rw [maxViolation_le_iff]
    intro i
    by_cases hi_last : i = lastAgent hk
    · -- Case `i = k`: either unchanged or gains `g_1` (when `b = 0`)
      subst hi_last
      rw [hbun_eq, transferBundle_eq_match]
      have hpos0 : pathPos P (lastAgent hk) = some 0 :=
        (pathPos_eq_some_iff hP.agent_injective).2 hP0_eq
      rw [hpos0]
      dsimp only
      split_ifs with h1 h2 h3
      · simp only [Fin.val_zero] at h1; omega
      · -- `b = 0`: `A'_k = insert (P.good 0) (A_k)`
        have hg0_not : P.good ⟨b, by omega⟩ ∉ A.bundle (lastAgent hk) := by
          intro hmem
          have heq := A.eq_of_mem_bundle hmem (hP.step_valid ⟨b, by omega⟩).2.2
          have hr_eq := hP.agent_injective (hP0_eq.trans heq)
          have := congrArg Fin.val hr_eq
          simp at this
        have hsdiff : insert (P.good ⟨b, by omega⟩) (A.bundle (lastAgent hk)) \
            {P.good ⟨b, by omega⟩} = A.bundle (lastAgent hk) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, hne⟩ => hx.resolve_left hne,
            fun hx => ⟨Or.inr hx, fun hEq => hg0_not (hEq ▸ hx)⟩⟩
        calc
          hatPrice p (insert (P.good ⟨b, by omega⟩) (A.bundle (lastAgent hk)))
              ≤ spending p (insert (P.good ⟨b, by omega⟩) (A.bundle (lastAgent hk)) \
                  {P.good ⟨b, by omega⟩}) :=
            hatPrice_le_sdiff_singleton p (Finset.mem_insert_self _ _)
          _ = spending p (A.bundle (lastAgent hk)) := by rw [hsdiff]
          _ ≤ maxViolation hk A p := hlast_lt.le
      · simp only [Fin.val_zero] at h3; omega
      · exact (hatPrice_le_spending fun g hg => (hinv.price_pos_bundle _ hg).le).trans hlast_lt.le
    · -- Case `i ≠ k`: 4 subcases of `main.tex:622-643`
      rw [hbun_eq, transferBundle_eq_match]
      cases hpos : pathPos P i with
      | none => exact le_maxViolation hk A p i
      | some r =>
        have hri : P.agent r = i := (pathPos_eq_some_iff hP.agent_injective).1 hpos
        dsimp only
        split_ifs with h1 h2 h3
        · -- `i = i_a`: relinquishes `g_a`
          exact (hatPrice_mono (fun g hg => (hinv.price_pos_bundle i hg).le)
            Finset.sdiff_subset).trans (le_maxViolation hk A p i)
        · -- `i = i_b` (with `i ≠ k`, so `1 ≤ b`): acquires `g_{b+1}`
          have hb_pos : 1 ≤ b := by
            by_contra h0
            have hb0 : b = 0 := by omega
            have hr0 : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hr0, hP0_eq] at hri
            exact hi_last hri.symm
          have hb_lt : b < P.len := by omega
          have hr_eq : r = (⟨b, hb_lt⟩ : Fin P.len).castSucc := Fin.ext h2.1
          have hgb_mem : P.good ⟨b - 1, by omega⟩ ∈ A.bundle i := by
            have hsu : (⟨b - 1, by omega⟩ : Fin P.len).succ = r := Fin.ext (by simp; omega)
            have hagent_su : P.agent (⟨b - 1, by omega⟩ : Fin P.len).succ = i :=
              (congrArg P.agent hsu).trans hri
            have hm := (hP.step_valid ⟨b - 1, by omega⟩).2.2
            rwa [hagent_su] at hm
          calc
            hatPrice p (insert (P.good ⟨b, by omega⟩) (A.bundle i))
                ≤ spending p (insert (P.good ⟨b, by omega⟩) (A.bundle i) \
                    {P.good ⟨b - 1, by omega⟩}) :=
              hatPrice_le_sdiff_singleton p (Finset.mem_insert_of_mem hgb_mem)
            _ ≤ maxViolation hk A p := by
              have hagent_eq : P.agent (⟨b, hb_lt⟩ : Fin P.len).castSucc = i := hr_eq ▸ hri
              simpa only [b, a, hagent_eq] using hb_le hb_pos hb_lt
        · -- `i = i_c` with `b < c < a`: acquires `g_{c+1}`, relinquishes `g_c`
          have hc_lt : r.val < P.len := by omega
          have hgc_ne : P.good ⟨r.val, hc_lt⟩ ≠ P.good ⟨r.val - 1, by omega⟩ := fun hEq => by
            have hv := congrArg Fin.val (hP.good_injective hEq)
            dsimp only at hv; omega
          have hgc_not : P.good ⟨r.val, hc_lt⟩ ∉ A.bundle i := fun hmem => by
            have heq := A.eq_of_mem_bundle hmem (hP.step_valid ⟨r.val, hc_lt⟩).2.2
            have hr_eq := hP.agent_injective (hri.trans heq)
            have hv := congrArg Fin.val hr_eq
            simp only [Fin.val_succ] at hv; omega
          have hmem_new : P.good ⟨r.val, hc_lt⟩ ∈
              insert (P.good ⟨r.val, hc_lt⟩) (A.bundle i) \ {P.good ⟨r.val - 1, by omega⟩} :=
            Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, Finset.notMem_singleton.2 hgc_ne⟩
          have hsdiff_eq : (insert (P.good ⟨r.val, hc_lt⟩) (A.bundle i) \
              {P.good ⟨r.val - 1, by omega⟩}) \ {P.good ⟨r.val, hc_lt⟩} =
              A.bundle i \ {P.good ⟨r.val - 1, by omega⟩} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨⟨hx, hx1⟩, hx2⟩ => ⟨hx.resolve_left hx2, hx1⟩,
              fun ⟨hx, hx1⟩ => ⟨⟨Or.inr hx, hx1⟩, fun hEq => hgc_not (hEq ▸ hx)⟩⟩
          have hr_succ : r = (⟨r.val - 1, by omega⟩ : Fin P.len).succ := Fin.ext (by simp; omega)
          calc
            hatPrice p (insert (P.good ⟨r.val, hc_lt⟩) (A.bundle i) \
                {P.good ⟨r.val - 1, by omega⟩})
                ≤ spending p ((insert (P.good ⟨r.val, hc_lt⟩) (A.bundle i) \
                    {P.good ⟨r.val - 1, by omega⟩}) \ {P.good ⟨r.val, hc_lt⟩}) :=
              hatPrice_le_sdiff_singleton p hmem_new
            _ = spending p (A.bundle i \ {P.good ⟨r.val - 1, by omega⟩}) := by rw [hsdiff_eq]
            _ ≤ maxViolation hk A p := by
              have hagent_eq : P.agent (⟨r.val - 1, by omega⟩ : Fin P.len).succ = i :=
                hr_succ ▸ hri
              simpa only [hagent_eq] using
                (ha_min ⟨r.val - 1, by omega⟩ (show r.val - 1 + 1 < a by omega)).le
        · exact le_maxViolation hk A p i
  have hpef1' : ∀ i : Fin k, i ≠ lastAgent hk →
      maxViolation hk A' p ≤ spending p (A'.bundle i) := fun i hi =>
    hmax_le.trans (hspend_ge i hi)
  exact ⟨hPlen_pos, ha1, hale, hba, fun _ _ => hA'_eq,
    ⟨halloc', hinv.price_pos, hmbb', hpef1'⟩, hmax_le⟩

/-! ### Induction over all time-steps `t` of `FindSolution` -/

/-- One iteration of `findSolutionStep` preserves `StepInv` and never decreases active prices. -/
theorem stepInv_findSolutionStep {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card) :
    let st' := findSolutionStep W hk active st
    StepInv W hk active st'.1 st'.2 ∧ ∀ g ∈ active, st.2 g ≤ st'.2 g := by
  dsimp only
  rw [findSolutionStep_eq_ite]
  split_ifs with hpef1 hne
  · exact ⟨hinv, fun _ _ => le_rfl⟩
  · have htr := transferStep_spec hinv hpef1 hne
    exact ⟨htr.2.2.2.2.2.1, fun _ _ => le_rfl⟩
  · have hpr := priceIncreaseStep_spec hinv hhall hpef1 hne
    exact ⟨hpr.2.2.2.1, hpr.2.2.1⟩

/-- `StepInv` holds at every time-step `t` of `FindSolution`, and prices are non-decreasing in `t`.
Combines **Lemma 3.3 (`lem:price`)**, **Lemma 4.2 (`lem:mbb`)**, and **Lemma 4.3
(`lem:pEF1invariant`)**. -/
theorem stepInv_findSolutionStep_iter {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card) (t : ℕ) :
    let stt := (findSolutionStep W hk active)^[t] st
    StepInv W hk active stt.1 stt.2 ∧ ∀ g ∈ active, st.2 g ≤ stt.2 g := by
  induction t with
  | zero => exact ⟨hinv, fun _ _ => le_rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv_t, hmono_t⟩ := ih
    obtain ⟨hinv_succ, hmono_step⟩ := stepInv_findSolutionStep hinv_t hhall
    exact ⟨hinv_succ, fun g hg => (hmono_t g hg).trans (hmono_step g hg)⟩

/-- **Lemma 4.2 (`lem:mbb`, `main.tex:543-565`)**: at any time-step `t` of `FindSolution`,
`x^t_i ⊆ MBB^t_i` for every agent `i`. -/
theorem lem_mbb_invariant {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card) (t : ℕ) :
    let stt := (findSolutionStep W hk active)^[t] st
    IsMBBAllocationOn W active stt.1 stt.2 :=
  (stepInv_findSolutionStep_iter hinv hhall t).1.mbb

/-- **Lemma 4.3 (`lem:pEF1invariant`, `main.tex:567-646`)**: at any time-step `t` of `FindSolution`,
`(x^t, p^t)` is `pEF1` except for agent `k`. -/
theorem lem_pEF1_except_last_invariant {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card) (t : ℕ) :
    let stt := (findSolutionStep W hk active)^[t] st
    ∀ i : Fin k, i ≠ lastAgent hk → maxViolation hk stt.1 stt.2 ≤ spending stt.2 (stt.1.bundle i) :=
  (stepInv_findSolutionStep_iter hinv hhall t).1.pef1_except_last

/-- **Lemma 3.3 (`lem:price`, `main.tex:405-441`)** during `FindSolution`: prices of all active
goods remain positive and monotonically non-decreasing across all time-steps `t₁ ≤ t₂`. -/
theorem lem_price_pos_and_monotone_findSolution {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → K)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (∀ g ∈ active, 0 < ((findSolutionStep W hk active)^[t₂] st).2 g) ∧
      (∀ g ∈ active,
        ((findSolutionStep W hk active)^[t₁] st).2 g ≤
          ((findSolutionStep W hk active)^[t₂] st).2 g) := by
  have hinv1 := (stepInv_findSolutionStep_iter hinv hhall t₁).1
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hiter : (findSolutionStep W hk active)^[t₁ + δ] st =
      (findSolutionStep W hk active)^[δ] ((findSolutionStep W hk active)^[t₁] st) := by
    rw [add_comm, Function.iterate_add_apply]
  rw [hiter]
  have hres := stepInv_findSolutionStep_iter hinv1 hhall δ
  exact ⟨hres.1.price_pos, hres.2⟩

end Invariants

/-! ### Outer-iteration initialization (`main.tex:657-676`) -/

section OuterInit

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Hall's condition plus `pEF1` with positive prices implies every agent in `[k]` holds at least
one good (`main.tex:671-673`). -/
theorem bundle_nonempty_of_pEF1_and_hall {k : ℕ} {W : AdditiveValuation k m K} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → K}
    (halloc : A.allocatedGoods = active)
    (hp : ∀ g ∈ active, 0 < p g)
    (hpef1 : maxViolation hk A p ≤ minSpending hk A p)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    (j : Fin k) : (A.bundle j).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hmin0 : minSpending hk A p ≤ 0 := by
    have hle := minSpending_le hk A p j
    rw [hemp, spending_empty] at hle
    exact hle
  have hcard_le1 : ∀ i : Fin k, (A.bundle i).card ≤ 1 := by
    intro i
    by_contra hgt
    push Not at hgt
    have hpos_hat : 0 < hatPrice p (A.bundle i) :=
      (hatPrice_pos_iff fun g hg =>
        hp g (halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i, hg⟩)).2 hgt
    have hle := (le_maxViolation hk A p i).trans hpef1
    linarith
  have hact_card : active.card = ∑ i : Fin k, (A.bundle i).card := by
    rw [← halloc, BundleAllocation.allocatedGoods, Finset.card_biUnion]
    intro x _ y _ hxy
    exact A.pairwiseDisjoint hxy
  have hsum_lt : ∑ i : Fin k, (A.bundle i).card < k := by
    calc
      ∑ i : Fin k, (A.bundle i).card < ∑ _i : Fin k, 1 := by
        refine Finset.sum_lt_sum (fun i _ => hcard_le1 i) ?_
        exact ⟨j, Finset.mem_univ j, by rw [hemp]; simp⟩
      _ = k := by simp
  have hhall_all : k ≤ active.card := by
    have h1 := hhall Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (Finset.card_le_card (Finset.filter_subset _ _))
  omega

/-- Adding agent `k` with `addAgentBundleSafe` and `initPriceForNew` establishes `StepInv` for
stage `k + 1` (covering both the base case `k = 0` and the inductive step `k > 0`,
`main.tex:657-676`). -/
theorem stepInv_addAgentInit {W : AdditiveValuation n m K}
    (hhall : SatisfiesHallCondition W) {k : ℕ} (hk : k < n)
    {A : BundleAllocation k m} {p : Fin m → K}
    (halloc : A.allocatedGoods = activeGoods W hk.le)
    (hp : ∀ g ∈ activeGoods W hk.le, 0 < p g)
    (hmbb : IsMBBAllocationOn (prefixValuation W hk.le) (activeGoods W hk.le) A p)
    (hpef1 : ∀ hpos : 0 < k, maxViolation hpos A p ≤ minSpending hpos A p) :
    let hk_succ : k + 1 ≤ n := Nat.succ_le_of_lt hk
    let Ainit := addAgentBundleSafe W hk A
    let pinit := initPriceForNew W hk p
    StepInv (prefixValuation W hk_succ) (Nat.succ_pos k) (activeGoods W hk_succ) Ainit pinit ∧
      (∀ g ∈ activeGoods W hk.le, pinit g = p g) := by
  have hk_succ : k + 1 ≤ n := Nat.succ_le_of_lt hk
  set active := activeGoods W hk.le
  set Mnew := newGoods W hk
  set active' := activeGoods W hk_succ
  set Ainit := addAgentBundleSafe W hk A
  set pinit := initPriceForNew W hk p
  have hAinit_eq : Ainit = addAgentBundle W hk A halloc :=
    addAgentBundleSafe_of_eq W hk halloc
  have halloc' : Ainit.allocatedGoods = active' := by
    rw [hAinit_eq]
    exact allocatedGoods_addAgentBundle W hk A halloc
  have hdisj_M : Disjoint active Mnew := disjoint_activeGoods_newGoods W hk
  have hactive'_eq : active' = active ∪ Mnew := activeGoods_succ W hk
  -- Positive `minP`, `m`, and `maxV`
  obtain ⟨g_pos, hg_pos⟩ := hhall.agent_has_pos_good ⟨k, hk⟩
  have hm_pos : 0 < m := Fin.pos g_pos
  have hm_K_pos : (0 : K) < (m : K) := Nat.cast_pos.2 hm_pos
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨g_pos, Finset.mem_univ g_pos⟩
  set minP : K := if h : active.Nonempty then (active.image p).min' (h.image _) else 1
  set maxV : K :=
    if h : (Finset.univ : Finset (Fin m)).Nonempty then
      (Finset.univ.image (W.weight ⟨k, hk⟩)).max' (h.image _)
    else 1
  have hminP_pos : 0 < minP := by
    dsimp only [minP]
    split_ifs with hne
    · obtain ⟨h, hh, hEq⟩ := Finset.mem_image.1 (Finset.min'_mem (active.image p) (hne.image _))
      exact hEq ▸ hp h hh
    · exact zero_lt_one
  have hminP_le : ∀ h ∈ active, minP ≤ p h := fun h hh => by
    have hne : active.Nonempty := ⟨h, hh⟩
    dsimp only [minP]
    rw [dite_eq_left hne]
    exact Finset.min'_le (active.image p) _ (Finset.mem_image_of_mem _ hh)
  have hmaxV_ge : ∀ h : Fin m, W.weight ⟨k, hk⟩ h ≤ maxV := fun h => by
    dsimp only [maxV]
    rw [dite_eq_left huniv_ne]
    exact Finset.le_max' (Finset.univ.image (W.weight ⟨k, hk⟩)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ h))
  have hmaxV_pos : 0 < maxV := hg_pos.trans_le (hmaxV_ge g_pos)
  have hpinit_old : ∀ g ∈ active, pinit g = p g := fun g hg => by
    dsimp only [pinit]
    rw [initPriceForNew_eq_ite]
    dsimp only
    rw [ite_eq_right (Finset.disjoint_left.1 hdisj_M hg)]
  have hpinit_new : ∀ g ∈ Mnew, pinit g = W.weight ⟨k, hk⟩ g * minP / ((m : K) * maxV) :=
    fun g hg => by
      dsimp only [pinit]
      rw [initPriceForNew_eq_ite]
      dsimp only
      rw [ite_eq_left hg]
  have hpinit_pos : ∀ g ∈ active', 0 < pinit g := by
    intro g hg
    rw [hactive'_eq, Finset.mem_union] at hg
    rcases hg with hg_old | hg_new
    · rw [hpinit_old g hg_old]
      exact hp g hg_old
    · rw [hpinit_new g hg_new]
      exact div_pos (mul_pos ((mem_newGoods_iff hk).1 hg_new).2 hminP_pos)
        (mul_pos hm_K_pos hmaxV_pos)
  -- MBB for agent `k` (lastAgent) and for existing agents `j < k` (`main.tex:663-669`)
  have hmbb' : IsMBBAllocationOn (prefixValuation W hk_succ) active' Ainit pinit := by
    intro i g hg
    rw [hAinit_eq] at hg
    refine Fin.lastCases ?_ (fun j => ?_) i hg
    · -- Newly added agent `Fin.last k`: holds `Mnew`
      intro hg_new
      have hg_Mnew : g ∈ Mnew := by
        simpa only [addAgentBundle_bundle, Fin.snoc_last] using hg_new
      have hv_pos : 0 < W.weight ⟨k, hk⟩ g := ((mem_newGoods_iff hk).1 hg_Mnew).2
      have hcast_last : Fin.castLE hk_succ (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
      have hbpb_g : bangPerBuck (prefixValuation W hk_succ) pinit (Fin.last k) g =
          (m : K) * maxV / minP := by
        simp only [bangPerBuck_eq_div, prefixValuation_weight, hcast_last, hpinit_new g hg_Mnew]
        field_simp [hv_pos.ne', hminP_pos.ne', hm_K_pos.ne', hmaxV_pos.ne']
      rw [mem_mbbSetOn_iff]
      refine ⟨hactive'_eq ▸ Finset.mem_union_right active hg_Mnew, ?_⟩
      apply le_antisymm
        (bangPerBuck_le_mbbRatioOn _ _ _ (hactive'_eq ▸ Finset.mem_union_right _ hg_Mnew))
      obtain ⟨h, hh_act', hh_mbb⟩ := exists_mem_mbbSetOn (prefixValuation W hk_succ)
        ⟨g, hactive'_eq ▸ Finset.mem_union_right _ hg_Mnew⟩ pinit (Fin.last k)
      rw [← (mem_mbbSetOn_iff.1 hh_mbb).2, hbpb_g]
      rw [hactive'_eq, Finset.mem_union] at hh_act'
      rcases hh_act' with hh_old | hh_new
      · simp only [bangPerBuck_eq_div, prefixValuation_weight, hcast_last, hpinit_old h hh_old]
        have h1 : W.weight ⟨k, hk⟩ h ≤ (m : K) * maxV := by
          have hm1 : (1 : K) ≤ (m : K) := by exact_mod_cast hm_pos
          calc
            W.weight ⟨k, hk⟩ h ≤ maxV := hmaxV_ge h
            _ = 1 * maxV := (one_mul _).symm
            _ ≤ (m : K) * maxV := mul_le_mul_of_nonneg_right hm1 hmaxV_pos.le
        calc
          W.weight ⟨k, hk⟩ h / p h ≤ ((m : K) * maxV) / p h :=
            div_le_div_of_nonneg_right h1 (hp h hh_old).le
          _ ≤ ((m : K) * maxV) / minP :=
            div_le_div_of_nonneg_left (mul_nonneg hm_K_pos.le hmaxV_pos.le) hminP_pos
              (hminP_le h hh_old)
      · have hvh_pos : 0 < W.weight ⟨k, hk⟩ h := ((mem_newGoods_iff hk).1 hh_new).2
        simp only [bangPerBuck_eq_div, prefixValuation_weight, hcast_last, hpinit_new h hh_new]
        have hEq : W.weight ⟨k, hk⟩ h / (W.weight ⟨k, hk⟩ h * minP / ((m : K) * maxV)) =
            (m : K) * maxV / minP := by
          field_simp [hvh_pos.ne', hminP_pos.ne', hm_K_pos.ne', hmaxV_pos.ne']
        exact hEq.le
    · -- Existing agent `j.castSucc`: `v_{j, h} = 0` for `h ∈ Mnew`, so MBB ratio unchanged
      intro hg_j
      have hg_old_bun : g ∈ A.bundle j := by
        simpa only [addAgentBundle_bundle, Fin.snoc_castSucc] using hg_j
      have hg_old : g ∈ active := halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨j, hg_old_bun⟩
      have hcast_j : Fin.castLE hk_succ j.castSucc = Fin.castLE hk.le j := Fin.ext rfl
      have hα_eq : mbbRatioOn (prefixValuation W hk_succ) active' pinit j.castSucc =
          mbbRatioOn (prefixValuation W hk.le) active p j := by
        apply le_antisymm
        · obtain ⟨h, hh_act', hh_mbb⟩ := exists_mem_mbbSetOn (prefixValuation W hk_succ)
            ⟨g, hactive'_eq ▸ Finset.mem_union_left _ hg_old⟩ pinit j.castSucc
          rw [← (mem_mbbSetOn_iff.1 hh_mbb).2]
          rw [hactive'_eq, Finset.mem_union] at hh_act'
          rcases hh_act' with hh_old | hh_new
          · have hEq : bangPerBuck (prefixValuation W hk_succ) pinit j.castSucc h =
                bangPerBuck (prefixValuation W hk.le) p j h := by
              simp [bangPerBuck_eq_div, prefixValuation_weight, hcast_j, hpinit_old h hh_old]
            rw [hEq]
            exact bangPerBuck_le_mbbRatioOn _ p j hh_old
          · have h0 : W.weight (Fin.castLE hk.le j) h = 0 :=
              weight_eq_zero_of_lt_of_mem_newGoods hk hh_new
            simp only [bangPerBuck_eq_div, prefixValuation_weight, hcast_j, h0, zero_div]
            exact (div_nonneg (W.weight_nonneg _ g) (hp g hg_old).le).trans
              (bangPerBuck_le_mbbRatioOn (prefixValuation W hk.le) p j hg_old)
        · have hEq : bangPerBuck (prefixValuation W hk.le) p j g =
              bangPerBuck (prefixValuation W hk_succ) pinit j.castSucc g := by
            simp [bangPerBuck_eq_div, prefixValuation_weight, hcast_j, hpinit_old g hg_old]
          rw [← (mem_mbbSetOn_iff.1 (hmbb j hg_old_bun)).2, hEq]
          exact bangPerBuck_le_mbbRatioOn _ pinit j.castSucc
            (hactive'_eq ▸ Finset.mem_union_left _ hg_old)
      rw [mem_mbbSetOn_iff, hα_eq]
      refine ⟨hactive'_eq ▸ Finset.mem_union_left _ hg_old, ?_⟩
      have hEq : bangPerBuck (prefixValuation W hk_succ) pinit j.castSucc g =
          bangPerBuck (prefixValuation W hk.le) p j g := by
        simp [bangPerBuck_eq_div, prefixValuation_weight, hcast_j, hpinit_old g hg_old]
      rw [hEq]
      exact (mem_mbbSetOn_iff.1 (hmbb j hg_old_bun)).2
  -- pEF1 except for `lastAgent (Nat.succ_pos k)` (`main.tex:671-675`)
  have hpef1' : ∀ i : Fin (k + 1), i ≠ lastAgent (Nat.succ_pos k) →
      maxViolation (Nat.succ_pos k) Ainit pinit ≤ spending pinit (Ainit.bundle i) := by
    intro i hi_ne
    have hlt_k : i.val < k := by
      have hne_val : i.val ≠ k := fun hv => hi_ne (Fin.ext hv)
      omega
    have hk_pos : 0 < k := Nat.zero_lt_of_lt hlt_k
    let i' : Fin k := ⟨i.val, hlt_k⟩
    have hi_cast : i = i'.castSucc := Fin.ext rfl
    have hbun_i : Ainit.bundle i = A.bundle i' := by
      rw [hAinit_eq, hi_cast, addAgentBundle_bundle, Fin.snoc_castSucc]
    have hsp_i : spending pinit (Ainit.bundle i) = spending p (A.bundle i') := by
      rw [hbun_i]
      exact Finset.sum_congr rfl fun g hg =>
        hpinit_old g (halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i', hg⟩)
    rw [hsp_i, maxViolation_le_iff]
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- `j = Fin.last k`: `pinit(Mnew) ≤ minP ≤ p(A.bundle i')`
      have hbun_last : Ainit.bundle (Fin.last k) = Mnew := by
        rw [hAinit_eq, addAgentBundle_bundle, Fin.snoc_last]
      have hhat_le : hatPrice pinit (Ainit.bundle (Fin.last k)) ≤ spending pinit Mnew := by
        rw [hbun_last]
        exact hatPrice_le_spending fun g hg =>
          (hpinit_pos g (hactive'_eq ▸ Finset.mem_union_right _ hg)).le
      have hsp_new_le : spending pinit Mnew ≤ minP := by
        have hterm : ∀ g ∈ Mnew, pinit g ≤ minP / (m : K) := fun g hg => by
          rw [hpinit_new g hg]
          have h1 : W.weight ⟨k, hk⟩ g * minP ≤ maxV * minP :=
            mul_le_mul_of_nonneg_right (hmaxV_ge g) hminP_pos.le
          have h2 : W.weight ⟨k, hk⟩ g * minP / ((m : K) * maxV) ≤
              maxV * minP / ((m : K) * maxV) :=
            div_le_div_of_nonneg_right h1 (mul_pos hm_K_pos hmaxV_pos).le
          have h3 : maxV * minP / ((m : K) * maxV) = minP / (m : K) := by
            field_simp [hm_K_pos.ne', hmaxV_pos.ne']
          exact h3 ▸ h2
        calc
          spending pinit Mnew ≤ ∑ _g ∈ Mnew, (minP / (m : K)) := Finset.sum_le_sum hterm
          _ = (Mnew.card : K) * (minP / (m : K)) := by simp
          _ ≤ (m : K) * (minP / (m : K)) := by
            have hcard : (Mnew.card : K) ≤ (m : K) := by
              exact_mod_cast (Finset.card_le_univ Mnew).trans_eq (Fintype.card_fin m)
            exact mul_le_mul_of_nonneg_right hcard (div_nonneg hminP_pos.le hm_K_pos.le)
          _ = minP := by field_simp [hm_K_pos.ne']
      have hne_i' : (A.bundle i').Nonempty :=
        bundle_nonempty_of_pEF1_and_hall (W := prefixValuation W hk.le) (hk := hk_pos)
          halloc hp (hpef1 hk_pos) (ob_hall_prefix hhall hk.le).2 i'
      obtain ⟨g_i, hg_i⟩ := hne_i'
      have hminP_le_i' : minP ≤ spending p (A.bundle i') :=
        (hminP_le g_i (halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i', hg_i⟩)).trans
          (Finset.single_le_sum (fun g hg =>
            (hp g (halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i', hg⟩)).le) hg_i)
      exact hhat_le.trans (hsp_new_le.trans hminP_le_i')
    · -- `j = j'.castSucc`: follows from `hpef1 hk_pos` on stage `k`
      have hbun_j : Ainit.bundle j'.castSucc = A.bundle j' := by
        rw [hAinit_eq, addAgentBundle_bundle, Fin.snoc_castSucc]
      have hhat_j : hatPrice pinit (Ainit.bundle j'.castSucc) = hatPrice p (A.bundle j') := by
        rw [hbun_j]
        exact hatPrice_congr fun g hg =>
          hpinit_old g (halloc ▸ BundleAllocation.mem_allocatedGoods.2 ⟨j', hg⟩)
      rw [hhat_j]
      exact (le_maxViolation hk_pos A p j').trans
        ((hpef1 hk_pos).trans (minSpending_le hk_pos A p i'))
  exact ⟨⟨halloc', hpinit_pos, hmbb', hpef1'⟩, hpinit_old⟩

end OuterInit

end Papers.arxiv_2411_01810
