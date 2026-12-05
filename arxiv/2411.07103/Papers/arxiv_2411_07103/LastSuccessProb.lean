module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07103.LastSuccessUnimodality

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation

/-!
# Probabilistic Link for Last-Success Bernoulli Stopping Problems

This module formalizes the exact probabilistic identity connecting stopped Bernoulli rewards with
payoff $f_k = u_{m-1}(k + 1; \ell - 1)$ to the last-success range probability
$\mathbb{P}[\ell \le \sum_{j \ge \tau} X_j \le m]$ in Section 4 (`\label{sec5}`, lines 580–636)
of Zakaria Derbazi, *"On a connection between total positivity and Bernoulli stopping problems"*
(`arXiv:2411.07103`).

## Main declarations

- `Papers.arxiv_2411_07103.integral_bernoulliReward_eq_prob_lastSuccessRangeEvent`: exact link
  between stopped reward expectation with $f_k = u_{m-1}(k + 1; \ell - 1)$ and the probability
  $\mathbb{P}[\ell \le \sum_{j \ge \tau} X_j \le m]$.

## Source correspondence

- `myopic_20251225.tex:580-614`:
  `integral_bernoulliReward_eq_prob_lastSuccessRangeEvent`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Probabilistic link between stopped reward expectation and last-success range events -/

section LastSuccessProbLink

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma measurable_of_isStoppingTime' {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) : Measurable τ := by
  have htop_meas : MeasurableSet {ω : Ω | τ ω = ⊤} := by
    have heq : {ω : Ω | τ ω = ⊤} = (⋃ n : ℕ, {ω : Ω | τ ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases τ ω with
      | top => simp
      | coe n =>
        simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
        exact ⟨n, le_rfl⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ n)).compl
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top => exact htop_meas
  | coe n =>
    change MeasurableSet (τ ⁻¹' {((n : ℕ) : WithTop ℕ)})
    cases n with
    | zero =>
      have heq : τ ⁻¹' {((0 : ℕ) : WithTop ℕ)} = {ω : Ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp [nonpos_iff_eq_zero]
      rw [heq]
      exact ℱ.le 0 _ (hτ 0)
    | succ k =>
      have heq : τ ⁻¹' {(Nat.cast (k + 1) : WithTop ℕ)} =
          {ω : Ω | τ ω ≤ (Nat.cast (k + 1) : WithTop ℕ)} \
            {ω : Ω | τ ω ≤ (Nat.cast k : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases τ ω with
        | top => exact iff_of_false (WithTop.top_ne_natCast (k + 1)) (by simp)
        | coe m =>
          change (Nat.cast m : WithTop ℕ) = (Nat.cast (k + 1) : WithTop ℕ) ↔
            (Nat.cast m : WithTop ℕ) ≤ (Nat.cast (k + 1) : WithTop ℕ) ∧
            ¬ (Nat.cast m : WithTop ℕ) ≤ (Nat.cast k : WithTop ℕ)
          simp only [Nat.cast_inj, Nat.cast_le]
          omega
      rw [heq]
      exact (ℱ.le (k + 1) _ (hτ (k + 1))).diff (ℱ.le k _ (hτ k))

private lemma hasSum_bernoulli_iff_fin_and_zero {X : ℕ → Ω → ℝ}
    (h01 : ∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1) {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (ω : Ω) :
    HasSum (fun j : ℕ ↦ X (r + j) ω) (d : ℝ) ↔
      ∃ N : ℕ, (∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)) ∧
        ∀ M : ℕ, N ≤ M → X (r + M) ω = 0 := by
  have hnn : ∀ j : ℕ, 0 ≤ X (r + j) ω := fun j ↦ by
    rcases h01 (r + j) (by omega) ω with h | h <;> simp [h]
  constructor
  · intro hs
    have ht : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, X (r + j) ω) atTop (𝓝 (d : ℝ)) :=
      hs.tendsto_sum_nat
    have hev := (tendsto_order.mp ht).1 ((d : ℝ) - 1 / 2) (by linarith)
    have hev2 := (tendsto_order.mp ht).2 ((d : ℝ) + 1 / 2) (by linarith)
    rw [Filter.eventually_atTop] at hev hev2
    obtain ⟨N₁, hN₁⟩ := hev
    obtain ⟨N₂, hN₂⟩ := hev2
    let N := max N₁ N₂
    have hsumN : ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ) := by
      have hnat : ∃ s : ℕ, ∑ j ∈ Finset.range N, X (r + j) ω = (s : ℝ) := by
        induction N with
        | zero => exact ⟨0, by simp⟩
        | succ K ih =>
          obtain ⟨s, hsK⟩ := ih
          rw [Finset.sum_range_succ, hsK]
          rcases h01 (r + K) (by omega) ω with h | h
          · exact ⟨s, by simp [h]⟩
          · exact ⟨s + 1, by push_cast; linarith⟩
      obtain ⟨s, hs_eq⟩ := hnat
      have hlo : (d : ℝ) - 1 / 2 < (s : ℝ) := hs_eq ▸ hN₁ N (le_max_left _ _)
      have hhi : (s : ℝ) < (d : ℝ) + 1 / 2 := hs_eq ▸ hN₂ N (le_max_right _ _)
      have hsd : s = d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
          linarith
        · have : (d : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hgt
          linarith
      rw [hs_eq, hsd]
    refine ⟨N, hsumN, fun M hNM ↦ ?_⟩
    have hle_d : ∑ j ∈ Finset.range (M + 1), X (r + j) ω ≤ (d : ℝ) :=
      sum_le_hasSum (Finset.range (M + 1)) (fun j _ ↦ hnn j) hs
    have hge_d : (d : ℝ) ≤ ∑ j ∈ Finset.range M, X (r + j) ω := by
      rw [← hsumN]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) (fun j _ _ ↦ hnn j)
    rw [Finset.sum_range_succ] at hle_d
    rcases h01 (r + M) (by omega) ω with h0 | h1
    · exact h0
    · linarith
  · rintro ⟨N, hsumN, hzero⟩
    refine (hasSum_iff_tendsto_nat_of_nonneg hnn _).mpr ?_
    rw [Metric.tendsto_atTop]
    refine fun ε hε ↦ ⟨N, fun M hNM ↦ ?_⟩
    have heq : ∑ j ∈ Finset.range M, X (r + j) ω = (d : ℝ) := by
      rw [← hsumN]
      symm
      refine Finset.sum_subset (Finset.range_mono hNM) fun j _ hjnot ↦ ?_
      rw [Finset.mem_range] at hjnot
      exact hzero j (by omega)
    rw [heq, dist_self]
    exact hε

private lemma hasSum_bernoulli_shift_iff {X : ℕ → Ω → ℝ} {ω : Ω} {k : ℕ} (hXk : X k ω = 1)
    {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) :
    (∃ c : ℕ, l ≤ c ∧ c ≤ m ∧ HasSum (fun j : ℕ ↦ X (k + j) ω) (c : ℝ)) ↔
      ∃ d : ℕ, l - 1 ≤ d ∧ d ≤ m - 1 ∧ HasSum (fun j : ℕ ↦ X (k + 1 + j) ω) (d : ℝ) := by
  constructor
  · rintro ⟨c, hlc, hcm, hc⟩
    have hc1 : 1 ≤ c := hl.trans hlc
    have hshift := (hasSum_nat_add_iff' 1).mpr hc
    rw [Finset.sum_range_one, add_zero, hXk] at hshift
    refine ⟨c - 1, by omega, by omega, ?_⟩
    have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    rw [hcast]
    refine hshift.congr fun s ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [show k + (j + 1) = k + 1 + j by omega]
  · rintro ⟨d, hld, hdm, hd⟩
    refine ⟨d + 1, by omega, by omega, ?_⟩
    have hshift : HasSum (fun n : ℕ ↦ X (k + (n + 1)) ω)
        (((d : ℝ) + X k ω) - ∑ i ∈ Finset.range 1, X (k + i) ω) := by
      rw [Finset.sum_range_one, add_zero, add_sub_cancel_right]
      refine hd.congr fun s ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [show k + 1 + j = k + (j + 1) by omega]
    have h0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ X (k + n) ω) 1).mp hshift
    rw [hXk, ← Nat.cast_one, ← Nat.cast_add] at h0
    exact h0

private lemma measurableSet_hasSum_bernoulli {X : ℕ → Ω → ℝ}
    (hmeas : ∀ k ≥ 1, Measurable (X k)) (h01 : ∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1)
    {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    MeasurableSet {ω | HasSum (fun j : ℕ ↦ X (r + j) ω) (d : ℝ)} := by
  have heq : {ω | HasSum (fun j : ℕ ↦ X (r + j) ω) (d : ℝ)} =
      ⋃ N : ℕ, ({ω | ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)} ∩
        ⋂ M : ℕ, {ω | N ≤ M → X (r + M) ω = 0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    exact hasSum_bernoulli_iff_fin_and_zero h01 hr d ω
  rw [heq]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.inter ?_ (MeasurableSet.iInter fun M ↦ ?_)
  · exact (Finset.measurable_sum _ fun j _ ↦ hmeas (r + j) (by omega)) (measurableSet_singleton _)
  · by_cases hNM : N ≤ M
    · simp only [hNM, forall_true_left]
      exact hmeas (r + M) (by omega) (measurableSet_singleton 0)
    · simp [hNM]

private lemma measurableSet_hasSum_bernoulli_tail_sigma {X : ℕ → Ω → ℝ}
    (h01 : ∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    MeasurableSet[⨆ (j : ℕ), MeasurableSpace.comap (X (k + 1 + j)) inferInstance]
      {ω | HasSum (fun j : ℕ ↦ X (k + 1 + j) ω) (d : ℝ)} := by
  let 𝒯 : MeasurableSpace Ω := ⨆ (j : ℕ), MeasurableSpace.comap (X (k + 1 + j)) inferInstance
  have hmeas_T : ∀ j : ℕ, Measurable[𝒯] (X (k + 1 + j)) := fun j ↦
    measurable_iff_comap_le.mpr
      (le_iSup (fun i : ℕ ↦ MeasurableSpace.comap (X (k + 1 + i)) inferInstance) j)
  have heq : {ω | HasSum (fun j : ℕ ↦ X (k + 1 + j) ω) (d : ℝ)} =
      ⋃ N : ℕ, ({ω | ∑ j ∈ Finset.range N, X (k + 1 + j) ω = (d : ℝ)} ∩
        ⋂ M : ℕ, {ω | N ≤ M → X (k + 1 + M) ω = 0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    exact hasSum_bernoulli_iff_fin_and_zero h01 (by omega : 1 ≤ k + 1) d ω
  rw [heq]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.inter ?_ (MeasurableSet.iInter fun M ↦ ?_)
  · have hsum_m : Measurable[𝒯] (fun ω ↦ ∑ j ∈ Finset.range N, X (k + 1 + j) ω) :=
      Finset.measurable_sum (m := 𝒯) (Finset.range N) fun j _ ↦ hmeas_T j
    exact hsum_m (measurableSet_singleton _)
  · by_cases hNM : N ≤ M
    · simp only [hNM, forall_true_left]
      exact hmeas_T M (measurableSet_singleton 0)
    · simp [hNM]

private lemma measureReal_fin_bernoulli_sum_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X)
    (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) {r : ℕ} (hr : 1 ≤ r) (N d : ℕ) :
    μ.real {ω | ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)} =
      finSuccessProb p d r (r + N - 1) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hemp : Finset.Icc r (r + 0 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [finSuccessProb_def, finTailZeroProb_def, finOddsEsymm_def, hemp]
      simp [probReal_univ]
    · have hd_ne : (0 : ℝ) ≠ (d : ℝ) := by exact_mod_cast (by omega : 0 ≠ d)
      have hemp_pow : (∅ : Finset ℕ).powersetCard d = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp; omega)
      rw [finSuccessProb_def, finOddsEsymm_def, hemp, hemp_pow]
      simp [hd_ne]
  have hrN : r ≤ r + N - 1 := by omega
  have hpart : {ω | ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)} =
      ⋃ S ∈ (Finset.range N).powersetCard d,
        ⋂ j ∈ Finset.range N, {ω | X (r + j) ω = if j ∈ S then 1 else 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_powersetCard, Set.mem_iInter]
    constructor
    · intro hsum
      let S := (Finset.range N).filter (fun j ↦ X (r + j) ω = 1)
      have hS_sub : S ⊆ Finset.range N := Finset.filter_subset _ _
      have hcard : S.card = d := by
        have hsum_eq : ∑ j ∈ Finset.range N, X (r + j) ω = (S.card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases hX.zero_or_one (by omega : 1 ≤ r + j) ω with h0 | h1
          · simp [h0]
          · simp [h1]
        exact_mod_cast hsum_eq.symm.trans hsum
      refine ⟨S, ⟨hS_sub, hcard⟩, fun j hj ↦ ?_⟩
      by_cases hjS : j ∈ S
      · simp only [hjS, ite_true]
        exact (Finset.mem_filter.mp hjS).2
      · simp only [hjS, ite_false]
        rcases hX.zero_or_one (by omega : 1 ≤ r + j) ω with h0 | h1
        · exact h0
        · exfalso
          exact hjS (Finset.mem_filter.mpr ⟨hj, h1⟩)
    · rintro ⟨S, ⟨hS_sub, hcard⟩, hall⟩
      have hsum_eq : ∑ j ∈ Finset.range N, X (r + j) ω = (S.card : ℝ) := by
        have h1 : ∑ j ∈ Finset.range N, X (r + j) ω =
            ∑ j ∈ Finset.range N, (if j ∈ S then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j hj ↦ hall j hj
        rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
      rw [hsum_eq, hcard]
  have hdisj : ((Finset.range N).powersetCard d : Set (Finset ℕ)).PairwiseDisjoint
      (fun S ↦ ⋂ j ∈ Finset.range N, {ω | X (r + j) ω = if j ∈ S then 1 else 0}) := by
    intro S₁ hS₁ S₂ hS₂ hne
    have hS₁_sub : S₁ ⊆ Finset.range N := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)).1
    have hS₂_sub : S₂ ⊆ Finset.range N := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)).1
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1 h2
    apply hne
    ext j
    constructor
    · intro hj1
      by_contra hj2
      have e1 := h1 j (hS₁_sub hj1)
      have e2 := h2 j (hS₁_sub hj1)
      simp only [hj1, hj2, ite_true, ite_false] at e1 e2
      linarith
    · intro hj2
      by_contra hj1
      have e1 := h1 j (hS₂_sub hj2)
      have e2 := h2 j (hS₂_sub hj2)
      simp only [hj1, hj2, ite_true, ite_false] at e1 e2
      linarith
  rw [hpart, measureReal_biUnion_finset hdisj (fun S _ ↦ MeasurableSet.biInter
    (Set.to_countable _) fun j _ ↦ hX.measurable (by omega) (measurableSet_singleton _))]
  have hcyl : ∀ S ∈ (Finset.range N).powersetCard d,
      μ.real (⋂ j ∈ Finset.range N, {ω | X (r + j) ω = if j ∈ S then 1 else 0}) =
        finTailZeroProb p r (r + N - 1) * ∏ j ∈ S, oddsRatio p (r + j) := by
    intro S hS
    have hS_sub : S ⊆ Finset.range N := (Finset.mem_powersetCard.mp hS).1
    let idx := (Finset.range N).image (fun j ↦ r - 1 + j)
    have hind := hX.iIndepFun.measure_inter_preimage_eq_mul idx
      (sets := fun i ↦ {x : ℝ | x = if i - (r - 1) ∈ S then 1 else 0})
      (fun i _ ↦ measurableSet_singleton _)
    have hinter_eq : (⋂ i ∈ idx, X (i + 1) ⁻¹' {x : ℝ | x = if i - (r - 1) ∈ S then 1 else 0}) =
        ⋂ j ∈ Finset.range N, {ω | X (r + j) ω = if j ∈ S then 1 else 0} := by
      ext ω
      simp only [idx, Finset.mem_image, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h j hj
        have h' := h (r - 1 + j) ⟨j, hj, rfl⟩
        have h1 : r - 1 + j + 1 = r + j := by omega
        have h2 : r - 1 + j - (r - 1) = j := by omega
        rwa [h1, h2] at h'
      · rintro h i ⟨j, hj, rfl⟩
        have h1 : r - 1 + j + 1 = r + j := by omega
        have h2 : r - 1 + j - (r - 1) = j := by omega
        rw [h1, h2]
        exact h j hj
    rw [← hinter_eq, measureReal_def, hind, ENNReal.toReal_prod,
      Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    have hfactor : ∀ j ∈ Finset.range N,
        (μ (X (r - 1 + j + 1) ⁻¹'
          {x : ℝ | x = if r - 1 + j - (r - 1) ∈ S then 1 else 0})).toReal =
          (1 - p (r + j)) * (if j ∈ S then oddsRatio p (r + j) else 1) := by
      intro j _
      rw [← measureReal_def]
      have h1 : r - 1 + j + 1 = r + j := by omega
      have h2 : r - 1 + j - (r - 1) = j := by omega
      rw [h1, h2]
      by_cases hjS : j ∈ S
      · simp only [hjS, ite_true]
        have hpre : (X (r + j) ⁻¹' {x : ℝ | x = 1}) = {ω | X (r + j) ω = 1} := rfl
        rw [hpre, hX.prob_eq_one (by omega), mul_comm,
          oddsRatio_mul_one_sub (hp (r + j) (by omega)).2]
      · simp only [hjS, ite_false, mul_one]
        have hcompl : (X (r + j) ⁻¹' {x : ℝ | x = 0}) = {ω | X (r + j) ω = 1}ᶜ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff]
          rcases hX.zero_or_one (by omega : 1 ≤ r + j) ω with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hcompl, measureReal_def,
          measure_compl (s := {ω | X (r + j) ω = 1})
            (hX.measurable (by omega) (measurableSet_singleton 1)) (measure_ne_top μ _),
          measure_univ,
          ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
            ENNReal.one_ne_top,
          ENNReal.toReal_one, ← measureReal_def, hX.prob_eq_one (by omega)]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    · rw [finTailZeroProb_def]
      have himg : Finset.Icc r (r + N - 1) = (Finset.range N).image (fun j ↦ r + j) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨x - r, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    · rw [← Finset.prod_sdiff hS_sub]
      have h1 : ∏ j ∈ Finset.range N \ S, (if j ∈ S then oddsRatio p (r + j) else 1) = 1 :=
        Finset.prod_eq_one fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hj).2
      have h2 : ∏ j ∈ S, (if j ∈ S then oddsRatio p (r + j) else 1) =
          ∏ j ∈ S, oddsRatio p (r + j) :=
        Finset.prod_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
      rw [h1, h2, one_mul]
  rw [Finset.sum_congr rfl hcyl, ← Finset.mul_sum, finSuccessProb_def, finOddsEsymm_def]
  congr 1
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ r + j, fun _ _ h ↦ by dsimp only at h; omega⟩
  have himg : Finset.Icc r (r + N - 1) = (Finset.range N).map emb := by
    ext x
    rw [Finset.mem_Icc, Finset.mem_map]
    simp only [Finset.mem_range]
    change (r ≤ x ∧ x ≤ r + N - 1) ↔ ∃ j < N, r + j = x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - r, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [himg, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change ∏ j ∈ S, oddsRatio p (r + j) = ∏ j ∈ Finset.map emb S, oddsRatio p j
  rw [Finset.prod_map]
  rfl

private lemma measureReal_all_zero_from_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X)
    (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) (hsum : Summable (fun j : ℕ ↦ p (j + 1)))
    {s : ℕ} (hs : 1 ≤ s) :
    μ.real (⋂ M : ℕ, {ω | X (s + M) ω = 0}) = tailZeroProb p s := by
  have hanti : Antitone (fun K : ℕ ↦ ⋂ M ∈ Finset.range K, {ω | X (s + M) ω = 0}) := by
    intro a b hab
    exact Set.biInter_subset_biInter_left (Finset.range_mono hab)
  have hinter : (⋂ K : ℕ, ⋂ M ∈ Finset.range K, {ω | X (s + M) ω = 0}) =
      ⋂ M : ℕ, {ω | X (s + M) ω = 0} := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_range]
    exact ⟨fun h M ↦ h (M + 1) M (Nat.lt_succ_self M), fun h K M _ ↦ h M⟩
  have ht1 : Tendsto (fun K : ℕ ↦ μ.real (⋂ M ∈ Finset.range K, {ω | X (s + M) ω = 0}))
      atTop (𝓝 (μ.real (⋂ M : ℕ, {ω | X (s + M) ω = 0}))) := by
    rw [← hinter]
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun K ↦ (MeasurableSet.biInter (Set.to_countable _) fun M _ ↦
        hX.measurable (by omega) (measurableSet_singleton 0)).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  have hfin : ∀ K : ℕ, μ.real (⋂ M ∈ Finset.range K, {ω | X (s + M) ω = 0}) =
      ∏ M ∈ Finset.range K, (1 - p (s + M)) := by
    intro K
    let idx := (Finset.range K).image (fun M ↦ s - 1 + M)
    have hind := hX.iIndepFun.measure_inter_preimage_eq_mul idx
      (sets := fun _ ↦ {x : ℝ | x = 0}) (fun _ _ ↦ measurableSet_singleton 0)
    have heq : (⋂ i ∈ idx, X (i + 1) ⁻¹' {x : ℝ | x = 0}) =
        ⋂ M ∈ Finset.range K, {ω | X (s + M) ω = 0} := by
      ext ω
      simp only [idx, Finset.mem_image, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h M hM
        have h' := h (s - 1 + M) ⟨M, hM, rfl⟩
        have h1 : s - 1 + M + 1 = s + M := by omega
        rwa [h1] at h'
      · rintro h i ⟨M, hM, rfl⟩
        have h1 : s - 1 + M + 1 = s + M := by omega
        rw [h1]
        exact h M hM
    rw [← heq, measureReal_def, hind, ENNReal.toReal_prod,
      Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    refine Finset.prod_congr rfl fun M _ ↦ ?_
    rw [← measureReal_def]
    have h1 : s - 1 + M + 1 = s + M := by omega
    rw [h1]
    have hcompl : (X (s + M) ⁻¹' {x : ℝ | x = 0}) = {ω | X (s + M) ω = 1}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases hX.zero_or_one (by omega : 1 ≤ s + M) ω with h0 | h1'
      · simp [h0]
      · simp [h1']
    rw [hcompl, measureReal_def,
      measure_compl (s := {ω | X (s + M) ω = 1})
        (hX.measurable (by omega) (measurableSet_singleton 1)) (measure_ne_top μ _),
      measure_univ,
      ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        ENNReal.one_ne_top,
      ENNReal.toReal_one, ← measureReal_def, hX.prob_eq_one (by omega)]
  have ht2 : Tendsto (fun K : ℕ ↦ ∏ M ∈ Finset.range K, (1 - p (s + M))) atTop
      (𝓝 (tailZeroProb p s)) := by
    rw [tailZeroProb_def]
    exact (multipliable_and_pos_tailZeroProb hp hsum hs).1.hasProd.tendsto_prod_nat
  simp_rw [hfin] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma measureReal_hasSum_bernoulli_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X)
    (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) (hsum : Summable (fun j : ℕ ↦ p (j + 1)))
    {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    μ.real {ω | HasSum (fun j : ℕ ↦ X (r + j) ω) (d : ℝ)} = infSuccessProb p d r := by
  let F : ℕ → Set Ω := fun N ↦
    {ω | ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)} ∩ ⋂ M : ℕ, {ω | X (r + N + M) ω = 0}
  have hmono : Monotone F := by
    intro a b hab ω hω
    refine ⟨?_, Set.mem_iInter.mpr fun M ↦ ?_⟩
    · change ∑ j ∈ Finset.range b, X (r + j) ω = (d : ℝ)
      rw [← hω.1]
      symm
      refine Finset.sum_subset (Finset.range_mono hab) fun j _ hjnot ↦ ?_
      rw [Finset.mem_range] at hjnot
      have h0 := Set.mem_iInter.mp hω.2 (j - a)
      have hidx : r + a + (j - a) = r + j := by omega
      rwa [hidx] at h0
    · have h0 := Set.mem_iInter.mp hω.2 (b - a + M)
      have hidx : r + a + (b - a + M) = r + b + M := by omega
      rwa [hidx] at h0
  have hunion : (⋃ N : ℕ, F N) = {ω | HasSum (fun j : ℕ ↦ X (r + j) ω) (d : ℝ)} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, F]
    rw [hasSum_bernoulli_iff_fin_and_zero (fun k hk ↦ hX.zero_or_one hk) hr d ω]
    constructor
    · rintro ⟨N, h1, h2⟩
      refine ⟨N, h1, fun M hNM ↦ ?_⟩
      have h' := h2 (M - N)
      have hidx : r + N + (M - N) = r + M := by omega
      rwa [hidx] at h'
    · rintro ⟨N, h1, h2⟩
      refine ⟨N, h1, fun M ↦ ?_⟩
      have hidx : r + N + M = r + (N + M) := by omega
      rw [hidx]
      exact h2 (N + M) (by omega)
  have ht1 : Tendsto (fun N : ℕ ↦ μ.real (F N)) atTop
      (𝓝 (μ.real {ω | HasSum (fun j : ℕ ↦ X (r + j) ω) (d : ℝ)})) := by
    rw [← hunion]
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  have hF_prob : ∀ N : ℕ, μ.real (F N) =
      tailZeroProb p r * finOddsEsymm p d r (r + N - 1) := by
    intro N
    let 𝒜 : MeasurableSpace Ω :=
      ⨆ (j ∈ Finset.range N), MeasurableSpace.comap (X (r + j)) inferInstance
    let ℬ : MeasurableSpace Ω :=
      ⨆ (M : ℕ), MeasurableSpace.comap (X (r + N + M)) inferInstance
    have hindep : Indep 𝒜 ℬ μ := by
      have heqA : 𝒜 = ⨆ i ∈ ((Finset.range N).image (fun j ↦ r - 1 + j) : Set ℕ),
          MeasurableSpace.comap (X (i + 1)) inferInstance := by
        dsimp [𝒜]
        apply le_antisymm
        · refine iSup₂_le fun j hj ↦ ?_
          have hmem : r - 1 + j ∈ ((Finset.range N).image (fun j ↦ r - 1 + j) : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj)
          have hidx : r - 1 + j + 1 = r + j := by omega
          rw [← hidx]
          exact le_iSup₂ (f := fun i (_ : i ∈ _) ↦
            MeasurableSpace.comap (X (i + 1)) inferInstance) (r - 1 + j) hmem
        · refine iSup₂_le fun i hi ↦ ?_
          rw [Finset.mem_coe, Finset.mem_image] at hi
          rcases hi with ⟨j, hj, rfl⟩
          have hidx : r - 1 + j + 1 = r + j := by omega
          rw [hidx]
          exact le_iSup₂ (f := fun j (_ : j ∈ Finset.range N) ↦
            MeasurableSpace.comap (X (r + j)) inferInstance) j hj
      have heqB : ℬ = ⨆ i ∈ Set.range (fun M : ℕ ↦ r - 1 + N + M),
          MeasurableSpace.comap (X (i + 1)) inferInstance := by
        dsimp [ℬ]
        rw [iSup_range]
        refine iSup_congr fun M ↦ ?_
        have hidx : r - 1 + N + M + 1 = r + N + M := by omega
        rw [hidx]
      rw [heqA, heqB]
      refine indep_iSup_of_disjoint (fun i ↦ (hX.measurable (by omega)).comap_le)
        hX.iIndepFun ?_
      rw [Set.disjoint_left]
      rintro i hi1 hi2
      rw [Finset.mem_coe, Finset.mem_image] at hi1
      rcases hi1 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rcases hi2 with ⟨M, hM⟩
      dsimp only at hM
      omega
    have hm1 : MeasurableSet[𝒜] {ω | ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)} := by
      have hm_j : ∀ j ∈ Finset.range N, Measurable[𝒜] (X (r + j)) := fun j hj ↦
        measurable_iff_comap_le.mpr (le_iSup₂ (f := fun j (_ : j ∈ Finset.range N) ↦
          MeasurableSpace.comap (X (r + j)) inferInstance) j hj)
      have hsum_m : Measurable[𝒜] (fun ω ↦ ∑ j ∈ Finset.range N, X (r + j) ω) :=
        Finset.measurable_sum (m := 𝒜) (Finset.range N) hm_j
      exact hsum_m (measurableSet_singleton _)
    have hm2 : MeasurableSet[ℬ] (⋂ M : ℕ, {ω | X (r + N + M) ω = 0}) :=
      MeasurableSet.iInter fun M ↦
        (measurable_iff_comap_le.mpr
          (le_iSup (fun i : ℕ ↦ MeasurableSpace.comap (X (r + N + i)) inferInstance) M))
          (measurableSet_singleton 0)
    have hindep_mul : μ ({ω | ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)} ∩
        ⋂ M : ℕ, {ω | X (r + N + M) ω = 0}) =
        μ {ω | ∑ j ∈ Finset.range N, X (r + j) ω = (d : ℝ)} *
          μ (⋂ M : ℕ, {ω | X (r + N + M) ω = 0}) := by
      have h_ae := hindep _ _ hm1 hm2
      simpa using h_ae
    rw [measureReal_def, hindep_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def,
      measureReal_fin_bernoulli_sum_eq hX hp hr N d,
      measureReal_all_zero_from_eq hX hp hsum (by omega : 1 ≤ r + N),
      finSuccessProb_def]
    by_cases hN0 : N = 0
    · subst hN0
      have hemp : Finset.Icc r (r + 0 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [finTailZeroProb_def, hemp]
      simp
      ring
    · clear 𝒜 ℬ hindep hm1 hm2 hindep_mul
      have hprod_eq : finTailZeroProb p r (r + N - 1) * tailZeroProb p (r + N) =
          tailZeroProb p r := by
        induction N, (by omega : 1 ≤ N) using Nat.le_induction with
        | base =>
          have hidx : r + 1 - 1 = r := by omega
          rw [hidx, finTailZeroProb_def, Finset.Icc_self, Finset.prod_singleton,
            ← tailZeroProb_eq_one_sub_mul hp hsum hr]
        | succ K hK ih =>
          have h1 : r + (K + 1) - 1 = r + K := by omega
          have h2 : r + K - 1 + 1 = r + K := by omega
          have hins : Finset.Icc r (r + K) = insert (r + K) (Finset.Icc r (r + K - 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [h1, finTailZeroProb_def, hins,
            Finset.prod_insert (by simp; omega), mul_assoc,
            show r + (K + 1) = r + K + 1 by omega, mul_left_comm,
            ← tailZeroProb_eq_one_sub_mul hp hsum (by omega : 1 ≤ r + K),
            ← finTailZeroProb_def]
          exact ih (by omega)
      calc
        finTailZeroProb p r (r + N - 1) * finOddsEsymm p d r (r + N - 1) * tailZeroProb p (r + N)
          = (finTailZeroProb p r (r + N - 1) * tailZeroProb p (r + N)) *
              finOddsEsymm p d r (r + N - 1) := by ring
        _ = tailZeroProb p r * finOddsEsymm p d r (r + N - 1) := by rw [hprod_eq]
  have ht2 : Tendsto (fun N : ℕ ↦ tailZeroProb p r * finOddsEsymm p d r (r + N - 1)) atTop
      (𝓝 (infSuccessProb p d r)) := by
    rw [infSuccessProb_def]
    have hshift : Tendsto (fun N : ℕ ↦ finOddsEsymm p d r (N + r)) atTop
        (𝓝 (infOddsEsymm p d r)) :=
      (tendsto_finOddsEsymm hp hsum d hr).comp (tendsto_add_atTop_nat r)
    have hcomp : Tendsto (fun N : ℕ ↦ finOddsEsymm p d r (N - 1 + r)) atTop
        (𝓝 (infOddsEsymm p d r)) :=
      hshift.comp (tendsto_sub_atTop_nat 1)
    refine tendsto_const_nhds.mul (hcomp.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    congr 1
    omega
  simp_rw [hF_prob] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Expected stopped Bernoulli reward expanded by hitting times: for any nonnegative bounded
payoff sequence $f$ and infinite-horizon admissible stopping rule $\tau$,
$\mathbb{E}[Y_\tau] = \sum_{k=0}^{\infty} \mathbb{P}[\tau = k + 1,\, X_{k+1} = 1] f(k + 1)$. -/
theorem integral_stoppedBernoulliReward_eq_tsum_hit {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    {M : ℝ} (hf_bdd : ∀ k ≥ 1, |f k| ≤ M)
    {τ : Ω → WithTop ℕ}
    (hτ : IsInfiniteAdmissibleStoppingTime
      (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)) τ) :
    ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0) τ ω ∂μ =
      ∑' k : ℕ, μ.real {ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ) ∧ X (k + 1) ω = 1} * f (k + 1) := by
  let Y := bernoulliReward X f 0
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 1 le_rfl)
  have hτ_adm := isInfiniteAdmissibleStoppingTime_iff.mp hτ
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime' hτ_adm.1
  let A : ℕ → Set Ω := fun k ↦ {ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ) ∧ X (k + 1) ω = 1}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (hτ_meas (measurableSet_singleton _)).inter
      (hX.measurable (by omega) (measurableSet_singleton 1))
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    have heq : ((i + 1 : ℕ) : WithTop ℕ) = ((j + 1 : ℕ) : WithTop ℕ) := hi.1.symm.trans hj.1
    exact hij (by have := Nat.cast_injective heq; omega)
  have hpoint_hasSum : ∀ ω : Ω,
      HasSum (fun k : ℕ ↦ (A k).indicator (fun _ ↦ f (k + 1)) ω)
        (stoppedBernoulliReward Y τ ω) := by
    intro ω
    rw [stoppedBernoulliReward_apply]
    cases h : τ ω with
    | top =>
      dsimp only [Y]
      rw [bernoulliReward_def]
      dsimp only
      have hz : ∀ k : ℕ, (A k).indicator (fun _ ↦ f (k + 1)) ω = 0 := fun k ↦
        Set.indicator_of_notMem (fun hm ↦ WithTop.top_ne_natCast (k + 1) (h ▸ hm.1)) _
      simp_rw [hz]
      exact hasSum_zero
    | coe r =>
      have hr1 : 1 ≤ r := WithTop.coe_le_coe.mp (h ▸ hτ_adm.2 ω)
      obtain ⟨k₀, rfl⟩ : ∃ k₀, r = k₀ + 1 := ⟨r - 1, by omega⟩
      dsimp only [Y]
      rw [bernoulliReward_def]
      dsimp only
      rcases hX.zero_or_one (by omega : 1 ≤ k₀ + 1) ω with h0 | h1
      · rw [h0, zero_mul]
        have hz : ∀ k : ℕ, (A k).indicator (fun _ ↦ f (k + 1)) ω = 0 := fun k ↦ by
          refine Set.indicator_of_notMem (fun hm ↦ ?_) _
          have heq_c : ((k₀ + 1 : ℕ) : WithTop ℕ) = ((k + 1 : ℕ) : WithTop ℕ) := h.symm.trans hm.1
          have hk_eq : k = k₀ := by
            have := Nat.cast_injective heq_c
            omega
          subst hk_eq
          linarith [hm.2]
        simp_rw [hz]
        exact hasSum_zero
      · rw [h1, one_mul]
        have hsingle : ∀ k : ℕ, (A k).indicator (fun _ ↦ f (k + 1)) ω =
            if k = k₀ then f (k₀ + 1) else 0 := by
          intro k
          by_cases hk : k = k₀
          · subst hk
            rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
            exact Set.indicator_of_mem (⟨h, h1⟩ : ω ∈ A k) _
          · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hk]
            refine Set.indicator_of_notMem (fun hm ↦ hk ?_) _
            have heq_c : ((k₀ + 1 : ℕ) : WithTop ℕ) = ((k + 1 : ℕ) : WithTop ℕ) := h.symm.trans hm.1
            have := Nat.cast_injective heq_c
            omega
        simp_rw [hsingle]
        exact hasSum_ite_eq k₀ (f (k₀ + 1))
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, (A k).indicator (fun _ ↦ f (k + 1)) ω
  have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) μ := fun N ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
      (stronglyMeasurable_const.indicator (hA_meas k)).aestronglyMeasurable
  have hS_bound : ∀ N : ℕ, ∀ᵐ ω ∂μ, ‖S N ω‖ ≤ M := by
    intro N
    refine ae_of_all μ fun ω ↦ ?_
    dsimp only [S]
    rw [Real.norm_eq_abs]
    have hnn : ∀ k ∈ Finset.range N, 0 ≤ (A k).indicator (fun _ ↦ f (k + 1)) ω := fun k _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hf_nn (k + 1) (by omega)) ω
    rw [abs_of_nonneg (Finset.sum_nonneg hnn)]
    by_cases hex : ∃ k ∈ Finset.range N, ω ∈ A k
    · obtain ⟨k₀, hk₀, hωk₀⟩ := hex
      have hsingle : ∑ k ∈ Finset.range N, (A k).indicator (fun _ ↦ f (k + 1)) ω =
          f (k₀ + 1) := by
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hωk₀ _
        · intro k _ hkne
          refine Set.indicator_of_notMem (fun hωk ↦ hkne ?_) _
          by_contra hne
          exact Set.disjoint_left.mp (hA_disj hne) hωk hωk₀
        · intro hnot
          exact absurd hk₀ hnot
      rw [hsingle]
      exact (le_abs_self _).trans (hf_bdd (k₀ + 1) (by omega))
    · push Not at hex
      have hzero : ∑ k ∈ Finset.range N, (A k).indicator (fun _ ↦ f (k + 1)) ω = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _
      rw [hzero]
      exact hM
  have ht1 : Tendsto (fun N : ℕ ↦ ∫ ω, S N ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedBernoulliReward Y τ ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) hS_meas (integrable_const M) hS_bound
      (ae_of_all μ fun ω ↦ (hpoint_hasSum ω).tendsto_sum_nat)
  have hS_int : ∀ N : ℕ, ∫ ω, S N ω ∂μ = ∑ k ∈ Finset.range N, μ.real (A k) * f (k + 1) := by
    intro N
    induction N with
    | zero =>
      have h0 : S 0 = fun _ ↦ (0 : ℝ) := by
        ext ω
        simp [S]
      rw [h0, integral_zero, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      have hstep : S (n + 1) = fun ω ↦ S n ω + (A n).indicator (fun _ ↦ f (n + 1)) ω := by
        ext ω
        dsimp only [S]
        rw [Finset.sum_range_succ]
      have hint_n : Integrable (S n) μ :=
        Integrable.mono' (integrable_const M) (hS_meas n) (hS_bound n)
      have hint_next : Integrable ((A n).indicator (fun _ ↦ f (n + 1))) μ :=
        (integrable_const (f (n + 1))).indicator (hA_meas n)
      rw [hstep, integral_add hint_n hint_next, ih, Finset.sum_range_succ,
        integral_indicator_const _ (hA_meas n), smul_eq_mul]
  have hhas_real : HasSum (fun k : ℕ ↦ μ.real (A k) * f (k + 1))
      (∫ ω, stoppedBernoulliReward Y τ ω ∂μ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ mul_nonneg measureReal_nonneg (hf_nn (k + 1) (by omega)))]
    simpa only [hS_int] using ht1
  exact hhas_real.tsum_eq.symm

/-- **Exact probabilistic link**: for $1 \le \ell \le m$ and any infinite-horizon admissible
stopping rule $\tau$, the expected stopped reward with $f_k = u_{m-1}(k + 1; \ell - 1)$ equals
$\mathbb{P}[\ell \le \sum_{j \ge \tau} X_j \le m]$. -/
theorem integral_bernoulliReward_eq_prob_lastSuccessRangeEvent {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1)
    (hsum : Summable (fun j : ℕ ↦ p (j + 1))) {l m : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    {τ : Ω → WithTop ℕ}
    (hτ : IsInfiniteAdmissibleStoppingTime
      (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)) τ) :
    let f : ℕ → ℝ := fun k ↦ infRangeSuccessProb p (m - 1) (k + 1) (l - 1)
    ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0) τ ω ∂μ =
      μ.real (lastSuccessRangeEvent X τ l m) := by
  intro f
  let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
  have hτ_adm := isInfiniteAdmissibleStoppingTime_iff.mp hτ
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime' hτ_adm.1
  have hf_nn : ∀ k ≥ 1, 0 ≤ f k := fun k hk ↦
    infRangeSuccessProb_nonneg hp hsum (m - 1) (by omega) (l - 1)
  have hf_bdd : ∀ k ≥ 1, |f k| ≤ (m : ℝ) := by
    intro k hk
    dsimp [f]
    rw [abs_of_nonneg (infRangeSuccessProb_nonneg hp hsum (m - 1) (by omega) (l - 1)),
      infRangeSuccessProb_def]
    calc
      ∑ j ∈ Finset.Icc (l - 1) (m - 1), infSuccessProb p j (k + 1)
        ≤ ∑ _ ∈ Finset.Icc (l - 1) (m - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ infSuccessProb_le_one hp hsum j (by omega)
      _ = ((Finset.Icc (l - 1) (m - 1)).card : ℝ) := by simp
      _ ≤ (m : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (l - 1) (m - 1)).card ≤ m)
  rw [integral_stoppedBernoulliReward_eq_tsum_hit hX hf_nn hf_bdd hτ]
  let E : ℕ → Set Ω := fun k ↦
    {ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ) ∧ X (k + 1) ω = 1 ∧
      ∃ c : ℕ, l ≤ c ∧ c ≤ m ∧ HasSum (fun j : ℕ ↦ X (k + 1 + j) ω) (c : ℝ)}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := by
    intro k
    have hm1 : MeasurableSet {ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ)} :=
      hτ_meas (measurableSet_singleton _)
    have hm2 : MeasurableSet {ω | X (k + 1) ω = 1} :=
      hX.measurable (by omega) (measurableSet_singleton 1)
    have hm3 : MeasurableSet
        {ω | ∃ c : ℕ, l ≤ c ∧ c ≤ m ∧ HasSum (fun j : ℕ ↦ X (k + 1 + j) ω) (c : ℝ)} := by
      have heq : {ω | ∃ c : ℕ, l ≤ c ∧ c ≤ m ∧ HasSum (fun j : ℕ ↦ X (k + 1 + j) ω) (c : ℝ)} =
          ⋃ c ∈ Finset.Icc l m, {ω | HasSum (fun j : ℕ ↦ X (k + 1 + j) ω) (c : ℝ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_Icc]
        exact ⟨fun ⟨c, h1, h2, h3⟩ ↦ ⟨c, ⟨h1, h2⟩, h3⟩,
          fun ⟨c, ⟨h1, h2⟩, h3⟩ ↦ ⟨c, h1, h2, h3⟩⟩
      rw [heq]
      exact MeasurableSet.biUnion (Set.to_countable _) fun c _ ↦
        measurableSet_hasSum_bernoulli (fun j hj ↦ hX.measurable hj)
          (fun j hj ω ↦ hX.zero_or_one hj ω) (by omega : 1 ≤ k + 1) c
    exact hm1.inter (hm2.inter hm3)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    have heq : ((i + 1 : ℕ) : WithTop ℕ) = ((j + 1 : ℕ) : WithTop ℕ) := hi.1.symm.trans hj.1
    exact hij (by have := Nat.cast_injective heq; omega)
  have hE_union : (⋃ k : ℕ, E k) = lastSuccessRangeEvent X τ l m := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, lastSuccessRangeEvent_def, E]
    constructor
    · rintro ⟨k, hk1, hk2, hk3⟩
      exact ⟨k + 1, by omega, hk1, hk2, hk3⟩
    · rintro ⟨r, hr1, hr2, hr3, hr4⟩
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact ⟨k, hr2, hr3, hr4⟩
  have hE_prob : ∀ k : ℕ,
      μ.real (E k) =
        μ.real {ω | τ ω = ((k + 1 : ℕ) : WithTop ℕ) ∧ X (k + 1) ω = 1} * f (k + 1) := by
    intro k
    let r := k + 1
    let A := {ω | τ ω = (r : WithTop ℕ) ∧ X r ω = 1}
    let B := ⋃ d ∈ Finset.Icc (l - 1) (m - 1),
      {ω | HasSum (fun j : ℕ ↦ X (r + 1 + j) ω) (d : ℝ)}
    have hE_eq : E k = A ∩ B := by
      ext ω
      simp only [E, A, B, r, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion₂, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨d, hld, hdm, hd⟩ := (hasSum_bernoulli_shift_iff h2 hl hlm).mp h3
        exact ⟨⟨h1, h2⟩, d, ⟨hld, hdm⟩, hd⟩
      · rintro ⟨⟨h1, h2⟩, d, ⟨hld, hdm⟩, hd⟩
        exact ⟨h1, h2, (hasSum_bernoulli_shift_iff h2 hl hlm).mpr ⟨d, hld, hdm, hd⟩⟩
    let 𝒯 : MeasurableSpace Ω := ⨆ (j : ℕ), MeasurableSpace.comap (X (r + 1 + j)) inferInstance
    have hindep : Indep (ℱ r) 𝒯 μ := by
      have heqF : ℱ r = ⨆ i ∈ (Finset.range r : Set ℕ),
          MeasurableSpace.comap (X (i + 1)) inferInstance := by
        dsimp only [ℱ]
        rw [bernoulliFiltration_apply]
        apply le_antisymm
        · refine iSup₂_le fun j hj ↦ ?_
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          exact le_iSup₂ (f := fun i (_ : i ∈ (Finset.range r : Set ℕ)) ↦
            MeasurableSpace.comap (X (i + 1)) inferInstance)
            i (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        · refine iSup₂_le fun i hi ↦ ?_
          rw [Finset.mem_coe, Finset.mem_range] at hi
          exact le_iSup₂ (f := fun j (_ : 1 ≤ j ∧ j ≤ r) ↦
            MeasurableSpace.comap (X j) inferInstance) (i + 1) ⟨by omega, by omega⟩
      have heqT : 𝒯 = ⨆ i ∈ Set.range (fun j : ℕ ↦ r + j),
          MeasurableSpace.comap (X (i + 1)) inferInstance := by
        dsimp [𝒯]
        rw [iSup_range]
        refine iSup_congr fun j ↦ ?_
        have hidx : r + j + 1 = r + 1 + j := by omega
        rw [hidx]
      rw [heqF, heqT]
      refine indep_iSup_of_disjoint (fun i ↦ (hX.measurable (by omega)).comap_le)
        hX.iIndepFun ?_
      rw [Set.disjoint_left]
      rintro i hi1 hi2
      rw [Finset.mem_coe, Finset.mem_range] at hi1
      rcases hi2 with ⟨j, hj⟩
      dsimp only at hj
      omega
    have hmA : MeasurableSet[ℱ r] A := by
      have hτr : MeasurableSet[ℱ r] {ω | τ ω = (r : WithTop ℕ)} := by
        have heq : {ω | τ ω = (r : WithTop ℕ)} =
            {ω | τ ω ≤ (r : WithTop ℕ)} \ {ω | τ ω ≤ ((r - 1 : ℕ) : WithTop ℕ)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
          cases τ ω with
          | top => simp
          | coe n =>
            change (n : WithTop ℕ) = (r : WithTop ℕ) ↔
              (n : WithTop ℕ) ≤ (r : WithTop ℕ) ∧
              ¬ (n : WithTop ℕ) ≤ ((r - 1 : ℕ) : WithTop ℕ)
            simp only [Nat.cast_inj, Nat.cast_le]
            omega
        rw [heq]
        exact (hτ_adm.1 r).diff (ℱ.mono (by omega : r - 1 ≤ r) _ (hτ_adm.1 (r - 1)))
      have hXr : MeasurableSet[ℱ r] {ω | X r ω = 1} := by
        have hmeas_r : Measurable[ℱ r] (X r) := by
          rw [bernoulliFiltration_apply]
          exact measurable_iff_comap_le.mpr (le_iSup₂ (f := fun j (_ : 1 ≤ j ∧ j ≤ r) ↦
            MeasurableSpace.comap (X j) inferInstance) r ⟨by omega, le_rfl⟩)
        exact hmeas_r (measurableSet_singleton 1)
      exact hτr.inter hXr
    have hmB : MeasurableSet[𝒯] B :=
      MeasurableSet.biUnion (Set.to_countable _) fun d _ ↦
        measurableSet_hasSum_bernoulli_tail_sigma (fun j hj ω' ↦ hX.zero_or_one hj ω')
          (by omega : 1 ≤ r) d
    have hB_disj : ((Finset.Icc (l - 1) (m - 1)) : Set ℕ).PairwiseDisjoint
        (fun d ↦ {ω | HasSum (fun j : ℕ ↦ X (r + 1 + j) ω) (d : ℝ)}) := by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have heq : (d₁ : ℝ) = (d₂ : ℝ) := h1.unique h2
      exact hne (Nat.cast_injective heq)
    have hB_prob : μ.real B = f r := by
      dsimp [B, f]
      rw [measureReal_biUnion_finset hB_disj (fun d _ ↦
        measurableSet_hasSum_bernoulli (fun j hj ↦ hX.measurable hj)
          (fun j hj ω ↦ hX.zero_or_one hj ω) (by omega : 1 ≤ r + 1) d),
        infRangeSuccessProb_def]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      exact measureReal_hasSum_bernoulli_eq hX hp hsum (by omega : 1 ≤ r + 1) d
    have hindep_mul : μ (A ∩ B) = μ A * μ B := by
      have h_ae := hindep A B hmA hmB
      simpa using h_ae
    rw [hE_eq, measureReal_def, hindep_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, hB_prob]
  simp_rw [← hE_prob]
  rw [← hE_union]
  have hhas : HasSum (fun k : ℕ ↦ μ.real (E k)) (μ.real (⋃ k : ℕ, E k)) := by
    have h := measure_iUnion (μ := μ) hE_disj hE_meas
    have hne : ∑' k : ℕ, μ (E k) ≠ ⊤ := by
      rw [← h]
      exact measure_ne_top μ _
    rw [measureReal_def, h, ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ (E k))]
    exact (ENNReal.summable_toReal hne).hasSum
  exact hhas.tsum_eq

end LastSuccessProbLink

end

end Papers.arxiv_2411_07103
