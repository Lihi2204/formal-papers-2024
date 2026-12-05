module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Benamira, Fatiha Merazka, Güneş
   Karabulut Kurt, "Outage Probability in Network Coding Based Cooperative Wireless Networks
   over Nakagami-m Fading Channels", arXiv:2406.08781 (v1), https://arxiv.org/abs/2406.08781.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_08781/README.md.
-/

public import Papers.arxiv_2406_08781.OutageProbability
public import Papers.arxiv_2406_08781.Asymptotics

import Mathlib.Data.Fintype.Option

/-!
# Cooperative Network Diversity Order, Heterogeneous Exponents, and Sensitivity

This module formalizes the high-SNR diversity order theorems for the two-source-destination-pair,
two-relay network and its extended $N$-pair, $M$-relay generalization (both i.i.d. and
link-heterogeneous), together with rate/SNR monotonicity and link-sensitivity results from
Sections 3–4 of Benamira, Merazka, and Karabulut Kurt (*Outage Probability in Network Coding Based
Cooperative Wireless Networks over Nakagami-$m$ Fading Channels*, `arXiv:2406.08781v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_08781.hasDiversityOrder_twoPairOutageApproxIID`,
  `Papers.arxiv_2406_08781.diversityOrder_twoPairOutageApproxIID`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_twoPairOutageExactIID`,
  `Papers.arxiv_2406_08781.diversityOrder_twoPairOutageExactIID`,
  `Papers.arxiv_2406_08781.isBigO_twoPairOutageApproxIID`,
  `Papers.arxiv_2406_08781.isBigO_twoPairOutageExactIID`,
  `Papers.arxiv_2406_08781.diversityOrder_twoPairOutageApproxIID_one`,
  `Papers.arxiv_2406_08781.diversityOrder_twoPairOutageApproxIID_natCast`,
  `Papers.arxiv_2406_08781.diversityOrder_twoPairOutageExactIID_natCast`: high-SNR diversity
  order $d = 2m$ and big-$O$ decay $O(\bar{\gamma}^{-2m})$ for the two-pair, two-relay cooperative
  network across all real $m > 0$ and positive integers $m \ge 1$.
* `Papers.arxiv_2406_08781.extRelayBranchMinShape`,
  `Papers.arxiv_2406_08781.extDiversityOrder`,
  `Papers.arxiv_2406_08781.twoPairDiversityOrder`,
  `Papers.arxiv_2406_08781.extDiversityOrder_two_two`,
  `Papers.arxiv_2406_08781.extDiversityOrder_const_shape`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_extOutageApprox`,
  `Papers.arxiv_2406_08781.diversityOrder_extOutageApprox`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_extOutageExact`,
  `Papers.arxiv_2406_08781.diversityOrder_extOutageExact`: exact high-SNR diversity order for
  the generalized $N$-pair, $M$-relay network with arbitrary positive per-link shape parameters.
* `Papers.arxiv_2406_08781.hasDiversityOrder_extOutageApproxIID`,
  `Papers.arxiv_2406_08781.diversityOrder_extOutageApproxIID`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_extOutageExactIID`,
  `Papers.arxiv_2406_08781.diversityOrder_extOutageExactIID`,
  `Papers.arxiv_2406_08781.isBigO_extOutageApproxIID`,
  `Papers.arxiv_2406_08781.isBigO_extOutageExactIID`,
  `Papers.arxiv_2406_08781.diversityOrder_extOutageApproxIID_one`,
  `Papers.arxiv_2406_08781.diversityOrder_extOutageApproxIID_natCast`,
  `Papers.arxiv_2406_08781.diversityOrder_extOutageExactIID_natCast`: high-SNR diversity
  order $d = N m$ and big-$O$ decay $O(\bar{\gamma}^{-Nm})$ for the extended $N$-pair, $M$-relay
  i.i.d. cooperative network across all $N \ge 1$, $M \ge 1$, $R_t > 0$, and $m > 0$.
* `Papers.arxiv_2406_08781.strictMonoOn_extOutageExactIID`,
  `Papers.arxiv_2406_08781.strictMonoOn_twoPairOutageExactIID`,
  `Papers.arxiv_2406_08781.strictMonoOn_twoPairOutageApproxIID_rate`,
  `Papers.arxiv_2406_08781.strictMonoOn_twoPairOutageExactIID_rate`,
  `Papers.arxiv_2406_08781.strictAntiOn_twoPairOutageApproxIID_snr`,
  `Papers.arxiv_2406_08781.strictAntiOn_twoPairOutageExactIID_snr`,
  `Papers.arxiv_2406_08781.strictMonoOn_extOutageApproxIID_rate`,
  `Papers.arxiv_2406_08781.strictMonoOn_extOutageExactIID_rate`,
  `Papers.arxiv_2406_08781.strictAntiOn_extOutageApproxIID_snr`,
  `Papers.arxiv_2406_08781.strictAntiOn_extOutageExactIID_snr`: strict monotonicity in target
  spectral efficiency $R_t$ and strict antitonicity in average SNR $\bar{\gamma}$.
* `Papers.arxiv_2406_08781.twoPairDiversityOrder_add_direct`,
  `Papers.arxiv_2406_08781.twoPairDiversityOrder_add_sourceRelay_eq`,
  `Papers.arxiv_2406_08781.twoPairDiversityOrder_fig5_values`,
  `Papers.arxiv_2406_08781.twoPairOutageApprox_boost_ordering`,
  `Papers.arxiv_2406_08781.twoPairOutageExact_boost_ordering`: link-sensitivity diversity
  and outage comparisons across partner-direct, relay, and source-relay link groups.

## Source correspondence

* Section 3, Eq. (17) and high-SNR two-pair diversity discussion:
  `hasDiversityOrder_twoPairOutageApproxIID`, `diversityOrder_twoPairOutageApproxIID`,
  `hasDiversityOrder_twoPairOutageExactIID`, `diversityOrder_twoPairOutageExactIID`,
  `isBigO_twoPairOutageApproxIID`, `isBigO_twoPairOutageExactIID`,
  `diversityOrder_twoPairOutageApproxIID_one`,
  `diversityOrder_twoPairOutageApproxIID_natCast`,
  `diversityOrder_twoPairOutageExactIID_natCast`.
* Section 3, Theorem 1 (Eq. (23)), Theorem 2 (Eq. (24)), and Eq. (28)–(29) (generalizing the
  high-SNR diversity order $d = N m$ from integer $m \ge 1$ to arbitrary real $m > 0$):
  `extRelayBranchMinShape`, `extDiversityOrder`, `twoPairDiversityOrder`,
  `hasDiversityOrder_extOutageApprox`, `diversityOrder_extOutageApprox`,
  `hasDiversityOrder_extOutageExact`, `diversityOrder_extOutageExact`,
  `hasDiversityOrder_extOutageApproxIID`, `diversityOrder_extOutageApproxIID`,
  `hasDiversityOrder_extOutageExactIID`, `diversityOrder_extOutageExactIID`,
  `isBigO_extOutageApproxIID`, `isBigO_extOutageExactIID`,
  `diversityOrder_extOutageApproxIID_one`,
  `diversityOrder_extOutageApproxIID_natCast`,
  `diversityOrder_extOutageExactIID_natCast`.
* Section 4, Figs. 3, 4, 5, and 6: `strictMonoOn_twoPairOutageApproxIID_rate`,
  `strictMonoOn_twoPairOutageExactIID_rate`, `strictAntiOn_twoPairOutageApproxIID_snr`,
  `strictAntiOn_twoPairOutageExactIID_snr`, `strictMonoOn_extOutageApproxIID_rate`,
  `strictMonoOn_extOutageExactIID_rate`, `strictAntiOn_extOutageApproxIID_snr`,
  `strictAntiOn_extOutageExactIID_snr`, `twoPairDiversityOrder_add_direct`,
  `twoPairDiversityOrder_add_sourceRelay_eq`, `twoPairDiversityOrder_fig5_values`,
  `twoPairOutageApprox_boost_ordering`, `twoPairOutageExact_boost_ordering`.

(See `Papers.arxiv_2406_08781.OutageProbability` for the union-sum vs. exact inclusion-exclusion
outage formula comparison.)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_08781

/-! ### 1. Heterogeneous and Extended Network Diversity Order -/

/-- Minimum Nakagami shape parameter across the relay-to-destination link `R_M → D_1` and the
`M - 1` inter-relay links `R_j → R_{j+1}` in the extended `N`-pair, `M`-relay network. -/
def extRelayBranchMinShape (N M : ℕ) (m : ExtendedPairLink N M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun b : Option (Fin (M - 1)) ↦
      Option.elim b (m .relayToDest) (fun j ↦ m (.interRelay j)))

/-- Unfolding lemma for `extRelayBranchMinShape`. -/
theorem extRelayBranchMinShape_def (N M : ℕ) (m : ExtendedPairLink N M → ℝ) :
    extRelayBranchMinShape N M m =
      Finset.univ.inf' Finset.univ_nonempty
        (fun b : Option (Fin (M - 1)) ↦
          Option.elim b (m .relayToDest) (fun j ↦ m (.interRelay j))) := by rfl

/-- Exact high-SNR diversity order of the generalized `N`-pair, `M`-relay cooperative network
with per-link Nakagami shape parameters `m : ExtendedPairLink N M → ℝ`. -/
def extDiversityOrder (N M : ℕ) (m : ExtendedPairLink N M → ℝ) : ℝ :=
  (∑ i : Fin (N - 1), m (.partnerDirect i)) +
    min (extRelayBranchMinShape N M m) (∑ k : Fin N, m (.sourceToRelay k))

/-- Unfolding lemma for `extDiversityOrder`. -/
theorem extDiversityOrder_def (N M : ℕ) (m : ExtendedPairLink N M → ℝ) :
    extDiversityOrder N M m =
      (∑ i : Fin (N - 1), m (.partnerDirect i)) +
        min (extRelayBranchMinShape N M m) (∑ k : Fin N, m (.sourceToRelay k)) := by rfl

/-- Exact high-SNR diversity order of the two-pair, two-relay cooperative network with
per-link shape parameters `m_S2D1`, `m_R2D1`, `m_R1R2`, `m_S1R1`, and `m_S2R1`. -/
def twoPairDiversityOrder (m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1 : ℝ) : ℝ :=
  m_S2D1 + min (min m_R2D1 m_R1R2) (m_S1R1 + m_S2R1)

/-- Unfolding lemma for `twoPairDiversityOrder`. -/
theorem twoPairDiversityOrder_def (m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1 : ℝ) :
    twoPairDiversityOrder m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1 =
      m_S2D1 + min (min m_R2D1 m_R1R2) (m_S1R1 + m_S2R1) := by rfl

/-- For `N = 2` and `M = 2`, `extDiversityOrder` specializes to `twoPairDiversityOrder`. -/
theorem extDiversityOrder_two_two (m : ExtendedPairLink 2 2 → ℝ) :
    extDiversityOrder 2 2 m =
      twoPairDiversityOrder (m (.partnerDirect 0)) (m .relayToDest)
        (m (.interRelay 0)) (m (.sourceToRelay 0)) (m (.sourceToRelay 1)) := by
  rw [extDiversityOrder_def, extRelayBranchMinShape_def, twoPairDiversityOrder_def]
  have hbranch :
      Finset.univ.inf' Finset.univ_nonempty
        (fun b : Option (Fin (2 - 1)) ↦
          Option.elim b (m .relayToDest) (fun j ↦ m (.interRelay j))) =
        min (m .relayToDest) (m (.interRelay 0)) := by
    apply le_antisymm
    · refine le_min ?_ ?_
      · exact (Finset.inf'_le
          (f := fun b : Option (Fin (2 - 1)) ↦
            Option.elim b (m .relayToDest) (fun j ↦ m (.interRelay j)))
          (Finset.mem_univ none)).trans_eq rfl
      · exact (Finset.inf'_le
          (f := fun b : Option (Fin (2 - 1)) ↦
            Option.elim b (m .relayToDest) (fun j ↦ m (.interRelay j)))
          (Finset.mem_univ (some 0))).trans_eq rfl
    · rw [Finset.le_inf'_iff]
      intro b _
      cases b with
      | none => exact min_le_left _ _
      | some j =>
        rw [Fin.eq_zero j]
        exact min_le_right _ _
  rw [hbranch]
  simp only [Nat.reduceSub, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]

/-- For uniform shape parameter `m₀ > 0` with `1 ≤ N`, `extDiversityOrder` equals `N * m₀`. -/
theorem extDiversityOrder_const_shape {N M : ℕ} (hN : 1 ≤ N)
    {m₀ : ℝ} (hm₀ : 0 < m₀) :
    extDiversityOrder N M (fun _ ↦ m₀) = (N : ℝ) * m₀ := by
  rw [extDiversityOrder_def, extRelayBranchMinShape_def]
  have hbranch :
      Finset.univ.inf' Finset.univ_nonempty
        (fun b : Option (Fin (M - 1)) ↦ Option.elim b m₀ (fun _ ↦ m₀)) = m₀ := by
    apply le_antisymm
    · exact (Finset.inf'_le (f := fun b : Option (Fin (M - 1)) ↦ Option.elim b m₀ (fun _ ↦ m₀))
        (Finset.mem_univ none)).trans_eq rfl
    · rw [Finset.le_inf'_iff]
      intro b _
      cases b <;> rfl
  rw [hbranch]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_cast : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN
  have hmin : min m₀ ((N : ℝ) * m₀) = m₀ :=
    min_eq_left (by nlinarith)
  rw [hmin]
  have hsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hN
  calc
    ((N - 1 : ℕ) : ℝ) * m₀ + m₀ = (((N - 1 : ℕ) : ℝ) + 1) * m₀ := by ring
    _ = (N : ℝ) * m₀ := by rw [hsub]

private def relayBranchLink (N M : ℕ) : Option (Fin (M - 1)) → ExtendedPairLink N M
  | none => .relayToDest
  | some j => .interRelay j

private def secondFactorTerm {N M : ℕ} (m : ExtendedPairLink N M → ℝ) (R_t : ℝ) :
    Option (Option (Fin (M - 1))) → ℝ → ℝ
  | none => fun snr ↦ ∏ k : Fin N, linkOutageProb (m (.sourceToRelay k)) snr (snrThreshold R_t)
  | some b => fun snr ↦ linkOutageProb (m (relayBranchLink N M b)) snr (snrThreshold R_t)

private def secondFactorDiv {N M : ℕ} (m : ExtendedPairLink N M → ℝ) :
    Option (Option (Fin (M - 1))) → ℝ
  | none => ∑ k : Fin N, m (.sourceToRelay k)
  | some b => Option.elim b (m .relayToDest) (fun j ↦ m (.interRelay j))

private lemma sum_secondFactorTerm_eq {N M : ℕ} (m : ExtendedPairLink N M → ℝ) (R_t snr : ℝ) :
    (∑ u : Option (Option (Fin (M - 1))), secondFactorTerm m R_t u snr) =
      linkOutageProb (m .relayToDest) snr (snrThreshold R_t) +
        (∑ j : Fin (M - 1), linkOutageProb (m (.interRelay j)) snr (snrThreshold R_t)) +
        (∏ k : Fin N, linkOutageProb (m (.sourceToRelay k)) snr (snrThreshold R_t)) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  dsimp [secondFactorTerm, relayBranchLink]
  ring

private lemma one_sub_prod_secondFactorTerm_eq {N M : ℕ}
    (m : ExtendedPairLink N M → ℝ) (R_t snr : ℝ) :
    (1 - ∏ u : Option (Option (Fin (M - 1))), (1 - secondFactorTerm m R_t u snr)) =
      1 - (1 - linkOutageProb (m .relayToDest) snr (snrThreshold R_t)) *
        (∏ j : Fin (M - 1), (1 - linkOutageProb (m (.interRelay j)) snr (snrThreshold R_t))) *
        (1 - ∏ k : Fin N, linkOutageProb (m (.sourceToRelay k)) snr (snrThreshold R_t)) := by
  rw [Fintype.prod_option, Fintype.prod_option]
  dsimp [secondFactorTerm, relayBranchLink]
  ring

private lemma inf_secondFactorDiv_eq {N M : ℕ} (m : ExtendedPairLink N M → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (secondFactorDiv m) =
      min (extRelayBranchMinShape N M m) (∑ k : Fin N, m (.sourceToRelay k)) := by
  rw [extRelayBranchMinShape_def]
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro b _
      exact (Finset.inf'_le (f := secondFactorDiv m) (Finset.mem_univ (some b))).trans_eq rfl
    · exact (Finset.inf'_le (f := secondFactorDiv m) (Finset.mem_univ none)).trans_eq rfl
  · rw [Finset.le_inf'_iff]
    intro u _
    cases u with
    | none => exact min_le_right _ _
    | some b =>
      exact (min_le_left _ _).trans
        (Finset.inf'_le
          (f := fun b' : Option (Fin (M - 1)) ↦
            Option.elim b' (m .relayToDest) (fun j ↦ m (.interRelay j)))
          (Finset.mem_univ b))

private lemma prod_le_one_of_nonneg_of_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    calc
      f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right ha1 hprod0
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := ih hs0 hs1

private lemma prod_le_elem_of_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ} {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ f i₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi₀ (Finset.notMem_empty i₀)
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    rcases Finset.mem_insert.1 hi₀ with rfl | hi₀_s
    · have hprod1 : ∏ i ∈ s, f i ≤ 1 := prod_le_one_of_nonneg_of_le_one s hs0 hs1
      calc
        f i₀ * ∏ i ∈ s, f i ≤ f i₀ * 1 := mul_le_mul_of_nonneg_left hprod1 ha0
        _ = f i₀ := mul_one _
    · have hih : ∏ i ∈ s, f i ≤ f i₀ := ih hi₀_s hs0 hs1
      have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
      calc
        f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right ha1 hprod0
        _ = ∏ i ∈ s, f i := one_mul _
        _ ≤ f i₀ := hih

private lemma prod_lt_one_of_nonneg_of_lt_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i < 1) :
    ∏ i ∈ s, f i < 1 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.prod_singleton]
    exact hf1 a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a s)
    have ha1 : f a < 1 := hf1 a (Finset.mem_cons_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_cons_of_mem hi)
    have hs1 : ∀ i ∈ s, f i < 1 := fun i hi ↦ hf1 i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons]
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    have hprod1 : ∏ i ∈ s, f i < 1 := ih hs0 hs1
    calc
      f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right ha1.le hprod0
      _ = ∏ i ∈ s, f i := one_mul _
      _ < 1 := hprod1

private lemma tendsto_finset_prod_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → ℝ → ℝ} (hP_nonneg : ∀ i, ∀ᶠ snr in Filter.atTop, 0 ≤ P i snr)
    (hP_le_one : ∀ i, ∀ᶠ snr in Filter.atTop, P i snr ≤ 1)
    (hP_zero : ∀ i, Filter.Tendsto (P i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun snr : ℝ ↦ ∏ i : ι, P i snr) Filter.atTop (𝓝 0) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hall_nonneg : ∀ᶠ snr in Filter.atTop, ∀ i : ι, 0 ≤ P i snr :=
    Filter.eventually_all.2 hP_nonneg
  have hall_le : ∀ᶠ snr in Filter.atTop, ∀ i : ι, P i snr ≤ 1 :=
    Filter.eventually_all.2 hP_le_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hP_zero i₀) ?_ ?_
  · filter_upwards [hall_nonneg] with snr hsnr
    exact Finset.prod_nonneg fun i _ ↦ hsnr i
  · filter_upwards [hall_nonneg, hall_le] with snr h0 h1
    exact prod_le_elem_of_le_one Finset.univ (Finset.mem_univ i₀) (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)

private lemma eventually_linkOutageProb_pos {N M : ℕ}
    {m : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hR : 0 < R_t) (ℓ : ExtendedPairLink N M) :
    ∀ᶠ snr in Filter.atTop, 0 < linkOutageProb (m ℓ) snr (snrThreshold R_t) := by
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  exact linkOutageProb_pos (hm ℓ) hsnr hth

private lemma partnerDirect_prod_props {N M : ℕ}
    {m : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hR : 0 < R_t) :
    (∀ᶠ snr in Filter.atTop,
        0 < ∏ i : Fin (N - 1), linkOutageProb (m (.partnerDirect i)) snr (snrThreshold R_t)) ∧
      HasDiversityOrder
        (fun snr ↦ ∏ i : Fin (N - 1), linkOutageProb (m (.partnerDirect i)) snr (snrThreshold R_t))
        (∑ i : Fin (N - 1), m (.partnerDirect i)) := by
  have hlink_pos := eventually_linkOutageProb_pos hm hR
  refine ⟨?_, ?_⟩
  · filter_upwards [Filter.eventually_all.2 fun i : Fin (N - 1) ↦ hlink_pos (.partnerDirect i)]
      with snr hsnr
    exact Finset.prod_pos fun i _ ↦ hsnr i
  · exact HasDiversityOrder.finset_prod
      (fun i ↦ hlink_pos (.partnerDirect i))
      (fun i ↦ hasDiversityOrder_linkOutageProb_rate (hm (.partnerDirect i)) hR)

private lemma secondFactor_props {N M : ℕ} (hN : 1 ≤ N)
    {m : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hR : 0 < R_t) :
    (∀ u, ∀ᶠ snr in Filter.atTop, 0 < secondFactorTerm m R_t u snr) ∧
      (∀ u, Filter.Tendsto (secondFactorTerm m R_t u) Filter.atTop (𝓝 0)) ∧
      (∀ u, HasDiversityOrder (secondFactorTerm m R_t u) (secondFactorDiv m u)) := by
  have hN_nonempty : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero (by omega))
  obtain ⟨k₀⟩ := hN_nonempty
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  have hlink_pos := eventually_linkOutageProb_pos hm hR
  have hlink_zero : ∀ ℓ : ExtendedPairLink N M,
      Filter.Tendsto (fun snr ↦ linkOutageProb (m ℓ) snr (snrThreshold R_t))
        Filter.atTop (𝓝 0) :=
    fun ℓ ↦ tendsto_linkOutageProb_atTop (hm ℓ) hth.le
  have hlink_div : ∀ ℓ : ExtendedPairLink N M,
      HasDiversityOrder (fun snr ↦ linkOutageProb (m ℓ) snr (snrThreshold R_t)) (m ℓ) :=
    fun ℓ ↦ hasDiversityOrder_linkOutageProb_rate (hm ℓ) hR
  refine ⟨?_, ?_, ?_⟩
  · intro u
    cases u with
    | none =>
      filter_upwards [Filter.eventually_all.2 fun k : Fin N ↦ hlink_pos (.sourceToRelay k)]
        with snr hsnr
      exact Finset.prod_pos fun k _ ↦ hsnr k
    | some b => exact hlink_pos (relayBranchLink N M b)
  · intro u
    cases u with
    | none =>
      exact @tendsto_finset_prod_zero (Fin N) _ ⟨k₀⟩ _
        (fun k ↦ Eventually.of_forall fun snr ↦ linkOutageProb_nonneg (hm (.sourceToRelay k)) snr _)
        (fun k ↦ Eventually.of_forall fun snr ↦
          (linkOutageProb_lt_one (hm (.sourceToRelay k)) snr _).le)
        (fun k ↦ hlink_zero (.sourceToRelay k))
    | some b => exact hlink_zero (relayBranchLink N M b)
  · intro u
    cases u with
    | none =>
      exact HasDiversityOrder.finset_prod
        (fun k ↦ hlink_pos (.sourceToRelay k))
        (fun k ↦ hlink_div (.sourceToRelay k))
    | some b =>
      cases b with
      | none => exact hlink_div .relayToDest
      | some j => exact hlink_div (.interRelay j)

/-- Exact high-SNR diversity order of the union-sum extended outage probability
`extOutageApprox N M m snr R_t` for `1 ≤ N`, `0 < R_t`, and arbitrary positive per-link shape
parameters `m : ExtendedPairLink N M → ℝ`. -/
theorem hasDiversityOrder_extOutageApprox {N M : ℕ} (hN : 1 ≤ N)
    {m : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hR : 0 < R_t) :
    HasDiversityOrder (fun snr ↦ extOutageApprox N M m snr R_t) (extDiversityOrder N M m) := by
  obtain ⟨hpart_pos, hpart_div⟩ := partnerDirect_prod_props hm hR
  obtain ⟨hsec_pos, _, hsec_div⟩ := secondFactor_props hN hm hR
  have hsum_pos : ∀ᶠ snr in Filter.atTop,
      0 < ∑ u : Option (Option (Fin (M - 1))), secondFactorTerm m R_t u snr := by
    filter_upwards [Filter.eventually_all.2 hsec_pos] with snr hsnr
    exact Finset.sum_pos (fun u _ ↦ hsnr u) Finset.univ_nonempty
  have hsum_div : HasDiversityOrder
      (fun snr ↦ ∑ u : Option (Option (Fin (M - 1))), secondFactorTerm m R_t u snr)
      (min (extRelayBranchMinShape N M m) (∑ k : Fin N, m (.sourceToRelay k))) := by
    rw [← inf_secondFactorDiv_eq m]
    exact HasDiversityOrder.finset_sum hsec_pos hsec_div
  have hprod := HasDiversityOrder.mul hpart_pos hsum_pos hpart_div hsum_div
  rw [← extDiversityOrder_def] at hprod
  refine hprod.congr (Eventually.of_forall fun snr ↦ ?_)
  dsimp only
  rw [extOutageApprox_def, extOutageApproxHetero_def, ← sum_secondFactorTerm_eq]

/-- Value of `diversityOrder` for the union-sum extended outage probability
`extOutageApprox N M m snr R_t`. -/
theorem diversityOrder_extOutageApprox {N M : ℕ} (hN : 1 ≤ N)
    {m : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ extOutageApprox N M m snr R_t) = extDiversityOrder N M m :=
  (hasDiversityOrder_extOutageApprox hN hm hR).diversityOrder_eq

/-- Exact high-SNR diversity order of the exact inclusion-exclusion extended outage probability
`extOutageExact` for `1 ≤ N`, `0 < R_t`, and arbitrary positive per-link shape parameters
`m : ExtendedPairLink N M → ℝ`. -/
theorem hasDiversityOrder_extOutageExact {N M : ℕ} (hN : 1 ≤ N)
    {m : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hR : 0 < R_t) :
    HasDiversityOrder
      (fun snr ↦ extOutageExact N M (fun ℓ ↦ linkOutageProb (m ℓ) snr (snrThreshold R_t)))
      (extDiversityOrder N M m) := by
  obtain ⟨hpart_pos, hpart_div⟩ := partnerDirect_prod_props hm hR
  obtain ⟨hsec_pos, hsec_zero, hsec_div⟩ := secondFactor_props hN hm hR
  have hsec_lt_one : ∀ u, ∀ᶠ snr in Filter.atTop, secondFactorTerm m R_t u snr < 1 :=
    fun u ↦ (hsec_zero u).eventually (eventually_lt_nhds zero_lt_one)
  have hpar_pos : ∀ᶠ snr in Filter.atTop,
      0 < 1 - ∏ u : Option (Option (Fin (M - 1))), (1 - secondFactorTerm m R_t u snr) := by
    filter_upwards [Filter.eventually_all.2 hsec_pos, Filter.eventually_all.2 hsec_lt_one]
      with snr hpos hlt
    have hprod_lt : ∏ u : Option (Option (Fin (M - 1))), (1 - secondFactorTerm m R_t u snr) < 1 :=
      prod_lt_one_of_nonneg_of_lt_one Finset.univ Finset.univ_nonempty
        (fun u _ ↦ sub_nonneg.2 (hlt u).le)
        (fun u _ ↦ sub_lt_self 1 (hpos u))
    linarith
  have hpar_div : HasDiversityOrder
      (fun snr ↦ 1 - ∏ u : Option (Option (Fin (M - 1))), (1 - secondFactorTerm m R_t u snr))
      (min (extRelayBranchMinShape N M m) (∑ k : Fin N, m (.sourceToRelay k))) := by
    rw [← inf_secondFactorDiv_eq m]
    exact HasDiversityOrder.one_sub_prod_one_sub hsec_pos hsec_zero hsec_div
  have hprod := HasDiversityOrder.mul hpart_pos hpar_pos hpart_div hpar_div
  rw [← extDiversityOrder_def] at hprod
  refine hprod.congr (Eventually.of_forall fun snr ↦ ?_)
  dsimp only
  rw [extOutageExact_def, ← one_sub_prod_secondFactorTerm_eq]

/-- Value of `diversityOrder` for the exact inclusion-exclusion extended outage probability. -/
theorem diversityOrder_extOutageExact {N M : ℕ} (hN : 1 ≤ N)
    {m : ExtendedPairLink N M → ℝ} {R_t : ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hR : 0 < R_t) :
    diversityOrder
      (fun snr ↦ extOutageExact N M (fun ℓ ↦ linkOutageProb (m ℓ) snr (snrThreshold R_t))) =
        extDiversityOrder N M m :=
  (hasDiversityOrder_extOutageExact hN hm hR).diversityOrder_eq

/-! ### 2. Extended N-Pair, M-Relay i.i.d. and Two-Pair Diversity Orders -/

/-- High-SNR diversity order `N * m` of the extended `N`-pair, `M`-relay i.i.d. union-sum outage
probability `extOutageApproxIID N M m snr R_t` for `1 ≤ N`, `1 ≤ M`, `0 < m`, and `0 < R_t`. -/
theorem hasDiversityOrder_extOutageApproxIID {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    HasDiversityOrder (fun snr ↦ extOutageApproxIID N M m snr R_t) ((N : ℝ) * m) := by
  have h := hasDiversityOrder_extOutageApprox hN (m := fun _ : ExtendedPairLink N M ↦ m)
    (fun _ ↦ hm) hR
  rw [extDiversityOrder_const_shape hN hm] at h
  refine h.congr (Eventually.of_forall fun snr ↦ ?_)
  exact extOutageApprox_const_shape hN hM m snr R_t

/-- Value of `diversityOrder` for `extOutageApproxIID N M m snr R_t`. -/
theorem diversityOrder_extOutageApproxIID {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ extOutageApproxIID N M m snr R_t) = (N : ℝ) * m :=
  (hasDiversityOrder_extOutageApproxIID hN hM hm hR).diversityOrder_eq

/-- High-SNR diversity order `N * m` of the extended `N`-pair, `M`-relay i.i.d. exact outage
probability `extOutageExactIID` for `1 ≤ N`, `1 ≤ M`, `0 < m`, and `0 < R_t`. -/
theorem hasDiversityOrder_extOutageExactIID {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    HasDiversityOrder
      (fun snr ↦ extOutageExactIID N M (linkOutageProb m snr (snrThreshold R_t)))
      ((N : ℝ) * m) := by
  have h := hasDiversityOrder_extOutageExact hN (m := fun _ : ExtendedPairLink N M ↦ m)
    (fun _ ↦ hm) hR
  rw [extDiversityOrder_const_shape hN hm] at h
  refine h.congr (Eventually.of_forall fun snr ↦ ?_)
  exact extOutageExact_const hM (linkOutageProb m snr (snrThreshold R_t))

/-- Value of `diversityOrder` for `extOutageExactIID`. -/
theorem diversityOrder_extOutageExactIID {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    diversityOrder
      (fun snr ↦ extOutageExactIID N M (linkOutageProb m snr (snrThreshold R_t))) =
        (N : ℝ) * m :=
  (hasDiversityOrder_extOutageExactIID hN hM hm hR).diversityOrder_eq

/-- High-SNR diversity order `2 * m` of the two-pair, two-relay i.i.d. union-sum outage
probability `twoPairOutageApproxIID m snr R_t` for `0 < m` and `0 < R_t`. -/
theorem hasDiversityOrder_twoPairOutageApproxIID {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    HasDiversityOrder (fun snr ↦ twoPairOutageApproxIID m snr R_t) (2 * m) := by
  have h := hasDiversityOrder_extOutageApproxIID (N := 2) (M := 2) (by decide) (by decide) hm hR
  norm_num only [Nat.cast_ofNat] at h
  refine h.congr (Eventually.of_forall fun snr ↦ ?_)
  exact extOutageApproxIID_two_two m snr R_t

/-- Value of `diversityOrder` for `twoPairOutageApproxIID m snr R_t`. -/
theorem diversityOrder_twoPairOutageApproxIID {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ twoPairOutageApproxIID m snr R_t) = 2 * m :=
  (hasDiversityOrder_twoPairOutageApproxIID hm hR).diversityOrder_eq

/-- High-SNR diversity order `2 * m` of the two-pair, two-relay i.i.d. exact outage probability
`twoPairOutageExactIID` for `0 < m` and `0 < R_t`. -/
theorem hasDiversityOrder_twoPairOutageExactIID {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    HasDiversityOrder
      (fun snr ↦ twoPairOutageExactIID (linkOutageProb m snr (snrThreshold R_t)))
      (2 * m) := by
  have h := hasDiversityOrder_extOutageExactIID (N := 2) (M := 2) (by decide) (by decide) hm hR
  norm_num only [Nat.cast_ofNat] at h
  refine h.congr (Eventually.of_forall fun snr ↦ ?_)
  dsimp only
  rw [extOutageExactIID_def, twoPairOutageExactIID_def]
  ring

/-- Value of `diversityOrder` for `twoPairOutageExactIID`. -/
theorem diversityOrder_twoPairOutageExactIID {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    diversityOrder
      (fun snr ↦ twoPairOutageExactIID (linkOutageProb m snr (snrThreshold R_t))) = 2 * m :=
  (hasDiversityOrder_twoPairOutageExactIID hm hR).diversityOrder_eq

/-- Rayleigh (`m = 1`) specialization giving diversity order `2` for `twoPairOutageApproxIID`. -/
theorem diversityOrder_twoPairOutageApproxIID_one {R_t : ℝ} (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ twoPairOutageApproxIID 1 snr R_t) = 2 := by
  rw [diversityOrder_twoPairOutageApproxIID zero_lt_one hR, mul_one]

/-- Integer fading order specialization giving diversity order `2 * k` for
`twoPairOutageApproxIID` when `1 ≤ k`. -/
theorem diversityOrder_twoPairOutageApproxIID_natCast {k : ℕ} (hk : 1 ≤ k)
    {R_t : ℝ} (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ twoPairOutageApproxIID (k : ℝ) snr R_t) = 2 * (k : ℝ) :=
  diversityOrder_twoPairOutageApproxIID (Nat.cast_pos.2 hk) hR

/-- Integer fading order specialization giving diversity order `2 * k` for
`twoPairOutageExactIID` when `1 ≤ k`. -/
theorem diversityOrder_twoPairOutageExactIID_natCast {k : ℕ} (hk : 1 ≤ k)
    {R_t : ℝ} (hR : 0 < R_t) :
    diversityOrder
      (fun snr ↦ twoPairOutageExactIID (linkOutageProb (k : ℝ) snr (snrThreshold R_t))) =
        2 * (k : ℝ) :=
  diversityOrder_twoPairOutageExactIID (Nat.cast_pos.2 hk) hR

/-- Rayleigh (`m = 1`) specialization giving diversity order `N` for `extOutageApproxIID`. -/
theorem diversityOrder_extOutageApproxIID_one {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {R_t : ℝ} (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ extOutageApproxIID N M 1 snr R_t) = (N : ℝ) := by
  rw [diversityOrder_extOutageApproxIID hN hM zero_lt_one hR, mul_one]

/-- Integer fading order specialization giving diversity order `N * k` for `extOutageApproxIID`
when `1 ≤ N`, `1 ≤ M`, and `1 ≤ k`. -/
theorem diversityOrder_extOutageApproxIID_natCast {N M k : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hk : 1 ≤ k) {R_t : ℝ} (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ extOutageApproxIID N M (k : ℝ) snr R_t) = (N : ℝ) * (k : ℝ) :=
  diversityOrder_extOutageApproxIID hN hM (Nat.cast_pos.2 hk) hR

/-- Integer fading order specialization giving diversity order `N * k` for `extOutageExactIID`
when `1 ≤ N`, `1 ≤ M`, and `1 ≤ k`. -/
theorem diversityOrder_extOutageExactIID_natCast {N M k : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hk : 1 ≤ k) {R_t : ℝ} (hR : 0 < R_t) :
    diversityOrder
      (fun snr ↦ extOutageExactIID N M (linkOutageProb (k : ℝ) snr (snrThreshold R_t))) =
        (N : ℝ) * (k : ℝ) :=
  diversityOrder_extOutageExactIID hN hM (Nat.cast_pos.2 hk) hR

/-- High-SNR big-O decay `O(snr ^ (-(N * m)))` for `extOutageApproxIID` when `0 < m` and
`0 < R_t`. -/
theorem isBigO_extOutageApproxIID (N M : ℕ) {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    (fun snr ↦ extOutageApproxIID N M m snr R_t) =O[Filter.atTop]
      (fun snr ↦ snr ^ (-((N : ℝ) * m))) := by
  let c : ℝ := (m * snrThreshold R_t) ^ m / (m * Real.Gamma m)
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  have hc : 0 < c := by positivity
  refine HasDiversityOrder.isBigO_of_le (C := ((M : ℝ) + 1) * c ^ N) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  set p := linkOutageProb m snr (snrThreshold R_t)
  have hp_pos : 0 < p := linkOutageProb_pos hm hsnr hth
  have hp_lt_one : p < 1 := linkOutageProb_lt_one hm snr (snrThreshold R_t)
  have hp_le : p ≤ c * snr ^ (-m) := linkOutageProb_le_const_mul_rpow hm hsnr hth.le
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hpow_pos : 0 < p ^ (N - 1) := pow_pos hp_pos (N - 1)
  have hpow_le_one : p ^ (N - 1) ≤ 1 := pow_le_one₀ hp_pos.le hp_lt_one.le
  have hrpow_pow : (snr ^ (-m)) ^ N = snr ^ (-((N : ℝ) * m)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsnr.le]
    ring_nf
  rw [extOutageApproxIID_def]
  dsimp only
  refine ⟨mul_pos (pow_pos hp_pos N) (by linarith), ?_⟩
  have h1 : p ^ N * ((M : ℝ) + p ^ (N - 1)) ≤ p ^ N * ((M : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp_pos.le N)
  have h2 : p ^ N ≤ (c * snr ^ (-m)) ^ N := pow_le_pow_left₀ hp_pos.le hp_le N
  calc
    p ^ N * ((M : ℝ) + p ^ (N - 1)) ≤ ((M : ℝ) + 1) * p ^ N := by linarith
    _ ≤ ((M : ℝ) + 1) * (c * snr ^ (-m)) ^ N :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = ((M : ℝ) + 1) * c ^ N * snr ^ (-((N : ℝ) * m)) := by
      rw [mul_pow, hrpow_pow]
      ring

private lemma extOutageExactIID_lt_approxIID {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m γ_bar R_t : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar) (hR : 0 < R_t) :
    extOutageExactIID N M (linkOutageProb m γ_bar (snrThreshold R_t)) <
      extOutageApproxIID N M m γ_bar R_t := by
  let ch := canonicalNakagamiChannel (ι := ExtendedPairLink N M)
    (fun _ ↦ m) (fun _ ↦ 1) (fun _ ↦ γ_bar) (fun _ ↦ 1)
    (fun _ ↦ hm) (fun _ ↦ zero_lt_one) (fun _ ↦ hγ_bar) (fun _ ↦ zero_lt_one)
  have havg : ∀ ℓ : ExtendedPairLink N M, ch.avgSnr ℓ = γ_bar := fun _ ↦ by
    dsimp [ch]
    rw [avgLinkSNR_def]
    ring
  have hchan := ch.prob_extOutageEvent_lt_approx hN hR
  have heq := ch.prob_extOutageEvent_iid_eq hM (m := m) (γ_bar := γ_bar)
    (fun _ ↦ rfl) havg R_t
  have happrox : extOutageApproxHetero N M ch.shape ch.avgSnr R_t =
      extOutageApproxIID N M m γ_bar R_t := by
    have hshape : ch.shape = fun _ ↦ m := canonicalNakagamiChannel_shape _ _ _ _ _ _ _ _
    have havg_fun : ch.avgSnr = fun _ ↦ γ_bar := funext havg
    rw [hshape, havg_fun, ← extOutageApprox_def, extOutageApprox_const_shape hN hM m γ_bar R_t]
  linarith

/-- High-SNR big-O decay `O(snr ^ (-(N * m)))` for `extOutageExactIID` when `1 ≤ N`, `1 ≤ M`,
`0 < m`, and `0 < R_t`. -/
theorem isBigO_extOutageExactIID {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    (fun snr ↦ extOutageExactIID N M (linkOutageProb m snr (snrThreshold R_t))) =O[Filter.atTop]
      (fun snr ↦ snr ^ (-((N : ℝ) * m))) := by
  have hbig := isBigO_extOutageApproxIID N M hm hR
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  have hle :
      (fun snr ↦ extOutageExactIID N M (linkOutageProb m snr (snrThreshold R_t))) =O[Filter.atTop]
        (fun snr ↦ extOutageApproxIID N M m snr R_t) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    set p := linkOutageProb m snr (snrThreshold R_t)
    have hp_pos : 0 < p := linkOutageProb_pos hm hsnr hth
    have hp_lt_one : p < 1 := linkOutageProb_lt_one hm snr (snrThreshold R_t)
    have hprod_lt : (1 - p) ^ M * (1 - p ^ N) < 1 := by
      have h1 : (1 - p) ^ M < 1 := pow_lt_one₀ (sub_nonneg.2 hp_lt_one.le) (by linarith)
        (by omega)
      have h2 : 1 - p ^ N ≤ 1 := by linarith [pow_nonneg hp_pos.le N]
      calc
        (1 - p) ^ M * (1 - p ^ N) ≤ (1 - p) ^ M * 1 :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.2 hp_lt_one.le) M)
        _ < 1 := by linarith
    have hexact_nonneg : 0 ≤ extOutageExactIID N M p := by
      rw [extOutageExactIID_def]
      exact mul_nonneg (pow_nonneg hp_pos.le (N - 1)) (by linarith)
    have hlt_approx : extOutageExactIID N M p < extOutageApproxIID N M m snr R_t :=
      extOutageExactIID_lt_approxIID hN hM hm hsnr hR
    have happrox_nonneg : 0 ≤ extOutageApproxIID N M m snr R_t := hexact_nonneg.trans hlt_approx.le
    rw [Real.norm_of_nonneg hexact_nonneg, Real.norm_of_nonneg happrox_nonneg, one_mul]
    exact hlt_approx.le
  exact hle.trans hbig

/-- High-SNR big-O decay `O(snr ^ (-(2 * m)))` for `twoPairOutageApproxIID` when `0 < m` and
`0 < R_t`. -/
theorem isBigO_twoPairOutageApproxIID {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    (fun snr ↦ twoPairOutageApproxIID m snr R_t) =O[Filter.atTop]
      (fun snr ↦ snr ^ (-(2 * m))) := by
  have h := isBigO_extOutageApproxIID 2 2 hm hR
  norm_num only [Nat.cast_ofNat] at h
  refine h.congr' (Eventually.of_forall fun snr ↦ ?_) EventuallyEq.rfl
  exact extOutageApproxIID_two_two m snr R_t

/-- High-SNR big-O decay `O(snr ^ (-(2 * m)))` for `twoPairOutageExactIID` when `0 < m` and
`0 < R_t`. -/
theorem isBigO_twoPairOutageExactIID {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    (fun snr ↦ twoPairOutageExactIID (linkOutageProb m snr (snrThreshold R_t))) =O[Filter.atTop]
      (fun snr ↦ snr ^ (-(2 * m))) := by
  have h := isBigO_extOutageExactIID (N := 2) (M := 2) (by decide) (by decide) hm hR
  norm_num only [Nat.cast_ofNat] at h
  refine h.congr' (Eventually.of_forall fun snr ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [extOutageExactIID_def, twoPairOutageExactIID_def]
  ring

/-! ### 3. Monotonicity in Target Rate and Average SNR -/

/-- Strict monotonicity of `extOutageExactIID N M` in the single-link outage probability `p` on
`Set.Icc 0 1` when `1 ≤ N` and `1 ≤ M`. -/
theorem strictMonoOn_extOutageExactIID {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    StrictMonoOn (extOutageExactIID N M) (Set.Icc 0 1) := by
  intro p hp q hq hlt
  rw [extOutageExactIID_def, extOutageExactIID_def]
  have hp0 : 0 ≤ p := hp.1
  have hp1 : p ≤ 1 := hp.2
  have hq0 : 0 ≤ q := hq.1
  have hq1 : q ≤ 1 := hq.2
  have hq_pos : 0 < q := hp0.trans_lt hlt
  have hN_ne : N ≠ 0 := by omega
  have hM_ne : M ≠ 0 := by omega
  have hpowN : p ^ N < q ^ N := pow_lt_pow_left₀ hlt hp0 hN_ne
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq1
  have h1p : 0 < 1 - p := sub_pos.2 (hlt.trans_le hq1)
  have hpowM : (1 - q) ^ M < (1 - p) ^ M := pow_lt_pow_left₀ (by linarith) h1q hM_ne
  have h1pN_pos : 0 < 1 - p ^ N := sub_pos.2 (hpowN.trans_le (pow_le_one₀ hq0 hq1))
  have h1qN_nonneg : 0 ≤ 1 - q ^ N := sub_nonneg.2 (pow_le_one₀ hq0 hq1)
  have hprod_lt : (1 - q) ^ M * (1 - q ^ N) < (1 - p) ^ M * (1 - p ^ N) := by
    calc
      (1 - q) ^ M * (1 - q ^ N) ≤ (1 - q) ^ M * (1 - p ^ N) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h1q M)
      _ < (1 - p) ^ M * (1 - p ^ N) := mul_lt_mul_of_pos_right hpowM h1pN_pos
  have hfac_lt : 1 - (1 - p) ^ M * (1 - p ^ N) < 1 - (1 - q) ^ M * (1 - q ^ N) := by linarith
  by_cases hp_zero : p = 0
  · subst hp_zero
    have h0N : (0 : ℝ) ^ N = 0 := zero_pow hN_ne
    rw [h0N]
    have hq_fac_pos : 0 < 1 - (1 - q) ^ M * (1 - q ^ N) := by
      have h1 : (1 - q) ^ M * (1 - q ^ N) < 1 * 1 := by
        calc
          (1 - q) ^ M * (1 - q ^ N) < (1 - 0) ^ M * (1 - 0 ^ N) := hprod_lt
          _ = 1 * 1 := by simp [h0N]
      linarith
    have hlhs : (0 : ℝ) ^ (N - 1) * (1 - (1 - 0) ^ M * (1 - 0)) = 0 := by ring
    rw [hlhs]
    exact mul_pos (pow_pos hq_pos (N - 1)) hq_fac_pos
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
    have hfac_pos : 0 < 1 - (1 - p) ^ M * (1 - p ^ N) := by
      have hprod_le : (1 - p) ^ M * (1 - p ^ N) < 1 := by
        have h1 : (1 - p) ^ M < 1 := pow_lt_one₀ h1p.le (by linarith) hM_ne
        calc
          (1 - p) ^ M * (1 - p ^ N) ≤ (1 - p) ^ M * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hp0 N]) (pow_nonneg h1p.le M)
          _ < 1 := by linarith
      linarith
    calc
      p ^ (N - 1) * (1 - (1 - p) ^ M * (1 - p ^ N))
          ≤ q ^ (N - 1) * (1 - (1 - p) ^ M * (1 - p ^ N)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hlt.le (N - 1)) hfac_pos.le
      _ < q ^ (N - 1) * (1 - (1 - q) ^ M * (1 - q ^ N)) :=
        mul_lt_mul_of_pos_left hfac_lt (pow_pos hq_pos (N - 1))

/-- Strict monotonicity of `twoPairOutageExactIID` in the single-link outage probability `p` on
`Set.Icc 0 1`. -/
theorem strictMonoOn_twoPairOutageExactIID :
    StrictMonoOn twoPairOutageExactIID (Set.Icc 0 1) := by
  intro p hp q hq hlt
  have h := strictMonoOn_extOutageExactIID (N := 2) (M := 2) (by decide) (by decide) hp hq hlt
  have heq : ∀ x : ℝ, extOutageExactIID 2 2 x = twoPairOutageExactIID x := fun x ↦ by
    rw [extOutageExactIID_def, twoPairOutageExactIID_def]
    ring
  simpa only [heq] using h

/-- Strict monotonicity of `twoPairOutageApproxIID` with respect to nonnegative target rate
`R_t ∈ Set.Ici 0` for `m > 0` and `γ_bar > 0`. -/
theorem strictMonoOn_twoPairOutageApproxIID_rate {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar) :
    StrictMonoOn (fun R_t : ℝ ↦ twoPairOutageApproxIID m γ_bar R_t) (Set.Ici 0) := by
  intro R1 hR1 R2 hR2 hlt
  have h := strictMonoOn_twoPairOutageApprox_rate hm hm hm hm hm
    hγ_bar hγ_bar hγ_bar hγ_bar hγ_bar hR1 hR2 hlt
  simpa only [twoPairOutageApprox_iid] using h

/-- Strict monotonicity of `twoPairOutageExactIID` with respect to nonnegative target rate
`R_t ∈ Set.Ici 0` for `m > 0` and `γ_bar > 0`. -/
theorem strictMonoOn_twoPairOutageExactIID_rate {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar) :
    StrictMonoOn
      (fun R_t : ℝ ↦ twoPairOutageExactIID (linkOutageProb m γ_bar (snrThreshold R_t)))
      (Set.Ici 0) := by
  intro R1 hR1 R2 hR2 hlt
  have hp1 : linkOutageProb m γ_bar (snrThreshold R1) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  have hp2 : linkOutageProb m γ_bar (snrThreshold R2) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  exact strictMonoOn_twoPairOutageExactIID hp1 hp2
    (strictMonoOn_linkOutageProb_rate hm hγ_bar hR1 hR2 hlt)

/-- Strict antitonicity of `twoPairOutageApproxIID` with respect to positive average SNR
`γ_bar ∈ Set.Ioi 0` for `m > 0` and `R_t > 0`. -/
theorem strictAntiOn_twoPairOutageApproxIID_snr {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    StrictAntiOn (fun γ_bar : ℝ ↦ twoPairOutageApproxIID m γ_bar R_t) (Set.Ioi 0) := by
  intro γ1 hγ1 γ2 hγ2 hlt
  dsimp only
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  set p1 := linkOutageProb m γ1 (snrThreshold R_t)
  set p2 := linkOutageProb m γ2 (snrThreshold R_t)
  have hp_lt : p2 < p1 := strictAntiOn_linkOutageProb_snr hm hth hγ1 hγ2 hlt
  have hp2_nonneg : 0 ≤ p2 := linkOutageProb_nonneg hm _ _
  have hp1_pos : 0 < p1 := by linarith
  have hdiff : 0 < (p1 - p2) * (2 * p1 + 2 * p2 + p1 ^ 2 + p1 * p2 + p2 ^ 2) := by
    have : 0 < p1 - p2 := sub_pos.2 hp_lt
    positivity
  rw [twoPairOutageApproxIID_def, twoPairOutageApproxIID_def]
  dsimp only
  change p2 ^ 2 * (2 + p2) < p1 ^ 2 * (2 + p1)
  linarith

/-- Strict antitonicity of `twoPairOutageExactIID` with respect to positive average SNR
`γ_bar ∈ Set.Ioi 0` for `m > 0` and `R_t > 0`. -/
theorem strictAntiOn_twoPairOutageExactIID_snr {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    StrictAntiOn
      (fun γ_bar : ℝ ↦ twoPairOutageExactIID (linkOutageProb m γ_bar (snrThreshold R_t)))
      (Set.Ioi 0) := by
  intro γ1 hγ1 γ2 hγ2 hlt
  have hp1 : linkOutageProb m γ1 (snrThreshold R_t) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  have hp2 : linkOutageProb m γ2 (snrThreshold R_t) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  exact strictMonoOn_twoPairOutageExactIID hp2 hp1
    (strictAntiOn_linkOutageProb_snr hm (snrThreshold_pos hR) hγ1 hγ2 hlt)

/-- Strict monotonicity of `extOutageApproxIID N M` with respect to nonnegative target rate
`R_t ∈ Set.Ici 0` for `1 ≤ N`, `1 ≤ M`, `m > 0`, and `γ_bar > 0`. -/
theorem strictMonoOn_extOutageApproxIID_rate {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar) :
    StrictMonoOn (fun R_t : ℝ ↦ extOutageApproxIID N M m γ_bar R_t) (Set.Ici 0) := by
  intro R1 hR1 R2 hR2 hlt
  dsimp only
  have hp_lt := strictMonoOn_linkOutageProb_rate hm hγ_bar hR1 hR2 hlt
  have hp1_nonneg : 0 ≤ linkOutageProb m γ_bar (snrThreshold R1) := linkOutageProb_nonneg hm _ _
  have hp2_pos : 0 < linkOutageProb m γ_bar (snrThreshold R2) := hp1_nonneg.trans_lt hp_lt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  rw [extOutageApproxIID_def, extOutageApproxIID_def]
  dsimp only
  have hpowN : (linkOutageProb m γ_bar (snrThreshold R1)) ^ N <
      (linkOutageProb m γ_bar (snrThreshold R2)) ^ N :=
    pow_lt_pow_left₀ hp_lt hp1_nonneg (by omega)
  have hpowN1 : (linkOutageProb m γ_bar (snrThreshold R1)) ^ (N - 1) ≤
      (linkOutageProb m γ_bar (snrThreshold R2)) ^ (N - 1) :=
    pow_le_pow_left₀ hp1_nonneg hp_lt.le (N - 1)
  exact mul_lt_mul_of_nonneg_of_pos hpowN (by linarith)
    (pow_nonneg hp1_nonneg N) (by linarith [pow_nonneg hp2_pos.le (N - 1)])

/-- Strict monotonicity of `extOutageExactIID N M` with respect to nonnegative target rate
`R_t ∈ Set.Ici 0` for `1 ≤ N`, `1 ≤ M`, `m > 0`, and `γ_bar > 0`. -/
theorem strictMonoOn_extOutageExactIID_rate {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m γ_bar : ℝ} (hm : 0 < m) (hγ_bar : 0 < γ_bar) :
    StrictMonoOn
      (fun R_t : ℝ ↦ extOutageExactIID N M (linkOutageProb m γ_bar (snrThreshold R_t)))
      (Set.Ici 0) := by
  intro R1 hR1 R2 hR2 hlt
  have hp1 : linkOutageProb m γ_bar (snrThreshold R1) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  have hp2 : linkOutageProb m γ_bar (snrThreshold R2) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  exact strictMonoOn_extOutageExactIID hN hM hp1 hp2
    (strictMonoOn_linkOutageProb_rate hm hγ_bar hR1 hR2 hlt)

/-- Strict antitonicity of `extOutageApproxIID N M` with respect to positive average SNR
`γ_bar ∈ Set.Ioi 0` for `1 ≤ N`, `1 ≤ M`, `m > 0`, and `R_t > 0`. -/
theorem strictAntiOn_extOutageApproxIID_snr {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    StrictAntiOn (fun γ_bar : ℝ ↦ extOutageApproxIID N M m γ_bar R_t) (Set.Ioi 0) := by
  intro γ1 hγ1 γ2 hγ2 hlt
  dsimp only
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  have hp_lt := strictAntiOn_linkOutageProb_snr hm hth hγ1 hγ2 hlt
  have hp2_nonneg : 0 ≤ linkOutageProb m γ2 (snrThreshold R_t) := linkOutageProb_nonneg hm _ _
  have hp1_pos : 0 < linkOutageProb m γ1 (snrThreshold R_t) := hp2_nonneg.trans_lt hp_lt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  rw [extOutageApproxIID_def, extOutageApproxIID_def]
  dsimp only
  have hpowN : (linkOutageProb m γ2 (snrThreshold R_t)) ^ N <
      (linkOutageProb m γ1 (snrThreshold R_t)) ^ N :=
    pow_lt_pow_left₀ hp_lt hp2_nonneg (by omega)
  have hpowN1 : (linkOutageProb m γ2 (snrThreshold R_t)) ^ (N - 1) ≤
      (linkOutageProb m γ1 (snrThreshold R_t)) ^ (N - 1) :=
    pow_le_pow_left₀ hp2_nonneg hp_lt.le (N - 1)
  exact mul_lt_mul_of_nonneg_of_pos hpowN (by linarith)
    (pow_nonneg hp2_nonneg N) (by linarith [pow_nonneg hp1_pos.le (N - 1)])

/-- Strict antitonicity of `extOutageExactIID N M` with respect to positive average SNR
`γ_bar ∈ Set.Ioi 0` for `1 ≤ N`, `1 ≤ M`, `m > 0`, and `R_t > 0`. -/
theorem strictAntiOn_extOutageExactIID_snr {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    StrictAntiOn
      (fun γ_bar : ℝ ↦ extOutageExactIID N M (linkOutageProb m γ_bar (snrThreshold R_t)))
      (Set.Ioi 0) := by
  intro γ1 hγ1 γ2 hγ2 hlt
  have hp1 : linkOutageProb m γ1 (snrThreshold R_t) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  have hp2 : linkOutageProb m γ2 (snrThreshold R_t) ∈ Set.Icc 0 1 :=
    ⟨linkOutageProb_nonneg hm _ _, (linkOutageProb_lt_one hm _ _).le⟩
  exact strictMonoOn_extOutageExactIID hN hM hp2 hp1
    (strictAntiOn_linkOutageProb_snr hm (snrThreshold_pos hR) hγ1 hγ2 hlt)

/-! ### 4. Link-Sensitivity Diversity and Outage Ordering -/

/-- Increasing the partner-direct shape parameter `m_S2D1` by `δ` strictly increases
`twoPairDiversityOrder` by `δ` for every choice of the remaining link shapes. -/
theorem twoPairDiversityOrder_add_direct
    (m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1 δ : ℝ) :
    twoPairDiversityOrder (m_S2D1 + δ) m_R2D1 m_R1R2 m_S1R1 m_S2R1 =
      twoPairDiversityOrder m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1 + δ := by
  rw [twoPairDiversityOrder_def, twoPairDiversityOrder_def]
  ring

/-- Whenever `min m_R2D1 m_R1R2 ≤ m_S1R1 + m_S2R1`, boosting the source-relay shape parameters
`m_S1R1` and `m_S2R1` by nonnegative increments `δ₁, δ₂ ≥ 0` leaves `twoPairDiversityOrder`
unchanged. -/
theorem twoPairDiversityOrder_add_sourceRelay_eq
    {m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1 δ₁ δ₂ : ℝ}
    (hmin : min m_R2D1 m_R1R2 ≤ m_S1R1 + m_S2R1) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    twoPairDiversityOrder m_S2D1 m_R2D1 m_R1R2 (m_S1R1 + δ₁) (m_S2R1 + δ₂) =
      twoPairDiversityOrder m_S2D1 m_R2D1 m_R1R2 m_S1R1 m_S2R1 := by
  rw [twoPairDiversityOrder_def, twoPairDiversityOrder_def]
  have h1 : min (min m_R2D1 m_R1R2) (m_S1R1 + m_S2R1) = min m_R2D1 m_R1R2 := min_eq_left hmin
  have h2 : min (min m_R2D1 m_R1R2) ((m_S1R1 + δ₁) + (m_S2R1 + δ₂)) = min m_R2D1 m_R1R2 :=
    min_eq_left (by linarith)
  rw [h1, h2]

/-- Exact diversity-order sensitivity comparison for the baseline `m = 2` vs boosted `m = 4`
link configurations: boosting `S_2 → D_1` raises the diversity order from `4` to `6`, whereas
boosting any single relay or source-relay link leaves the diversity order at `4`. -/
theorem twoPairDiversityOrder_fig5_values :
    twoPairDiversityOrder 2 2 2 2 2 = 4 ∧
      twoPairDiversityOrder 4 2 2 2 2 = 6 ∧
      twoPairDiversityOrder 2 4 2 2 2 = 4 ∧
      twoPairDiversityOrder 2 2 4 2 2 = 4 ∧
      twoPairDiversityOrder 2 2 2 4 2 = 4 ∧
      twoPairDiversityOrder 2 2 2 2 4 = 4 := by
  simp only [twoPairDiversityOrder_def]
  norm_num

/-- Strict ordering of union-sum two-pair outage probabilities when link average SNRs are boosted
from baseline `γ₀ > 0` to `γ₁ > γ₀` under common shape `m > 0` (with baseline link outage below
`1 / 2`): boosting `S_2 → D_1` outperforms boosting either relay link (`R_2 → D_1` or
`R_1 → R_2`), which outperforms boosting both source-relay links (`S_1 → R_1` and `S_2 → R_1`),
which in turn outperforms boosting a single source-relay link. -/
theorem twoPairOutageApprox_boost_ordering {m γ₀ γ₁ R_t : ℝ}
    (hm : 0 < m) (hγ₀ : 0 < γ₀) (hγ_lt : γ₀ < γ₁) (hR : 0 < R_t)
    (hp₀_half : linkOutageProb m γ₀ (snrThreshold R_t) ≤ 1 / 2) :
    twoPairOutageApprox m m m m m γ₁ γ₀ γ₀ γ₀ γ₀ R_t <
      twoPairOutageApprox m m m m m γ₀ γ₁ γ₀ γ₀ γ₀ R_t ∧
    twoPairOutageApprox m m m m m γ₀ γ₁ γ₀ γ₀ γ₀ R_t =
      twoPairOutageApprox m m m m m γ₀ γ₀ γ₁ γ₀ γ₀ R_t ∧
    twoPairOutageApprox m m m m m γ₀ γ₀ γ₁ γ₀ γ₀ R_t <
      twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₁ γ₁ R_t ∧
    twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₁ γ₁ R_t <
      twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₁ γ₀ R_t ∧
    twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₁ γ₀ R_t =
      twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₀ γ₁ R_t := by
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  set p₀ := linkOutageProb m γ₀ (snrThreshold R_t)
  set p₁ := linkOutageProb m γ₁ (snrThreshold R_t)
  have hγ₁ : 0 < γ₁ := hγ₀.trans hγ_lt
  have hp₀_pos : 0 < p₀ := linkOutageProb_pos hm hγ₀ hth
  have hp₁_pos : 0 < p₁ := linkOutageProb_pos hm hγ₁ hth
  have hp_lt : p₁ < p₀ := strictAntiOn_linkOutageProb_snr hm hth hγ₀ hγ₁ hγ_lt
  have hsum : p₀ + p₁ < 1 := by linarith
  have hdir : twoPairOutageApprox m m m m m γ₁ γ₀ γ₀ γ₀ γ₀ R_t = boostDirectApprox p₀ p₁ := by
    rw [twoPairOutageApprox_def, twoPairOutageApproxThresh_def, boostDirectApprox_def]
    ring
  have hrel1 : twoPairOutageApprox m m m m m γ₀ γ₁ γ₀ γ₀ γ₀ R_t = boostRelayApprox p₀ p₁ := by
    rw [twoPairOutageApprox_def, twoPairOutageApproxThresh_def, boostRelayApprox_def]
    ring
  have hrel2 : twoPairOutageApprox m m m m m γ₀ γ₀ γ₁ γ₀ γ₀ R_t = boostRelayApprox p₀ p₁ := by
    rw [twoPairOutageApprox_def, twoPairOutageApproxThresh_def, boostRelayApprox_def]
    ring
  have hsrc_both : twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₁ γ₁ R_t =
      boostSourceRelayApprox p₀ p₁ := by
    rw [twoPairOutageApprox_def, twoPairOutageApproxThresh_def, boostSourceRelayApprox_def]
    ring
  have hsrc_eq : twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₁ γ₀ R_t =
      twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₀ γ₁ R_t := by
    rw [twoPairOutageApprox_def, twoPairOutageApprox_def,
      twoPairOutageApproxThresh_def, twoPairOutageApproxThresh_def]
    ring
  have hboth_lt_single : boostSourceRelayApprox p₀ p₁ <
      twoPairOutageApprox m m m m m γ₀ γ₀ γ₀ γ₁ γ₀ R_t := by
    rw [boostSourceRelayApprox_def, twoPairOutageApprox_def, twoPairOutageApproxThresh_def]
    have hdiff : p₀ * (p₀ + p₀ + p₁ * p₀) - p₀ * (2 * p₀ + p₁ ^ 2) =
        p₀ * p₁ * (p₀ - p₁) := by ring
    have hpos : 0 < p₀ * p₁ * (p₀ - p₁) :=
      mul_pos (mul_pos hp₀_pos hp₁_pos) (sub_pos.2 hp_lt)
    linarith
  rw [hdir, hrel1, hrel2, hsrc_both, ← hsrc_eq]
  exact ⟨boostDirectApprox_lt_boostRelayApprox hp₀_pos hp₁_pos hp_lt, rfl,
    boostRelayApprox_lt_boostSourceRelayApprox hp_lt hp₀_pos hsum, hboth_lt_single, rfl⟩

/-- Strict ordering of exact inclusion-exclusion two-pair outage probabilities when link average
SNRs are boosted from baseline `γ₀ > 0` to `γ₁ > γ₀` under common shape `m > 0` (with baseline
link outage below `1 / 2`). -/
theorem twoPairOutageExact_boost_ordering {m γ₀ γ₁ R_t : ℝ}
    (hm : 0 < m) (hγ₀ : 0 < γ₀) (hγ_lt : γ₀ < γ₁) (hR : 0 < R_t)
    (hp₀_half : linkOutageProb m γ₀ (snrThreshold R_t) ≤ 1 / 2) :
    let p₀ := linkOutageProb m γ₀ (snrThreshold R_t)
    let p₁ := linkOutageProb m γ₁ (snrThreshold R_t)
    twoPairOutageExact p₁ p₀ p₀ p₀ p₀ < twoPairOutageExact p₀ p₁ p₀ p₀ p₀ ∧
      twoPairOutageExact p₀ p₁ p₀ p₀ p₀ = twoPairOutageExact p₀ p₀ p₁ p₀ p₀ ∧
      twoPairOutageExact p₀ p₀ p₁ p₀ p₀ < twoPairOutageExact p₀ p₀ p₀ p₁ p₁ ∧
      twoPairOutageExact p₀ p₀ p₀ p₁ p₁ < twoPairOutageExact p₀ p₀ p₀ p₁ p₀ ∧
      twoPairOutageExact p₀ p₀ p₀ p₁ p₀ = twoPairOutageExact p₀ p₀ p₀ p₀ p₁ := by
  dsimp only
  have hth : 0 < snrThreshold R_t := snrThreshold_pos hR
  set p₀ := linkOutageProb m γ₀ (snrThreshold R_t)
  set p₁ := linkOutageProb m γ₁ (snrThreshold R_t)
  have hγ₁ : 0 < γ₁ := hγ₀.trans hγ_lt
  have hp₀_pos : 0 < p₀ := linkOutageProb_pos hm hγ₀ hth
  have hp₀_lt_one : p₀ < 1 := linkOutageProb_lt_one hm γ₀ (snrThreshold R_t)
  have hp₁_pos : 0 < p₁ := linkOutageProb_pos hm hγ₁ hth
  have hp_lt : p₁ < p₀ := strictAntiOn_linkOutageProb_snr hm hth hγ₀ hγ₁ hγ_lt
  have hsum : p₀ + p₁ < 1 := by linarith
  have hdir : twoPairOutageExact p₁ p₀ p₀ p₀ p₀ = boostDirectExact p₀ p₁ := by
    rw [twoPairOutageExact_def, boostDirectExact_def]
    ring
  have hrel1 : twoPairOutageExact p₀ p₁ p₀ p₀ p₀ = boostRelayExact p₀ p₁ := by
    rw [twoPairOutageExact_def, boostRelayExact_def]
    ring
  have hrel2 : twoPairOutageExact p₀ p₀ p₁ p₀ p₀ = boostRelayExact p₀ p₁ := by
    rw [twoPairOutageExact_def, boostRelayExact_def]
    ring
  have hsrc_both : twoPairOutageExact p₀ p₀ p₀ p₁ p₁ = boostSourceRelayExact p₀ p₁ := by
    rw [twoPairOutageExact_def, boostSourceRelayExact_def]
    ring
  have hsrc_eq : twoPairOutageExact p₀ p₀ p₀ p₁ p₀ = twoPairOutageExact p₀ p₀ p₀ p₀ p₁ := by
    rw [twoPairOutageExact_def, twoPairOutageExact_def]
    ring
  have hboth_lt_single : boostSourceRelayExact p₀ p₁ < twoPairOutageExact p₀ p₀ p₀ p₁ p₀ := by
    rw [boostSourceRelayExact_def, twoPairOutageExact_def]
    have hdiff : p₀ * (1 - (1 - p₀) * (1 - p₀) * (1 - p₁ * p₀)) -
        p₀ * (1 - (1 - p₀) ^ 2 * (1 - p₁ ^ 2)) =
        p₀ * (1 - p₀) ^ 2 * p₁ * (p₀ - p₁) := by ring
    have hpos : 0 < p₀ * (1 - p₀) ^ 2 * p₁ * (p₀ - p₁) :=
      mul_pos (mul_pos (mul_pos hp₀_pos (sq_pos_of_pos (sub_pos.2 hp₀_lt_one))) hp₁_pos)
        (sub_pos.2 hp_lt)
    linarith
  rw [hdir, hrel1, hrel2, hsrc_both, ← hsrc_eq]
  exact ⟨boostDirectExact_lt_boostRelayExact hp₁_pos hp_lt hp₀_lt_one, rfl,
    boostRelayExact_lt_boostSourceRelayExact hp₁_pos hp_lt hp₀_lt_one hsum, hboth_lt_single, rfl⟩

end Papers.arxiv_2406_08781

end
