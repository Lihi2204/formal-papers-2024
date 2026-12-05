module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Barbieri, Kamilla Rekvényi,
   "Elementary proofs of the diameter bounds for the power graphs", arXiv:2411.05429,
   https://arxiv.org/abs/2411.05429. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05429.PowerGraphFiltration

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Diameter Bound for the Complement of the Power Graph

This module completes the formalization of Section 3 and Corollary 2 of
Marco Barbieri and Kamilla Rekvényi, *Elementary proofs of the diameter bounds for the power graphs*
(`arXiv:2411.05429v1`, `main.tex`, lines 77–79 and 114–124),
proving that for every finite group `G`, the complement `(Group.powerGraph G)ᶜ` restricted to its
non-isolated vertices (`Group.nonIsolatedPowerGraphCompl G`) is preconnected (and connected
precisely when `G` is not a cyclic `p`-group) with extended and finite diameter at most `3`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2411_05429.mem_zpowers_of_mem_cyc_of_max_orderOf`,
  `Papers.arxiv_2411_05429.powerGraph_compl_adj_iff_of_mem_cyc`,
  `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_three_of_not_isCyclic`.
- `Papers.arxiv_2411_05429.ediam_nonIsolatedPowerGraphCompl_le_three`,
  `Papers.arxiv_2411_05429.diam_nonIsolatedPowerGraphCompl_le_three`,
  `Papers.arxiv_2411_05429.preconnected_nonIsolatedPowerGraphCompl`,
  `Papers.arxiv_2411_05429.connected_nonIsolatedPowerGraphCompl`,
  `Papers.arxiv_2411_05429.connected_nonIsolatedPowerGraphCompl_iff`,
  `Papers.arxiv_2411_05429.reachable_and_edist_le_three_powerGraph_compl`,
  `Papers.arxiv_2411_05429.connected_and_ediam_le_three_powerGraph_compl_zmod_six`.
-/

public section

namespace Papers.arxiv_2411_05429

/-! ### Private Arithmetic, Walk, and $p$-Part Decomposition Helpers -/

section PrivateHelpers

private lemma edist_le_three_of_adj_adj {V : Type*} {Γ : SimpleGraph V} {u x v : V}
    (h₁ : Γ.Adj u x) (h₂ : Γ.Adj x v) : Γ.edist u v ≤ 3 :=
  (SimpleGraph.edist_le (.cons h₁ (.cons h₂ .nil))).trans
    (show ((2 : ℕ) : ℕ∞) ≤ 3 by decide)

private lemma edist_le_three_of_adj_adj_adj {V : Type*} {Γ : SimpleGraph V} {u x y v : V}
    (h₁ : Γ.Adj u x) (h₂ : Γ.Adj x y) (h₃ : Γ.Adj y v) : Γ.edist u v ≤ 3 :=
  SimpleGraph.edist_le (.cons h₁ (.cons h₂ (.cons h₃ .nil)))

private lemma one_lt_orderOf_of_ne_one {G : Type*} [Group G] [Finite G] {x : G} (hx : x ≠ 1) :
    1 < orderOf x :=
  Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨(orderOf_pos x).ne', fun h1 ↦ hx (orderOf_eq_one_iff.mp h1)⟩

private lemma exists_notMem_zpowers_of_not_isCyclic {G : Type*} [Group G]
    (hncyc : ¬ IsCyclic G) (g : G) : ∃ h : G, h ∉ Subgroup.zpowers g := by
  by_contra hall
  push Not at hall
  exact hncyc ⟨g, fun x ↦ Subgroup.mem_zpowers_iff.mp (hall x)⟩

private lemma orderOf_dvd_of_mem_zpowers {G : Type*} [Group G] {u v : G}
    (h : u ∈ Subgroup.zpowers v) : orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

private lemma mem_zpowers_iff_orderOf_dvd_of_isCyclic {C : Type*} [Group C] [Finite C]
    [IsCyclic C] {u v : C} : u ∈ Subgroup.zpowers v ↔ orderOf u ∣ orderOf v := by
  refine ⟨orderOf_dvd_of_mem_zpowers, fun hdvd ↦ ?_⟩
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hsub : (Subgroup.zpowers v : Set C).toFinset ⊆
      Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1) := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.mp ha))⟩
  have hcard : (Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1)).card ≤
      (Subgroup.zpowers v : Set C).toFinset.card :=
    (IsCyclic.card_pow_eq_one_le (orderOf_pos v)).trans_eq <|
      (Nat.card_zpowers v).symm.trans <| by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
        exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  exact Set.mem_toFinset.mp (heq ▸ hu)

private lemma zpowers_eq_of_mem_and_orderOf_eq {G : Type*} [Group G] [Finite G] {x y v : G}
    (hx : x ∈ Subgroup.zpowers v) (hy : y ∈ Subgroup.zpowers v) (hord : orderOf x = orderOf y) :
    Subgroup.zpowers x = Subgroup.zpowers y := by
  let K : Subgroup G := Subgroup.zpowers v
  have : IsCyclic K := Subgroup.isCyclic_zpowers v
  let xK : K := ⟨x, hx⟩
  let yK : K := ⟨y, hy⟩
  have hordK : orderOf xK = orderOf yK := by
    rw [← Subgroup.orderOf_coe xK, ← Subgroup.orderOf_coe yK, hord]
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_iff_orderOf_dvd_of_isCyclic.mpr hordK.dvd)
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_iff_orderOf_dvd_of_isCyclic.mpr hordK.symm.dvd)
  exact le_antisymm
    (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨s, congrArg Subtype.val hs⟩))
    (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨t, congrArg Subtype.val ht⟩))

private lemma zpowers_eq_of_mem_zpowers_of_orderOf_eq {G : Type*} [Group G] [Finite G] {g v : G}
    (hv : v ∈ Subgroup.zpowers g) (hord : orderOf v = orderOf g) :
    Subgroup.zpowers v = Subgroup.zpowers g :=
  zpowers_eq_of_mem_and_orderOf_eq hv (Subgroup.mem_zpowers g) hord

private lemma not_dvd_pow_of_prime_ne {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ k :=
  fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma pPart_decomposition {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (x : G) :
    let e := (orderOf x).factorization p
    let N := orderOf x / p ^ e
    orderOf (x ^ N) = p ^ e ∧ orderOf (x ^ p ^ e) = N ∧ ¬ p ∣ N ∧ p ^ e * N = orderOf x ∧
      ∀ H : Subgroup G, x ^ N ∈ H → x ^ p ^ e ∈ H → x ∈ H := by
  intro e N
  have hx_ne : orderOf x ≠ 0 := (orderOf_pos x).ne'
  have hpe_dvd : p ^ e ∣ orderOf x := Nat.ordProj_dvd (orderOf x) p
  have hmul : p ^ e * N = orderOf x := Nat.mul_div_cancel' hpe_dvd
  have hndvd : ¬ p ∣ N := Nat.not_dvd_ordCompl hp hx_ne
  have hord_p : orderOf (x ^ N) = p ^ e := orderOf_pow_orderOf_div hx_ne hpe_dvd
  have hord_p' : orderOf (x ^ p ^ e) = N :=
    Nat.div_div_self hpe_dvd hx_ne ▸ orderOf_pow_orderOf_div hx_ne (Nat.div_dvd_of_dvd hpe_dvd)
  refine ⟨hord_p, hord_p', hndvd, hmul, fun H h1 h2 ↦ ?_⟩
  have hcop : (p ^ e).Coprime N := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  let a : ℤ := Nat.gcdA (p ^ e) N
  let b : ℤ := Nat.gcdB (p ^ e) N
  have hbez : (1 : ℤ) = ((p ^ e : ℕ) : ℤ) * a + (N : ℤ) * b := by
    rw [← Int.ofNat_one, ← hcop.gcd_eq_one]
    exact Nat.gcd_eq_gcd_ab (p ^ e) N
  have hx_eq : x = (x ^ p ^ e) ^ a * (x ^ N) ^ b := by
    conv_lhs =>
      rw [← zpow_one x, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact hx_eq ▸ H.mul_mem (H.zpow_mem h2 a) (H.zpow_mem h1 b)

private lemma powerGraph_compl_adj_subgroup_of_adj {G : Type*} [Group G] {H : Subgroup G}
    {x y : H} (hadj : ((Group.powerGraph G)ᶜ).Adj x.1 y.1) :
    ((Group.powerGraph H)ᶜ).Adj x y := by
  rw [SimpleGraph.compl_adj, Group.powerGraph_adj] at hadj ⊢
  refine ⟨fun hEq ↦ hadj.1 (congrArg Subtype.val hEq), fun ⟨_, h⟩ ↦ hadj.2 ⟨hadj.1, ?_⟩⟩
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩)
  · exact Or.inr (Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩)

private lemma powerGraph_compl_adj_of_max_orderOf_eq {G : Type*} [Group G] [Finite G] {g v h : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) (hv_pow : v ∈ Subgroup.zpowers g)
    (hv_ord : orderOf v = orderOf g) (hh : h ∉ Subgroup.zpowers g) :
    ((Group.powerGraph G)ᶜ).Adj h v :=
  enhancedPowerGraph_compl_le_powerGraph_compl
    (enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers
      (fun x ↦ (hg x).trans_eq hv_ord.symm)
      ((zpowers_eq_of_mem_zpowers_of_orderOf_eq hv_pow hv_ord).symm ▸ hh))

end PrivateHelpers

/-! ### 1. Non-Cyclic Finite Groups -/

section NonCyclicGroups

/-- In a finite group `G`, every element of `Group.cyc G` belongs to `Subgroup.zpowers g` for any
element `g` of maximum order. -/
theorem mem_zpowers_of_mem_cyc_of_max_orderOf {G : Type*} [Group G] [Finite G] {g u : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) (hu : u ∈ Group.cyc G) : u ∈ Subgroup.zpowers g :=
  mem_zpowers_of_not_isNonIsolatedInEnhancedPowerGraphCompl hg
    (Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc.not.mpr (not_not.mpr hu))

/-- For `u ∈ Group.cyc G` in a finite group `G` and any `x : G`, `u` and `x` are adjacent in
`(Group.powerGraph G)ᶜ` if and only if neither of their orders divides the other. -/
theorem powerGraph_compl_adj_iff_of_mem_cyc {G : Type*} [Group G] [Finite G] {u x : G}
    (hu : u ∈ Group.cyc G) :
    ((Group.powerGraph G)ᶜ).Adj u x ↔ ¬ orderOf u ∣ orderOf x ∧ ¬ orderOf x ∣ orderOf u := by
  let C : Subgroup G := Subgroup.closure ({u, x} : Set G)
  have : IsCyclic C := Group.mem_cyc_iff.mp hu x
  let uC : C := ⟨u, Subgroup.subset_closure (by simp)⟩
  let xC : C := ⟨x, Subgroup.subset_closure (by simp)⟩
  refine ⟨fun hadj ↦ ?_, fun ⟨h1, h2⟩ ↦ powerGraph_compl_adj_of_not_orderOf_dvd h1 h2⟩
  have hadjC : ((Group.powerGraph C)ᶜ).Adj uC xC := powerGraph_compl_adj_subgroup_of_adj hadj
  rw [SimpleGraph.compl_adj, Group.powerGraph_adj] at hadjC
  rw [Subgroup.orderOf_coe uC, Subgroup.orderOf_coe xC]
  exact ⟨fun h1 ↦ hadjC.2 ⟨hadjC.1, Or.inl (mem_zpowers_iff_orderOf_dvd_of_isCyclic.mpr h1)⟩,
    fun h2 ↦ hadjC.2 ⟨hadjC.1, Or.inr (mem_zpowers_iff_orderOf_dvd_of_isCyclic.mpr h2)⟩⟩

private lemma edist_caseI_of_mem_cyc {G : Type*} [Group G] [Finite G] {g u v h : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) (hu_pow : u ∈ Subgroup.zpowers g)
    (hu_gt1 : 1 < orderOf u) (hu_lt : orderOf u < orderOf g)
    (hu_ni : Group.IsNonIsolatedInPowerGraphCompl u)
    (hu_iso : ¬ Group.IsNonIsolatedInEnhancedPowerGraphCompl u)
    (hv_ni : Group.IsNonIsolatedInPowerGraphCompl v)
    (hh_notMem : h ∉ Subgroup.zpowers g) (hadj_uh : ((Group.powerGraph G)ᶜ).Adj u h) :
    ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  have hadj_hg : ((Group.powerGraph G)ᶜ).Adj h g :=
    enhancedPowerGraph_compl_le_powerGraph_compl
      (enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hh_notMem)
  by_cases hv_pow : v ∈ Subgroup.zpowers g
  · by_cases hv_ord : orderOf v = orderOf g
    · exact edist_le_three_of_adj_adj hadj_uh
        (powerGraph_compl_adj_of_max_orderOf_eq hg hv_pow hv_ord hh_notMem)
    · have hv_gt1 : 1 < orderOf v := one_lt_orderOf_of_ne_one hv_ni.ne_one
      have hv_lt : orderOf v < orderOf g := lt_of_le_of_ne (hg v) hv_ord
      by_cases hpp : IsPrimePow (orderOf g)
      · obtain ⟨p, k, hp, -, hpk⟩ := (isPrimePow_nat_iff (orderOf g)).mp hpp
        have hnot_pg : ¬ IsPGroup p G := fun hP ↦
          hu_iso ((Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup hp hP).mpr hu_ni)
        have hex_r : ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ Nat.card G := by
          set e := (Nat.card G).factorization p
          set M := Nat.card G / p ^ e
          have hmul : p ^ e * M = Nat.card G :=
            Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card G) p)
          have hndvd : ¬ p ∣ M := Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
          have hM_ne1 : M ≠ 1 := fun h1 ↦
            hnot_pg (IsPGroup.of_card (by rw [← hmul, h1, mul_one]))
          exact ⟨M.minFac, Nat.minFac_prime hM_ne1, fun hEq ↦ hndvd (hEq ▸ Nat.minFac_dvd M),
            (Nat.minFac_dvd M).trans ⟨p ^ e, by rw [mul_comm, hmul]⟩⟩
        obtain ⟨r, hr, hrp, hr_card⟩ := hex_r
        have : Fact r.Prime := ⟨hr⟩
        obtain ⟨zr, hzr⟩ := exists_prime_orderOf_dvd_card' (G := G) r hr_card
        have adj_zr_of_mem : ∀ {x : G}, x ∈ Subgroup.zpowers g → 1 < orderOf x →
            ((Group.powerGraph G)ᶜ).Adj x zr := fun hx hx_gt ↦ by
          obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp (hpk ▸ orderOf_dvd_of_mem_zpowers hx)
          have he_ne : e ≠ 0 := fun h0 ↦ hx_gt.ne' (by rw [he, h0, pow_zero])
          exact powerGraph_compl_adj_of_prime_pow_orders hp hr hrp.symm he_ne one_ne_zero
            he (hzr.trans (pow_one r).symm)
        exact edist_le_three_of_adj_adj (adj_zr_of_mem hu_pow hu_gt1)
          (adj_zr_of_mem hv_pow hv_gt1).symm
      · exact edist_powerGraph_compl_le_three_of_mem_zpowers_of_not_isPrimePow
          hu_pow hv_pow hu_gt1 hu_lt hv_gt1 hv_lt hpp
  · have hadj_gv : ((Group.powerGraph G)ᶜ).Adj g v :=
      (enhancedPowerGraph_compl_le_powerGraph_compl
        (enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hv_pow)).symm
    exact edist_le_three_of_adj_adj_adj hadj_uh hadj_hg hadj_gv

private lemma edist_caseII_of_mem_cyc {G : Type*} [Group G] [Finite G] {g u v : G}
    (hncyc : ¬ IsCyclic G) (hg : ∀ x : G, orderOf x ≤ orderOf g)
    (hu_pow : u ∈ Subgroup.zpowers g) (hu_gt1 : 1 < orderOf u)
    (hu_ni : Group.IsNonIsolatedInPowerGraphCompl u)
    (hv_ni : Group.IsNonIsolatedInPowerGraphCompl v)
    (hno_out : ∀ h : G, h ∉ Subgroup.zpowers g → ¬ ((Group.powerGraph G)ᶜ).Adj u h) :
    ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  obtain ⟨h₀, hh₀_notMem⟩ := exists_notMem_zpowers_of_not_isCyclic hncyc g
  have hu_lt : orderOf u < orderOf g := lt_of_le_of_ne (hg u) fun hEq ↦
    hno_out h₀ hh₀_notMem
      (powerGraph_compl_adj_of_max_orderOf_eq hg hu_pow hEq hh₀_notMem).symm
  have hu_mem_all : ∀ h : G, h ∉ Subgroup.zpowers g → u ∈ Subgroup.zpowers h := fun h hh ↦ by
    have hadj_p : (Group.powerGraph G).Adj u h := by
      by_contra hnot
      exact hno_out h hh (((Group.powerGraph G).compl_adj u h).mpr
        ⟨fun hEq ↦ hh (hEq ▸ hu_pow), hnot⟩)
    exact (Group.powerGraph_adj.mp hadj_p).2.resolve_right
      fun hhu ↦ hh ((Subgroup.zpowers_le.mpr hu_pow) hhu)
  set p := (orderOf u).minFac
  have hp : p.Prime := Nat.minFac_prime hu_gt1.ne'
  have hpu : p ∣ orderOf u := Nat.minFac_dvd (orderOf u)
  have hpart_out : ∀ h : G, h ∉ Subgroup.zpowers g →
      h ^ (p ^ (orderOf h).factorization p) ∈ Subgroup.zpowers g ∧
      h ^ (orderOf h / p ^ (orderOf h).factorization p) ∉ Subgroup.zpowers g := fun h hh ↦ by
    obtain ⟨-, hord_p', hndvd, -, hbez⟩ := pPart_decomposition hp h
    have hp'_mem : h ^ (p ^ (orderOf h).factorization p) ∈ Subgroup.zpowers g := by
      by_contra hnot
      exact hndvd (hord_p' ▸ hpu.trans (orderOf_dvd_of_mem_zpowers (hu_mem_all _ hnot)))
    exact ⟨hp'_mem, fun hp_mem ↦ hh (hbez (Subgroup.zpowers g) hp_mem hp'_mem)⟩
  obtain ⟨h0_ord_p, -, -, -, -⟩ := pPart_decomposition hp h₀
  set h₀p := h₀ ^ (orderOf h₀ / p ^ (orderOf h₀).factorization p)
  have hh₀p_notMem : h₀p ∉ Subgroup.zpowers g := (hpart_out h₀ hh₀_notMem).2
  obtain ⟨e, he_le_e0, hu_ord⟩ := (Nat.dvd_prime_pow hp).mp
    (h0_ord_p ▸ orderOf_dvd_of_mem_zpowers (hu_mem_all h₀p hh₀p_notMem))
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 ↦ hu_gt1.ne' (by rw [hu_ord, h0, pow_zero])
  set m := (orderOf g).factorization p
  set M := orderOf g / p ^ m
  have hmul_g : p ^ m * M = orderOf g := Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf g) p)
  have hndvd_M : ¬ p ∣ M := Nat.not_dvd_ordCompl hp (orderOf_pos g).ne'
  have hm_pos : 0 < m :=
    (hp.pow_dvd_iff_le_factorization (orderOf_pos g).ne').mp
      (by rw [pow_one]; exact hpu.trans (orderOf_dvd_of_mem_zpowers hu_pow))
  have hM_ne1 : M ≠ 1 := fun h1 ↦ by
    obtain ⟨w, huw⟩ := Group.isNonIsolatedInPowerGraphCompl_def.mp hu_ni
    have hw_pow : w ∈ Subgroup.zpowers g := by by_contra hw_out; exact hno_out w hw_out huw
    have : IsCyclic (Subgroup.zpowers g) := Subgroup.isCyclic_zpowers g
    have hcard_zpg : Nat.card (Subgroup.zpowers g) = p ^ m := by
      rw [Nat.card_zpowers, ← hmul_g, h1, mul_one]
    have hbot := powerGraph_compl_eq_bot_of_isCyclic_card_prime_pow
      (C := Subgroup.zpowers g) hp hcard_zpg
    have hadj_sub : ((Group.powerGraph (Subgroup.zpowers g))ᶜ).Adj ⟨u, hu_pow⟩ ⟨w, hw_pow⟩ :=
      powerGraph_compl_adj_subgroup_of_adj huw
    rw [hbot] at hadj_sub
    exact hadj_sub
  have hM_gt1 : 1 < M := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨fun h0 ↦ (orderOf_pos g).ne' (by rw [← hmul_g, h0, mul_zero]), hM_ne1⟩
  set r := M.minFac
  have hr : r.Prime := Nat.minFac_prime hM_ne1
  have hrM : r ∣ M := Nat.minFac_dvd M
  have hrp : r ≠ p := fun hEq ↦ hndvd_M (hEq ▸ hrM)
  have hrg : r ∣ orderOf g := hrM.trans ⟨p ^ m, by rw [mul_comm, hmul_g]⟩
  have hnot_pp_g : ¬ IsPrimePow (orderOf g) := fun hpp ↦ by
    obtain ⟨q, t, hq, -, hqt⟩ := (isPrimePow_nat_iff (orderOf g)).mp hpp
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp
      (hp.dvd_of_dvd_pow (hqt ▸ hpu.trans (orderOf_dvd_of_mem_zpowers hu_pow)))
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow (hqt ▸ hrg))
    exact hrp (hrq.trans hpq.symm)
  set yr := g ^ (orderOf g / r)
  have hyr_ord : orderOf yr = r := orderOf_pow_orderOf_div (orderOf_pos g).ne' hrg
  have hadj_uyr : ((Group.powerGraph G)ᶜ).Adj u yr :=
    powerGraph_compl_adj_of_prime_pow_orders hp hr hrp.symm he_pos.ne' one_ne_zero hu_ord
      (hyr_ord.trans (pow_one r).symm)
  by_cases hv_pow : v ∈ Subgroup.zpowers g
  · by_cases hv_ord : orderOf v = orderOf g
    · have hadj_yrh0p : ((Group.powerGraph G)ᶜ).Adj yr h₀p :=
        powerGraph_compl_adj_of_prime_pow_orders hr hp hrp one_ne_zero
          (lt_of_lt_of_le he_pos he_le_e0).ne' (hyr_ord.trans (pow_one r).symm) h0_ord_p
      exact edist_le_three_of_adj_adj_adj hadj_uyr hadj_yrh0p
        (powerGraph_compl_adj_of_max_orderOf_eq hg hv_pow hv_ord hh₀p_notMem)
    · exact edist_powerGraph_compl_le_three_of_mem_zpowers_of_not_isPrimePow
        hu_pow hv_pow hu_gt1 hu_lt (one_lt_orderOf_of_ne_one hv_ni.ne_one)
        (lt_of_le_of_ne (hg v) hv_ord) hnot_pp_g
  · obtain ⟨hv_ord_p_raw, -, hndvd_N_raw, hmul_v_raw, -⟩ := pPart_decomposition hp v
    set k := (orderOf v).factorization p
    set N := orderOf v / p ^ k
    have hv_ord_p : orderOf (v ^ N) = p ^ k := hv_ord_p_raw
    have hndvd_N : ¬ p ∣ N := hndvd_N_raw
    have hmul_v : p ^ k * N = orderOf v := hmul_v_raw
    have hvp_notMem : v ^ N ∉ Subgroup.zpowers g := (hpart_out v hv_pow).2
    by_cases hkm : k ≤ m
    · set gp := g ^ M
      have hgp_pow : gp ∈ Subgroup.zpowers g := pow_mem (Subgroup.mem_zpowers g) M
      have hgp_ord : orderOf gp = p ^ m :=
        orderOf_pow_orderOf_div (orderOf_pos g).ne' (Nat.ordProj_dvd (orderOf g) p)
      have hadj_yrgp : ((Group.powerGraph G)ᶜ).Adj yr gp :=
        powerGraph_compl_adj_of_prime_pow_orders hr hp hrp one_ne_zero hm_pos.ne'
          (hyr_ord.trans (pow_one r).symm) hgp_ord
      have hadj_gpv : ((Group.powerGraph G)ᶜ).Adj gp v := by
        rw [SimpleGraph.compl_adj, Group.powerGraph_adj]
        refine ⟨fun hEq ↦ hv_pow (hEq ▸ hgp_pow), fun ⟨_, h⟩ ↦ ?_⟩
        rcases h with hgpv | hvgp
        · have hdvd : p ^ m ∣ p ^ k * N := by
            rw [← hgp_ord, hmul_v]; exact orderOf_dvd_of_mem_zpowers hgpv
          have hcop : (p ^ m).Coprime N := (hp.coprime_iff_not_dvd.mpr hndvd_N).pow_left m
          have hkeq : k = m := le_antisymm hkm
            ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop.dvd_of_dvd_mul_right hdvd))
          have hzpow_eq : Subgroup.zpowers (v ^ N) = Subgroup.zpowers gp :=
            zpowers_eq_of_mem_and_orderOf_eq (pow_mem (Subgroup.mem_zpowers v) N) hgpv
              (by rw [hv_ord_p, hgp_ord, hkeq])
          exact hvp_notMem ((Subgroup.zpowers_le.mpr hgp_pow)
            (hzpow_eq ▸ Subgroup.mem_zpowers (v ^ N)))
        · exact hv_pow ((Subgroup.zpowers_le.mpr hgp_pow) hvgp)
      exact edist_le_three_of_adj_adj_adj hadj_uyr hadj_yrgp hadj_gpv
    · have hmk : m < k := Nat.lt_of_not_ge hkm
      set gp' := g ^ (p ^ m)
      have hgp'_pow : gp' ∈ Subgroup.zpowers g := pow_mem (Subgroup.mem_zpowers g) (p ^ m)
      have hgp'_ord : orderOf gp' = M := (pPart_decomposition hp g).2.1
      have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦
        (orderOf_pos v).ne' (by rw [← hmul_v, h0, mul_zero])
      have hN_lt_M : N < M := by
        by_contra hMN; push Not at hMN
        have hlt1 : p ^ m * M < p ^ k * M :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt hmk)
            (lt_trans zero_lt_one hM_gt1)
        have hvg : p ^ k * N ≤ p ^ m * M := by rw [hmul_v, hmul_g]; exact hg v
        exact not_lt_of_ge hvg (lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left (p ^ k) hMN))
      have hadj_ugp' : ((Group.powerGraph G)ᶜ).Adj u gp' :=
        powerGraph_compl_adj_of_not_orderOf_dvd
          (hu_ord ▸ hgp'_ord ▸ fun hd ↦ hndvd_M ((dvd_pow_self p he_pos.ne').trans hd))
          (hu_ord ▸ hgp'_ord ▸ fun hd ↦ not_dvd_pow_of_prime_ne hr hp hrp (hrM.trans hd))
      have hadj_gp'v : ((Group.powerGraph G)ᶜ).Adj gp' v := by
        rw [SimpleGraph.compl_adj, Group.powerGraph_adj]
        refine ⟨fun hEq ↦ hv_pow (hEq ▸ hgp'_pow), fun ⟨_, h⟩ ↦ ?_⟩
        rcases h with hgp'v | hvgp'
        · have hdvd : M ∣ p ^ k * N := by
            rw [← hgp'_ord, hmul_v]; exact orderOf_dvd_of_mem_zpowers hgp'v
          have hcop : M.Coprime (p ^ k) :=
            (hp.coprime_iff_not_dvd.mpr hndvd_M).symm.pow_right k
          exact not_le_of_gt hN_lt_M (Nat.le_of_dvd hN_pos (hcop.dvd_of_dvd_mul_left hdvd))
        · exact hv_pow ((Subgroup.zpowers_le.mpr hgp'_pow) hvgp')
      exact edist_le_three_of_adj_adj hadj_ugp' hadj_gp'v

private lemma edist_powerGraph_compl_le_three_of_not_isNonIsolatedEnhanced {G : Type*} [Group G]
    [Finite G] {u v : G} (hncyc : ¬ IsCyclic G)
    (hu : Group.IsNonIsolatedInPowerGraphCompl u) (hv : Group.IsNonIsolatedInPowerGraphCompl v)
    (hu_iso : ¬ Group.IsNonIsolatedInEnhancedPowerGraphCompl u) :
    ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  obtain ⟨g, hg⟩ := exists_max_orderOf (G := G)
  have hu_cyc : u ∈ Group.cyc G :=
    not_not.mp (Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc.not.mp hu_iso)
  have hu_pow : u ∈ Subgroup.zpowers g := mem_zpowers_of_mem_cyc_of_max_orderOf hg hu_cyc
  have hu_gt1 : 1 < orderOf u := one_lt_orderOf_of_ne_one hu.ne_one
  have hu_lt : orderOf u < orderOf g := by
    refine lt_of_le_of_ne (hg u) fun hEq ↦ ?_
    have hzpow : Subgroup.zpowers u = Subgroup.zpowers g :=
      zpowers_eq_of_mem_zpowers_of_orderOf_eq hu_pow hEq
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzpow ▸ Subgroup.mem_zpowers g)
    exact (Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc.mp
      (isNonIsolatedInEnhancedPowerGraphCompl_of_max_orderOf hncyc hg))
      (hk ▸ Group.zpow_mem_cyc hu_cyc k)
  by_cases hex : ∃ h : G, h ∉ Subgroup.zpowers g ∧ ((Group.powerGraph G)ᶜ).Adj u h
  · obtain ⟨h, hh_notMem, hadj_uh⟩ := hex
    exact edist_caseI_of_mem_cyc hg hu_pow hu_gt1 hu_lt hu hu_iso hv hh_notMem hadj_uh
  · push Not at hex
    exact edist_caseII_of_mem_cyc hncyc hg hu_pow hu_gt1 hu hv hex

/-- In any non-cyclic finite group `G`, any two non-isolated vertices of `(Group.powerGraph G)ᶜ`
lie at extended distance at most `3`. -/
theorem edist_powerGraph_compl_le_three_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) {u v : G} (hu : Group.IsNonIsolatedInPowerGraphCompl u)
    (hv : Group.IsNonIsolatedInPowerGraphCompl v) :
    ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  by_cases hu_enh : Group.IsNonIsolatedInEnhancedPowerGraphCompl u
  · by_cases hv_enh : Group.IsNonIsolatedInEnhancedPowerGraphCompl v
    · exact edist_powerGraph_compl_le_three_of_isNonIsolatedEnhanced hu_enh hv_enh
    · rw [SimpleGraph.edist_comm]
      exact edist_powerGraph_compl_le_three_of_not_isNonIsolatedEnhanced hncyc hv hu hv_enh
  · exact edist_powerGraph_compl_le_three_of_not_isNonIsolatedEnhanced hncyc hu hv hu_enh

end NonCyclicGroups

/-! ### 2. Main Power Graph Diameter Bound, Connectedness, and Non-Vacuity Witness -/

section MainCorollary

/-- For every finite group `G`, the complement of the power graph restricted to its non-isolated
vertices has extended diameter at most `3`. -/
theorem ediam_nonIsolatedPowerGraphCompl_le_three {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedPowerGraphCompl G).ediam ≤ 3 := by
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  rw [edist_nonIsolatedPowerGraphCompl_eq]
  by_cases hcyc : IsCyclic G
  · exact edist_powerGraph_compl_le_three_of_isCyclic x.2 y.2
  · exact edist_powerGraph_compl_le_three_of_not_isCyclic hcyc x.2 y.2

/-- For every finite group `G`, the complement of the power graph restricted to its non-isolated
vertices has finite diameter at most `3`. -/
theorem diam_nonIsolatedPowerGraphCompl_le_three {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedPowerGraphCompl G).diam ≤ 3 := by
  have hediam : (Group.nonIsolatedPowerGraphCompl G).ediam ≤ 3 :=
    ediam_nonIsolatedPowerGraphCompl_le_three
  have hne_top : (Group.nonIsolatedPowerGraphCompl G).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hediam
  have hcast : ((Group.nonIsolatedPowerGraphCompl G).diam : ℕ∞) =
      (Group.nonIsolatedPowerGraphCompl G).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top
  exact Nat.cast_le.mp (hcast.le.trans hediam)

/-- For every finite group `G`, `Group.nonIsolatedPowerGraphCompl G` is preconnected. -/
theorem preconnected_nonIsolatedPowerGraphCompl {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedPowerGraphCompl G).Preconnected :=
  SimpleGraph.preconnected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_nonIsolatedPowerGraphCompl_le_three (G := G)))

/-- For every finite group `G` that is not a cyclic `p`-group,
`Group.nonIsolatedPowerGraphCompl G` is connected. -/
theorem connected_nonIsolatedPowerGraphCompl {G : Type*} [Group G] [Finite G]
    (h : ¬ (IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G)) :
    (Group.nonIsolatedPowerGraphCompl G).Connected := by
  have : Nonempty {g : G // Group.IsNonIsolatedInPowerGraphCompl g} :=
    Group.nonempty_nonIsolatedPowerGraphCompl_iff.mpr h
  exact SimpleGraph.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_nonIsolatedPowerGraphCompl_le_three (G := G)))

/-- For a finite group `G`, `Group.nonIsolatedPowerGraphCompl G` is connected if and only if `G`
is not a cyclic `p`-group for any prime `p`. -/
theorem connected_nonIsolatedPowerGraphCompl_iff {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedPowerGraphCompl G).Connected ↔
      ¬ (IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) :=
  ⟨fun hconn ↦ Group.nonempty_nonIsolatedPowerGraphCompl_iff.mp hconn.nonempty,
    connected_nonIsolatedPowerGraphCompl⟩

/-- Any two non-isolated vertices of `(Group.powerGraph G)ᶜ` in a finite group `G` are reachable
from one another at extended distance at most `3`. -/
theorem reachable_and_edist_le_three_powerGraph_compl {G : Type*} [Group G] [Finite G] {u v : G}
    (hu : Group.IsNonIsolatedInPowerGraphCompl u)
    (hv : Group.IsNonIsolatedInPowerGraphCompl v) :
    ((Group.powerGraph G)ᶜ).Reachable u v ∧ ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  let x : {g : G // Group.IsNonIsolatedInPowerGraphCompl g} := ⟨u, hu⟩
  let y : {g : G // Group.IsNonIsolatedInPowerGraphCompl g} := ⟨v, hv⟩
  refine ⟨reachable_nonIsolatedPowerGraphCompl_iff.mp
      (preconnected_nonIsolatedPowerGraphCompl x y), ?_⟩
  rw [← edist_nonIsolatedPowerGraphCompl_eq (x := x) (y := y)]
  exact SimpleGraph.edist_le_ediam.trans ediam_nonIsolatedPowerGraphCompl_le_three

/-- Concrete non-vacuity witness on `Multiplicative (ZMod 6)`: its non-isolated power graph
complement is connected and has extended diameter at most `3`. -/
theorem connected_and_ediam_le_three_powerGraph_compl_zmod_six :
    (Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 6))).Connected ∧
      (Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 6))).ediam ≤ 3 := by
  have hne : Nonempty {g : Multiplicative (ZMod 6) // Group.IsNonIsolatedInPowerGraphCompl g} :=
    let _ := Group.nontrivial_nonIsolatedPowerGraphCompl_zmod_six
    inferInstance
  exact ⟨connected_nonIsolatedPowerGraphCompl
      (Group.nonempty_nonIsolatedPowerGraphCompl_iff.mp hne),
    ediam_nonIsolatedPowerGraphCompl_le_three⟩

end MainCorollary

end Papers.arxiv_2411_05429
