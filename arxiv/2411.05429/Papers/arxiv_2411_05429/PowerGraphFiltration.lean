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

public import Papers.arxiv_2411_05429.EnhancedPowerDiameter

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Prime-Power Filtration and Cyclic-Group Diameter Bound for the Power Graph Complement

This module formalizes the isometric bridge from Theorem 1, Remark 3
(`\label{remark}` and Footnote 3), and the cyclic-group diameter bound for `(Group.powerGraph G)ᶜ`
from Marco Barbieri and Kamilla Rekvényi, *Elementary proofs of the diameter bounds for the power
graphs* (`arXiv:2411.05429v1`, `main.tex`, lines 105–115).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2411_05429.reachable_nonIsolatedPowerGraphCompl_iff`,
  `Papers.arxiv_2411_05429.edist_nonIsolatedPowerGraphCompl_eq`,
  `Papers.arxiv_2411_05429.enhancedPowerGraph_compl_le_powerGraph_compl`,
  `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_edist_enhancedPowerGraph_compl`,
  `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_three_of_isNonIsolatedEnhanced`.
- `Papers.arxiv_2411_05429.cyclicPrimePowerSubgroup`,
  `Papers.arxiv_2411_05429.cyclicPrimePowerSubgroup_def`,
  `Papers.arxiv_2411_05429.mem_cyclicPrimePowerSubgroup_iff`,
  `Papers.arxiv_2411_05429.cyclicPrimePowerSubgroup_zero`,
  `Papers.arxiv_2411_05429.cyclicPrimePowerSubgroup_self`,
  `Papers.arxiv_2411_05429.cyclicPrimePowerSubgroup_antitone`,
  `Papers.arxiv_2411_05429.eq_cyclicPrimePowerSubgroup_of_subgroup`,
  `Papers.arxiv_2411_05429.subgroup_le_total_of_isCyclic_prime_pow`,
  `Papers.arxiv_2411_05429.powerGraph_eq_top_of_isCyclic_card_prime_pow`,
  `Papers.arxiv_2411_05429.powerGraph_compl_eq_bot_of_isCyclic_card_prime_pow`,
  `Papers.arxiv_2411_05429.powerGraph_zmod_prime_pow_eq_top`,
  `Papers.arxiv_2411_05429.powerGraph_compl_zmod_prime_pow_eq_bot`,
  `Papers.arxiv_2411_05429.powerGraph_eq_top_iff_isCyclic_prime_pow`.
- `Papers.arxiv_2411_05429.powerGraph_compl_adj_of_not_orderOf_dvd`,
  `Papers.arxiv_2411_05429.powerGraph_compl_adj_of_prime_pow_orders`,
  `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_three_of_isCyclic`,
  `Papers.arxiv_2411_05429.edist_powerGraph_compl_le_three_of_mem_zpowers_of_not_isPrimePow`.
-/

public section

namespace Papers.arxiv_2411_05429

/-! ### Private Arithmetic, Walk, and Cyclic-Group Helpers -/

section PrivateHelpers

private lemma edist_le_three_of_adj_adj {V : Type*} {Γ : SimpleGraph V} {u x v : V}
    (h₁ : Γ.Adj u x) (h₂ : Γ.Adj x v) : Γ.edist u v ≤ 3 :=
  (SimpleGraph.edist_le (.cons h₁ (.cons h₂ .nil))).trans
    (show ((2 : ℕ) : ℕ∞) ≤ 3 by decide)

private lemma edist_le_three_of_adj_adj_adj {V : Type*} {Γ : SimpleGraph V} {u x y v : V}
    (h₁ : Γ.Adj u x) (h₂ : Γ.Adj x y) (h₃ : Γ.Adj y v) : Γ.edist u v ≤ 3 :=
  SimpleGraph.edist_le (.cons h₁ (.cons h₂ (.cons h₃ .nil)))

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

private lemma exists_generator_orderOf_eq_natCard (C : Type*) [Group C] [IsCyclic C] :
    ∃ c : C, (∀ x : C, x ∈ Subgroup.zpowers c) ∧ orderOf c = Nat.card C := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
  have hall : ∀ x : C, x ∈ Subgroup.zpowers c := fun x ↦ Subgroup.mem_zpowers_iff.mpr (hc x)
  have htop : Subgroup.zpowers c = ⊤ := by ext x; simp [hall x]
  refine ⟨c, hall, ?_⟩
  rw [← Nat.card_zpowers c, htop]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

private lemma exists_orderOf_eq_of_dvd_natCard_of_isCyclic {C : Type*} [Group C] [Finite C]
    [IsCyclic C] {d : ℕ} (hd : d ∣ Nat.card C) : ∃ w : C, orderOf w = d := by
  obtain ⟨c, -, hord⟩ := exists_generator_orderOf_eq_natCard C
  exact ⟨c ^ (orderOf c / d), orderOf_pow_orderOf_div (orderOf_pos c).ne' (hord.symm ▸ hd)⟩

private lemma not_dvd_pow_of_prime_ne {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ k :=
  fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma exists_prime_ne_dvd_of_not_isPrimePow {n p : ℕ} (hn_pos : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hnpp : ¬ IsPrimePow n) : ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ n := by
  set m := n.factorization p
  set M := n / p ^ m
  have hmul : p ^ m * M = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hndvd : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hn_pos.ne'
  have hM_ne1 : M ≠ 1 := fun h1 ↦ by
    have hn_eq : n = p ^ m := by rw [← hmul, h1, mul_one]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
      hp.not_dvd_one (by rwa [hn_eq, h0, pow_zero] at hpn)
    exact hnpp (hn_eq ▸ hp.isPrimePow.pow hm_pos.ne')
  exact ⟨M.minFac, Nat.minFac_prime hM_ne1, fun hEq ↦ hndvd (hEq ▸ Nat.minFac_dvd M),
    (Nat.minFac_dvd M).trans ⟨p ^ m, by rw [mul_comm, hmul]⟩⟩

private def powerGraphComplSubgroupHom {G : Type*} [Group G] (H : Subgroup G) :
    (Group.powerGraph H)ᶜ →g (Group.powerGraph G)ᶜ where
  toFun := Subtype.val
  map_rel' {x y} hadj := by
    rw [SimpleGraph.compl_adj, Group.powerGraph_adj] at hadj ⊢
    refine ⟨Subtype.val_injective.ne hadj.1, fun ⟨_, h⟩ ↦ hadj.2 ⟨hadj.1, ?_⟩⟩
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩)
    · exact Or.inr (Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩)

end PrivateHelpers

/-! ### 1. Isometric Bridge and Supergraph Monotonicity -/

section IsometricBridge

private lemma nonIsolatedPowerGraphCompl_adj_iff_compl_adj {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInPowerGraphCompl g}} :
    (Group.nonIsolatedPowerGraphCompl G).Adj x y ↔ ((Group.powerGraph G)ᶜ).Adj x.1 y.1 := by
  rw [Group.nonIsolatedPowerGraphCompl_adj, SimpleGraph.compl_adj, Group.powerGraph_adj]
  exact and_congr_right fun hne ↦ by simp [hne, not_or]

private def nonIsolatedPowerGraphComplToComplHom (G : Type*) [Group G] :
    Group.nonIsolatedPowerGraphCompl G →g (Group.powerGraph G)ᶜ where
  toFun := Subtype.val
  map_rel' := nonIsolatedPowerGraphCompl_adj_iff_compl_adj.mp

private def liftWalkToNonIsolatedPower {G : Type*} [Group G] :
    ∀ {u v : G}, ((Group.powerGraph G)ᶜ).Walk u v →
      (hu : Group.IsNonIsolatedInPowerGraphCompl u) →
      (hv : Group.IsNonIsolatedInPowerGraphCompl v) →
      (Group.nonIsolatedPowerGraphCompl G).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => .nil
  | _, _, .cons hadj q, _, hv =>
      have hw : Group.IsNonIsolatedInPowerGraphCompl _ :=
        Group.isNonIsolatedInPowerGraphCompl_def.mpr ⟨_, hadj.symm⟩
      .cons (nonIsolatedPowerGraphCompl_adj_iff_compl_adj.mpr hadj)
        (liftWalkToNonIsolatedPower q hw hv)

private lemma liftWalkToNonIsolatedPower_length {G : Type*} [Group G] :
    ∀ {u v : G} (p : ((Group.powerGraph G)ᶜ).Walk u v)
      (hu : Group.IsNonIsolatedInPowerGraphCompl u)
      (hv : Group.IsNonIsolatedInPowerGraphCompl v),
      (liftWalkToNonIsolatedPower p hu hv).length = p.length
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ q, _, hv => congrArg Nat.succ (liftWalkToNonIsolatedPower_length q _ hv)

/-- Two non-isolated vertices are reachable in `Group.nonIsolatedPowerGraphCompl G` if and only
if their underlying elements are reachable in `(Group.powerGraph G)ᶜ`. -/
theorem reachable_nonIsolatedPowerGraphCompl_iff {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInPowerGraphCompl g}} :
    (Group.nonIsolatedPowerGraphCompl G).Reachable x y ↔
      ((Group.powerGraph G)ᶜ).Reachable x.1 y.1 := by
  refine ⟨fun h ↦ h.map (nonIsolatedPowerGraphComplToComplHom G), fun h ↦ ?_⟩
  obtain ⟨p⟩ := h
  exact ⟨liftWalkToNonIsolatedPower p x.2 y.2⟩

/-- The inclusion of `Group.nonIsolatedPowerGraphCompl G` into `(Group.powerGraph G)ᶜ` is an
isometry for extended graph distance `edist`. -/
theorem edist_nonIsolatedPowerGraphCompl_eq {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInPowerGraphCompl g}} :
    (Group.nonIsolatedPowerGraphCompl G).edist x y = ((Group.powerGraph G)ᶜ).edist x.1 y.1 := by
  refine le_antisymm ?_ ((nonIsolatedPowerGraphComplToComplHom G).edist_le x y)
  by_cases htop : ((Group.powerGraph G)ᶜ).edist x.1 y.1 = ⊤
  · exact htop ▸ le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    have hle := SimpleGraph.edist_le (liftWalkToNonIsolatedPower p x.2 y.2)
    rw [liftWalkToNonIsolatedPower_length] at hle
    exact hle.trans_eq hp

/-- The complement of the enhanced power graph is a spanning subgraph of the complement of the
power graph. -/
theorem enhancedPowerGraph_compl_le_powerGraph_compl {G : Type*} [Group G] :
    (Group.enhancedPowerGraph G)ᶜ ≤ (Group.powerGraph G)ᶜ :=
  fun _ _ hadj ↦ ((Group.powerGraph G).compl_adj _ _).mpr
    ⟨hadj.ne, fun h ↦ (((Group.enhancedPowerGraph G).compl_adj _ _).mp hadj).2
      (Group.powerGraph_le_enhancedPowerGraph G h)⟩

/-- Extended distance in `(Group.powerGraph G)ᶜ` is bounded above by extended distance in
`(Group.enhancedPowerGraph G)ᶜ`. -/
theorem edist_powerGraph_compl_le_edist_enhancedPowerGraph_compl {G : Type*} [Group G] {u v : G} :
    ((Group.powerGraph G)ᶜ).edist u v ≤ ((Group.enhancedPowerGraph G)ᶜ).edist u v :=
  SimpleGraph.edist_anti (enhancedPowerGraph_compl_le_powerGraph_compl (G := G))

/-- In a finite group `G`, any two vertices non-isolated in `(Group.enhancedPowerGraph G)ᶜ` lie
at extended distance at most `3` in `(Group.powerGraph G)ᶜ`. -/
theorem edist_powerGraph_compl_le_three_of_isNonIsolatedEnhanced {G : Type*} [Group G] [Finite G]
    {u v : G} (hu : Group.IsNonIsolatedInEnhancedPowerGraphCompl u)
    (hv : Group.IsNonIsolatedInEnhancedPowerGraphCompl v) :
    ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  have hmono := edist_powerGraph_compl_le_edist_enhancedPowerGraph_compl (G := G) (u := u) (v := v)
  have hiso : ((Group.enhancedPowerGraph G)ᶜ).edist u v =
      (Group.nonIsolatedEnhancedPowerGraphCompl G).edist ⟨u, hu⟩ ⟨v, hv⟩ :=
    (edist_nonIsolatedEnhancedPowerGraphCompl_eq (x := ⟨u, hu⟩) (y := ⟨v, hv⟩)).symm
  exact hmono.trans (hiso.le.trans (SimpleGraph.edist_le_ediam.trans
    ediam_nonIsolatedEnhancedPowerGraphCompl_le_three))

end IsometricBridge

/-! ### 2. Prime-Power Cyclic Subgroup Filtration and Completeness of the Power Graph -/

section PrimePowerFiltration

/-- The subgroup of `p ^ k`-th powers in a cyclic group `C`. -/
def cyclicPrimePowerSubgroup (C : Type*) [Group C] [IsCyclic C] (p k : ℕ) : Subgroup C where
  carrier := {x : C | ∃ y : C, y ^ (p ^ k) = x}
  one_mem' := ⟨1, one_pow _⟩
  mul_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
    obtain ⟨a, rfl⟩ := hg y₁
    obtain ⟨b, rfl⟩ := hg y₂
    exact ⟨g ^ a * g ^ b, (Commute.zpow_zpow_self g a b).mul_pow (p ^ k)⟩
  inv_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y⁻¹, inv_pow y (p ^ k)⟩

/-- Unfolding lemma for the underlying set of `cyclicPrimePowerSubgroup`. -/
lemma cyclicPrimePowerSubgroup_def (C : Type*) [Group C] [IsCyclic C] (p k : ℕ) :
    (cyclicPrimePowerSubgroup C p k : Set C) = {x : C | ∃ y : C, y ^ (p ^ k) = x} := by
  rfl

/-- Membership characterization for `cyclicPrimePowerSubgroup`. -/
@[simp] theorem mem_cyclicPrimePowerSubgroup_iff {C : Type*} [Group C] [IsCyclic C] {p k : ℕ}
    {x : C} : x ∈ cyclicPrimePowerSubgroup C p k ↔ ∃ y : C, y ^ (p ^ k) = x := by
  rfl

/-- Taking `p ^ 0`-th powers yields the whole cyclic group `⊤`. -/
theorem cyclicPrimePowerSubgroup_zero (C : Type*) [Group C] [IsCyclic C] (p : ℕ) :
    cyclicPrimePowerSubgroup C p 0 = ⊤ := by
  ext x
  simp

/-- In a cyclic group `C` with `Nat.card C = p ^ m`, the subgroup of `p ^ m`-th powers is
trivial. -/
theorem cyclicPrimePowerSubgroup_self {C : Type*} [Group C] [IsCyclic C] {p m : ℕ}
    (hcard : Nat.card C = p ^ m) : cyclicPrimePowerSubgroup C p m = ⊥ := by
  ext x
  simp only [mem_cyclicPrimePowerSubgroup_iff, Subgroup.mem_bot]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨1, by rw [one_pow, hx]⟩⟩
  rw [← hy, ← hcard, pow_card_eq_one']

/-- The `p`-power subgroup chain `k ↦ cyclicPrimePowerSubgroup C p k` is antitone. -/
theorem cyclicPrimePowerSubgroup_antitone (C : Type*) [Group C] [IsCyclic C] (p : ℕ) :
    Antitone (cyclicPrimePowerSubgroup C p) := by
  intro i j hij x ⟨y, hy⟩
  refine ⟨y ^ (p ^ (j - i)), ?_⟩
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hij, hy]

/-- Every subgroup of a finite cyclic group `C` of prime-power order `p ^ m` coincides with
`cyclicPrimePowerSubgroup C p k` for some `k ≤ m`. -/
theorem eq_cyclicPrimePowerSubgroup_of_subgroup {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {p m : ℕ} (hp : p.Prime) (hcard : Nat.card C = p ^ m) (H : Subgroup C) :
    ∃ k ≤ m, H = cyclicPrimePowerSubgroup C p k := by
  obtain ⟨h, hh_eq⟩ := H.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  obtain ⟨j, hjm, hj⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard h)
  set k := m - j
  obtain ⟨c, hc_mem, hc_ord_card⟩ := exists_generator_orderOf_eq_natCard C
  have hc_ord : orderOf c = p ^ m := hc_ord_card.trans hcard
  have hck_ord : orderOf (c ^ (p ^ k)) = p ^ j := by
    have hdiv : orderOf c / p ^ j = p ^ k := by rw [hc_ord, Nat.pow_div hjm hp.pos]
    exact hdiv ▸ orderOf_pow_orderOf_div (orderOf_pos c).ne' (hc_ord ▸ Nat.pow_dvd_pow p hjm)
  have hzpow : Subgroup.zpowers h = Subgroup.zpowers (c ^ (p ^ k)) :=
    zpowers_eq_of_mem_and_orderOf_eq (hc_mem h) (hc_mem _) (hj.trans hck_ord.symm)
  refine ⟨k, Nat.sub_le m j, ?_⟩
  rw [← hh_eq, hzpow]
  ext x
  simp only [Subgroup.mem_zpowers_iff, mem_cyclicPrimePowerSubgroup_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨c ^ a, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha]
  · obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hc_mem y)
    exact ⟨a, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy]⟩

/-- The subgroup lattice of a finite cyclic group of prime-power order is totally ordered. -/
theorem subgroup_le_total_of_isCyclic_prime_pow {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {p m : ℕ} (hp : p.Prime) (hcard : Nat.card C = p ^ m) (H K : Subgroup C) :
    H ≤ K ∨ K ≤ H := by
  obtain ⟨k₁, -, rfl⟩ := eq_cyclicPrimePowerSubgroup_of_subgroup hp hcard H
  obtain ⟨k₂, -, rfl⟩ := eq_cyclicPrimePowerSubgroup_of_subgroup hp hcard K
  rcases le_total k₁ k₂ with h | h
  · exact Or.inr (cyclicPrimePowerSubgroup_antitone C p h)
  · exact Or.inl (cyclicPrimePowerSubgroup_antitone C p h)

/-- The power graph of a finite cyclic group of prime-power order is complete. -/
theorem powerGraph_eq_top_of_isCyclic_card_prime_pow {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {p m : ℕ} (hp : p.Prime) (hcard : Nat.card C = p ^ m) : Group.powerGraph C = ⊤ := by
  ext u v
  simp only [Group.powerGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro _
  rcases subgroup_le_total_of_isCyclic_prime_pow hp hcard
      (Subgroup.zpowers u) (Subgroup.zpowers v) with h | h
  · exact Or.inl (h (Subgroup.mem_zpowers u))
  · exact Or.inr (h (Subgroup.mem_zpowers v))

/-- The complement of the power graph of a finite cyclic group of prime-power order is empty. -/
theorem powerGraph_compl_eq_bot_of_isCyclic_card_prime_pow {C : Type*} [Group C] [Finite C]
    [IsCyclic C] {p m : ℕ} (hp : p.Prime) (hcard : Nat.card C = p ^ m) :
    (Group.powerGraph C)ᶜ = ⊥ := by
  rw [powerGraph_eq_top_of_isCyclic_card_prime_pow hp hcard, compl_top]

/-- The power graph of `Multiplicative (ZMod (p ^ m))` is complete for every prime `p`. -/
theorem powerGraph_zmod_prime_pow_eq_top {p m : ℕ} (hp : p.Prime) :
    Group.powerGraph (Multiplicative (ZMod (p ^ m))) = ⊤ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m := by simp
  exact powerGraph_eq_top_of_isCyclic_card_prime_pow hp hcard

/-- The complement of the power graph of `Multiplicative (ZMod (p ^ m))` has no edges for every
prime `p`. -/
theorem powerGraph_compl_zmod_prime_pow_eq_bot {p m : ℕ} (hp : p.Prime) :
    (Group.powerGraph (Multiplicative (ZMod (p ^ m))))ᶜ = ⊥ := by
  rw [powerGraph_zmod_prime_pow_eq_top hp, compl_top]

/-- A finite group `G` has complete power graph if and only if it is a cyclic `p`-group for some
prime `p`. -/
theorem powerGraph_eq_top_iff_isCyclic_prime_pow {G : Type*} [Group G] [Finite G] :
    Group.powerGraph G = ⊤ ↔ IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G :=
  Group.powerGraph_eq_top_iff_isCyclic_and_exists_isPGroup

end PrimePowerFiltration

/-! ### 3. Cyclic Groups of Composite Order -/

section CyclicCompositeOrder

/-- Two elements `u, v` of a group `G` whose element orders do not divide one another are adjacent
in `(Group.powerGraph G)ᶜ`. -/
theorem powerGraph_compl_adj_of_not_orderOf_dvd {G : Type*} [Group G] {u v : G}
    (huv : ¬ orderOf u ∣ orderOf v) (hvu : ¬ orderOf v ∣ orderOf u) :
    ((Group.powerGraph G)ᶜ).Adj u v := by
  rw [SimpleGraph.compl_adj, Group.powerGraph_adj]
  refine ⟨fun hEq ↦ huv (hEq ▸ dvd_rfl), fun ⟨_, h⟩ ↦ ?_⟩
  exact h.elim (fun h1 ↦ huv (orderOf_dvd_of_mem_zpowers h1))
    (fun h2 ↦ hvu (orderOf_dvd_of_mem_zpowers h2))

/-- Elements of nontrivial distinct prime-power orders `p ^ k` and `q ^ l` are adjacent in
`(Group.powerGraph G)ᶜ`. -/
theorem powerGraph_compl_adj_of_prime_pow_orders {G : Type*} [Group G] {x y : G}
    {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hk : k ≠ 0) (hl : l ≠ 0)
    (hx : orderOf x = p ^ k) (hy : orderOf y = q ^ l) : ((Group.powerGraph G)ᶜ).Adj x y :=
  powerGraph_compl_adj_of_not_orderOf_dvd
    (hx ▸ hy ▸ fun hd ↦ not_dvd_pow_of_prime_ne hp hq hne ((dvd_pow_self p hk).trans hd))
    (hx ▸ hy ▸ fun hd ↦ not_dvd_pow_of_prime_ne hq hp hne.symm ((dvd_pow_self q hl).trans hd))

private lemma pow_succ_factorization_dvd_of_dvd_div {b n q : ℕ} (hbn : b ∣ n)
    (hq_div : q ∣ n / b) : q ^ (b.factorization q + 1) ∣ n := by
  rw [← Nat.mul_div_cancel' hbn, pow_succ]
  exact mul_dvd_mul (Nat.ordProj_dvd b q) hq_div

private lemma exists_adj_of_prime_ne_dvd_div {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {u v : C} {p q : ℕ} (hab : orderOf u ∣ orderOf v) (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hpa : p ∣ orderOf u) (hq_div : q ∣ Nat.card C / orderOf v) :
    ∃ w : C, ((Group.powerGraph C)ᶜ).Adj u w ∧ ((Group.powerGraph C)ᶜ).Adj w v := by
  have hdq_dvd_n : q ^ ((orderOf v).factorization q + 1) ∣ Nat.card C :=
    pow_succ_factorization_dvd_of_dvd_div (orderOf_dvd_natCard v) hq_div
  have hndvd_dq_b : ¬ q ^ ((orderOf v).factorization q + 1) ∣ orderOf v := fun hd ↦
    Nat.not_succ_le_self _ ((hq.pow_dvd_iff_le_factorization (orderOf_pos v).ne').mp hd)
  obtain ⟨w, hw⟩ := exists_orderOf_eq_of_dvd_natCard_of_isCyclic (C := C) hdq_dvd_n
  exact ⟨w,
    powerGraph_compl_adj_of_not_orderOf_dvd
      (hw ▸ fun hd ↦ not_dvd_pow_of_prime_ne hp hq hne.symm (hpa.trans hd))
      (hw ▸ fun hd ↦ hndvd_dq_b (hd.trans hab)),
    powerGraph_compl_adj_of_not_orderOf_dvd (hw ▸ hndvd_dq_b)
      (hw ▸ fun hd ↦ not_dvd_pow_of_prime_ne hp hq hne.symm ((hpa.trans hab).trans hd))⟩

private lemma edist_le_three_of_isCyclic_of_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {u v : G} (hu : Group.IsNonIsolatedInPowerGraphCompl u)
    (hv : Group.IsNonIsolatedInPowerGraphCompl v) (hab : orderOf u ∣ orderOf v) :
    ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  have ha_ne1 : orderOf u ≠ 1 := fun h1 ↦ hu.ne_one (orderOf_eq_one_iff.mp h1)
  have hbn : orderOf v ∣ Nat.card G := orderOf_dvd_natCard v
  have hb_lt_n : orderOf v < Nat.card G :=
    lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hbn) hv.orderOf_ne_natCard
  have hq_ne1 : Nat.card G / orderOf v ≠ 1 := fun h1 ↦
    hb_lt_n.ne (by rw [← Nat.mul_div_cancel' hbn, h1, mul_one])
  set p := (orderOf u).minFac
  set q := (Nat.card G / orderOf v).minFac
  have hp : p.Prime := Nat.minFac_prime ha_ne1
  have hq : q.Prime := Nat.minFac_prime hq_ne1
  have hpa : p ∣ orderOf u := Nat.minFac_dvd (orderOf u)
  have hq_div : q ∣ Nat.card G / orderOf v := Nat.minFac_dvd (Nat.card G / orderOf v)
  by_cases hqp : q ≠ p
  · obtain ⟨w, huw, hwv⟩ := exists_adj_of_prime_ne_dvd_div hab hp hq hqp hpa hq_div
    exact edist_le_three_of_adj_adj huw hwv
  · push Not at hqp
    have hnpp : ¬ IsPrimePow (Nat.card G) := fun hpp ↦
      Group.nonempty_nonIsolatedPowerGraphCompl_iff.mp ⟨⟨u, hu⟩⟩
        ⟨inferInstance, Group.exists_prime_isPGroup_iff_subsingleton_or_isPrimePow.mpr (Or.inr hpp)⟩
    obtain ⟨r, hr, hrp, hrn⟩ := exists_prime_ne_dvd_of_not_isPrimePow Nat.card_pos hp
      ((hpa.trans hab).trans hbn) hnpp
    by_cases hra : r ∣ orderOf u
    · obtain ⟨w, huw, hwv⟩ :=
        exists_adj_of_prime_ne_dvd_div hab hr hq (hqp ▸ hrp.symm) hra hq_div
      exact edist_le_three_of_adj_adj huw hwv
    · by_cases hr_div : r ∣ Nat.card G / orderOf v
      · obtain ⟨w, huw, hwv⟩ := exists_adj_of_prime_ne_dvd_div hab hp hr hrp hpa hr_div
        exact edist_le_three_of_adj_adj huw hwv
      · have hrb : r ∣ orderOf v := by
          rw [← Nat.mul_div_cancel' hbn] at hrn
          exact (hr.dvd_mul.mp hrn).resolve_right hr_div
        obtain ⟨w₁, hw₁⟩ := exists_orderOf_eq_of_dvd_natCard_of_isCyclic (C := G) hrn
        obtain ⟨w₂, hw₂⟩ := exists_orderOf_eq_of_dvd_natCard_of_isCyclic (C := G)
          (pow_succ_factorization_dvd_of_dvd_div hbn (hqp ▸ hq_div))
        have huw₁ : ((Group.powerGraph G)ᶜ).Adj u w₁ :=
          powerGraph_compl_adj_of_not_orderOf_dvd
            (hw₁ ▸ fun hd ↦ hrp.symm ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hpa.trans hd)))
            (hw₁ ▸ hra)
        have hw₁w₂ : ((Group.powerGraph G)ᶜ).Adj w₁ w₂ :=
          powerGraph_compl_adj_of_prime_pow_orders hr hp hrp one_ne_zero (Nat.succ_ne_zero _)
            (hw₁.trans (pow_one r).symm) hw₂
        have hw₂v : ((Group.powerGraph G)ᶜ).Adj w₂ v :=
          powerGraph_compl_adj_of_not_orderOf_dvd
            (hw₂ ▸ fun hd ↦ Nat.not_succ_le_self _
              ((hp.pow_dvd_iff_le_factorization (orderOf_pos v).ne').mp hd))
            (hw₂ ▸ fun hd ↦ not_dvd_pow_of_prime_ne hr hp hrp (hrb.trans hd))
        exact edist_le_three_of_adj_adj_adj huw₁ hw₁w₂ hw₂v

/-- In any finite cyclic group `G`, any two non-isolated vertices of `(Group.powerGraph G)ᶜ` lie
at extended distance at most `3`. -/
theorem edist_powerGraph_compl_le_three_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {u v : G} (hu : Group.IsNonIsolatedInPowerGraphCompl u)
    (hv : Group.IsNonIsolatedInPowerGraphCompl v) :
    ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  by_cases hab : orderOf u ∣ orderOf v
  · exact edist_le_three_of_isCyclic_of_dvd hu hv hab
  · by_cases hba : orderOf v ∣ orderOf u
    · rw [SimpleGraph.edist_comm]
      exact edist_le_three_of_isCyclic_of_dvd hv hu hba
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
        (powerGraph_compl_adj_of_not_orderOf_dvd hab hba)).le.trans
        (show ((1 : ℕ) : ℕ∞) ≤ 3 by decide)

private lemma isNonIsolatedInPowerGraphCompl_of_isCyclic_of_not_isPrimePow {C : Type*} [Group C]
    [Finite C] [IsCyclic C] {x : C} (hx_gt1 : 1 < orderOf x) (hx_lt : orderOf x < Nat.card C)
    (hnpp : ¬ IsPrimePow (Nat.card C)) : Group.IsNonIsolatedInPowerGraphCompl x := by
  have han : orderOf x ∣ Nat.card C := orderOf_dvd_natCard x
  have hq_ne1 : Nat.card C / orderOf x ≠ 1 := fun h1 ↦
    hx_lt.ne (by rw [← Nat.mul_div_cancel' han, h1, mul_one])
  set p := (orderOf x).minFac
  set q := (Nat.card C / orderOf x).minFac
  have hp : p.Prime := Nat.minFac_prime hx_gt1.ne'
  have hq : q.Prime := Nat.minFac_prime hq_ne1
  have hpa : p ∣ orderOf x := Nat.minFac_dvd (orderOf x)
  have hq_div : q ∣ Nat.card C / orderOf x := Nat.minFac_dvd (Nat.card C / orderOf x)
  by_cases hqp : q ≠ p
  · obtain ⟨w, hx, -⟩ := exists_adj_of_prime_ne_dvd_div dvd_rfl hp hq hqp hpa hq_div
    exact Group.isNonIsolatedInPowerGraphCompl_def.mpr ⟨w, hx⟩
  · push Not at hqp
    obtain ⟨r, hr, hrp, hrn⟩ :=
      exists_prime_ne_dvd_of_not_isPrimePow Nat.card_pos hp (hpa.trans han) hnpp
    by_cases hra : r ∣ orderOf x
    · obtain ⟨w, hx, -⟩ := exists_adj_of_prime_ne_dvd_div dvd_rfl hr hq (hqp ▸ hrp.symm) hra hq_div
      exact Group.isNonIsolatedInPowerGraphCompl_def.mpr ⟨w, hx⟩
    · obtain ⟨w, hw⟩ := exists_orderOf_eq_of_dvd_natCard_of_isCyclic (C := C) hrn
      exact Group.isNonIsolatedInPowerGraphCompl_def.mpr ⟨w,
        powerGraph_compl_adj_of_not_orderOf_dvd
          (hw ▸ fun hd ↦ hrp.symm ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hpa.trans hd)))
          (hw ▸ hra)⟩

/-- For any element `g : G` of non-prime-power order in a finite group `G`, any two proper
nontrivial powers `u, v ∈ Subgroup.zpowers g` lie at extended distance at most `3` in
`(Group.powerGraph G)ᶜ`. -/
theorem edist_powerGraph_compl_le_three_of_mem_zpowers_of_not_isPrimePow {G : Type*} [Group G]
    [Finite G] {g u v : G} (hu_pow : u ∈ Subgroup.zpowers g) (hv_pow : v ∈ Subgroup.zpowers g)
    (hu_gt1 : 1 < orderOf u) (hu_lt : orderOf u < orderOf g)
    (hv_gt1 : 1 < orderOf v) (hv_lt : orderOf v < orderOf g)
    (hnpp : ¬ IsPrimePow (orderOf g)) : ((Group.powerGraph G)ᶜ).edist u v ≤ 3 := by
  let H : Subgroup G := Subgroup.zpowers g
  have : IsCyclic H := Subgroup.isCyclic_zpowers g
  have hcardH : Nat.card H = orderOf g := Nat.card_zpowers g
  let uH : H := ⟨u, hu_pow⟩
  let vH : H := ⟨v, hv_pow⟩
  have huH_ni : Group.IsNonIsolatedInPowerGraphCompl uH :=
    isNonIsolatedInPowerGraphCompl_of_isCyclic_of_not_isPrimePow
      (by rwa [← Subgroup.orderOf_coe uH]) (by rwa [← Subgroup.orderOf_coe uH, hcardH])
      (hcardH.symm ▸ hnpp)
  have hvH_ni : Group.IsNonIsolatedInPowerGraphCompl vH :=
    isNonIsolatedInPowerGraphCompl_of_isCyclic_of_not_isPrimePow
      (by rwa [← Subgroup.orderOf_coe vH]) (by rwa [← Subgroup.orderOf_coe vH, hcardH])
      (hcardH.symm ▸ hnpp)
  exact ((powerGraphComplSubgroupHom H).edist_le uH vH).trans
    (edist_powerGraph_compl_le_three_of_isCyclic huH_ni hvH_ni)

end CyclicCompositeOrder

end Papers.arxiv_2411_05429
