module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2402_02403.RoutingBase
public import Papers.arxiv_2402_02403.TreeRouting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Routing via Matchings, Linear Bound (`rt(G) ≤ 3n`), and the Bottleneck Lemma

This module re-exports `RoutingBase` (`MatchingStep`, `RoutingProtocol`, `routingDist`,
`routingNumber`, Eq. `eq:rt`) and `TreeRouting` (the Alon–Chung–Graham 1994 linear bound
`rt(G) ≤ 3 * |V|`, Eq. `eq:rt-n`, `routingNumber_le_three_mul_card`), and proves the Bottleneck
Lemma (Section 3.1, Lemma `lem:bottleneck`).
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### Lemma 3 (`lem:bottleneck`): Bottleneck Lower Bound on `rt(G)` -/

section Bottleneck

variable {V : Type*}

/-- Construct a permutation supported on a subset `A ⊆ S` of size `2 * (S.card / 2)` that moves
every element of `A`. -/
private theorem exists_moving_perm_subset (S : Finset V) :
    ∃ (A : Finset V) (π : Equiv.Perm V),
      A ⊆ S ∧ A.card = 2 * (S.card / 2) ∧ (∀ v ∈ A, π v ≠ v) ∧ (∀ v ∉ A, π v = v) := by
  classical
  suffices ∀ (k : ℕ) (T : Finset V), 2 * k ≤ T.card →
      ∃ (A : Finset V) (π : Equiv.Perm V),
        A ⊆ T ∧ A.card = 2 * k ∧ (∀ v ∈ A, π v ≠ v) ∧ (∀ v ∉ A, π v = v) by
    exact this (S.card / 2) S (Nat.mul_div_le S.card 2)
  intro k
  induction k with
  | zero =>
    intro T _
    refine ⟨∅, 1, Finset.empty_subset _, by simp, ?_, ?_⟩
    · intro _ h; exact nomatch h
    · intro _ _; rfl
  | succ k ih =>
    intro T hT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega :
      0 < (T.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbT : b ∈ T := (Finset.mem_erase.mp hb).2
    let T' := (T.erase a).erase b
    have hT' : 2 * k ≤ T'.card := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    obtain ⟨A', π', hA'sub, hA'card, hA'move, hA'fix⟩ := ih T' hT'
    have ha_not : a ∉ A' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hA'sub h)).2).1 rfl
    have hb_not : b ∉ A' := fun h ↦ (Finset.mem_erase.mp (hA'sub h)).1 rfl
    let A := insert a (insert b A')
    let π := Equiv.swap a b * π'
    refine ⟨A, π, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbT
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hA'sub hx)).2).2
    · rw [Finset.card_insert_of_notMem (by simp [hba.symm, ha_not]),
        Finset.card_insert_of_notMem hb_not, hA'card]
      omega
    · intro v hv
      simp only [π, Equiv.Perm.mul_apply]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [hA'fix v ha_not, Equiv.swap_apply_left]; exact hba
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [hA'fix v hb_not, Equiv.swap_apply_right]; exact hba.symm
        · have hpv_ne_a : π' v ≠ a := fun h ↦ by
            have ha_eq : π' a = a := hA'fix a ha_not
            exact ha_not ((π'.injective (h.trans ha_eq.symm)) ▸ hv)
          have hpv_ne_b : π' v ≠ b := fun h ↦ by
            have hb_eq : π' b = b := hA'fix b hb_not
            exact hb_not ((π'.injective (h.trans hb_eq.symm)) ▸ hv)
          rw [Equiv.swap_apply_of_ne_of_ne hpv_ne_a hpv_ne_b]
          exact hA'move v hv
    · intro v hv
      have hva : v ≠ a := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
      have hvb : v ≠ b := fun h ↦ hv (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hvA' : v ∉ A' := fun h ↦ hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      simp only [π, Equiv.Perm.mul_apply, hA'fix v hvA', Equiv.swap_apply_of_ne_of_ne hva hvb]

/-- In a single matching round `m`, at most `|V₂|` vertices of `V₁` can be moved when every
neighbor of `V₁` lies in `V₂`. -/
private theorem card_moved_in_step_le [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ : Finset V} (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) (m : MatchingStep G) :
    (V₁.filter fun u ↦ m.perm u ≠ u).card ≤ V₂.card := by
  have hsub : (V₁.filter fun u ↦ m.perm u ≠ u).image m.perm ⊆ V₂ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huV₁, hmove⟩
    exact hN u huV₁ (m.perm u) (m.adj_of_ne u hmove)
  calc (V₁.filter fun u ↦ m.perm u ≠ u).card
      = ((V₁.filter fun u ↦ m.perm u ≠ u).image m.perm).card :=
        (Finset.card_image_of_injective _ m.perm.injective).symm
    _ ≤ V₂.card := Finset.card_le_card hsub

/-- Across a routing protocol `p`, at most `p.length * |V₂|` vertices of `V₁` can ever leave their
starting position when `N(u) ⊆ V₂` for all `u ∈ V₁`. -/
private theorem card_moved_in_protocol_le [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ : Finset V} (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) (p : RoutingProtocol G) :
    (V₁.filter fun u ↦ RoutingProtocol.perm p u ≠ u).card ≤ p.length * V₂.card := by
  induction p with
  | nil => simp
  | cons m ms ih =>
    have hsub : (V₁.filter fun u ↦ RoutingProtocol.perm (m :: ms) u ≠ u) ⊆
        (V₁.filter fun u ↦ m.perm u ≠ u) ∪ (V₁.filter fun u ↦ RoutingProtocol.perm ms u ≠ u) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huV₁, hmove⟩
      simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply] at hmove
      by_cases hm : m.perm u = u
      · rw [hm] at hmove
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV₁, hmove⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV₁, hm⟩)
    calc (V₁.filter fun u ↦ RoutingProtocol.perm (m :: ms) u ≠ u).card
        ≤ ((V₁.filter fun u ↦ m.perm u ≠ u) ∪
            (V₁.filter fun u ↦ RoutingProtocol.perm ms u ≠ u)).card :=
          Finset.card_le_card hsub
      _ ≤ (V₁.filter fun u ↦ m.perm u ≠ u).card +
            (V₁.filter fun u ↦ RoutingProtocol.perm ms u ≠ u).card :=
          Finset.card_union_le _ _
      _ ≤ V₂.card + ms.length * V₂.card :=
          Nat.add_le_add (card_moved_in_step_le hN m) ih
      _ = (m :: ms).length * V₂.card := by
          simp only [List.length_cons]
          ring

/-- **Lemma 3 (sharp integer form)** (`lem:bottleneck`): if every neighbor of `V₁` lies in `V₂`,
then `2 * ⌊|V₁| / 2⌋ ≤ rt(G) * |V₂|` (generalizing the paper's `V₁ ∩ V₂ = ∅` assumption). -/
theorem bottleneck_half_bound [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {V₁ V₂ : Finset V}
    (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) :
    2 * (V₁.card / 2) ≤ routingNumber G * V₂.card := by
  classical
  obtain ⟨A, π, hAsub, hAcard, hAmove, _⟩ := exists_moving_perm_subset V₁
  obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist_of_connected hG π
  have hsub : A ⊆ V₁.filter fun u ↦ RoutingProtocol.perm p u ≠ u := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨hAsub hu, hp.symm ▸ hAmove u hu⟩
  calc 2 * (V₁.card / 2)
      = A.card := hAcard.symm
    _ ≤ (V₁.filter fun u ↦ RoutingProtocol.perm p u ≠ u).card := Finset.card_le_card hsub
    _ ≤ p.length * V₂.card := card_moved_in_protocol_le hN p
    _ = routingDist G π * V₂.card := by rw [hlen]
    _ ≤ routingNumber G * V₂.card := Nat.mul_le_mul_right _ (routingDist_le_routingNumber G π)

/-- **Lemma 3 (integer form)** (`lem:bottleneck`): for any connected graph `G` with `|V| ≥ 2` and
`V₁, V₂ ⊆ V` with `N(u) ⊆ V₂` for all `u ∈ V₁`, we have `2 * |V₁| ≤ 3 * rt(G) * |V₂|`
(generalizing `V₁ ∩ V₂ = ∅`). -/
theorem bottleneck_bound [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {V₁ V₂ : Finset V}
    (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) :
    2 * V₁.card ≤ 3 * routingNumber G * V₂.card := by
  have hhalf := bottleneck_half_bound hG hN
  by_cases h0 : V₁.card = 0
  · simp [h0]
  · by_cases h1 : V₁.card = 1
    · have hrt : 1 ≤ routingNumber G := routingNumber_pos_of_connected hG hcard
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < V₁.card)
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, huv⟩ := exists_ne u
      obtain ⟨w⟩ := hG u v
      cases w with
      | nil => exact absurd rfl huv
      | @cons _ b _ hub _ =>
        have hbV₂ : b ∈ V₂ := hN u hu b hub
        have hV₂ : 1 ≤ V₂.card := Finset.card_pos.mpr ⟨b, hbV₂⟩
        have hmul : 1 ≤ routingNumber G * V₂.card := Nat.mul_pos hrt hV₂
        rw [h1]
        linarith
    · have hge2 : 2 ≤ V₁.card := by omega
      have h3 : V₁.card ≤ 3 * (V₁.card / 2) := by omega
      calc 2 * V₁.card
          ≤ 2 * (3 * (V₁.card / 2)) := Nat.mul_le_mul_left 2 h3
        _ = 3 * (2 * (V₁.card / 2)) := by ring
        _ ≤ 3 * (routingNumber G * V₂.card) := Nat.mul_le_mul_left 3 hhalf
        _ = 3 * routingNumber G * V₂.card := by ring

/-- **Lemma 3 (real asymptotic form)** (`lem:bottleneck`): for any connected graph `G` with
`|V| ≥ 2` and `V₁, V₂ ⊆ V` with `V₂` nonempty and `N(u) ⊆ V₂` for all `u ∈ V₁`,
`rt(G) ≥ (2 / 3) * (|V₁| / |V₂|)` (generalizing `V₁ ∩ V₂ = ∅`). -/
theorem bottleneck_real_bound [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {V₁ V₂ : Finset V}
    (hV₂ : V₂.Nonempty) (hN : ∀ u ∈ V₁, ∀ w, G.Adj u w → w ∈ V₂) :
    (2 / 3 : ℝ) * ((V₁.card : ℝ) / (V₂.card : ℝ)) ≤ (routingNumber G : ℝ) := by
  have hnat : (2 * V₁.card : ℝ) ≤ (3 * routingNumber G * V₂.card : ℝ) := by
    exact_mod_cast bottleneck_bound hG hcard hN
  have hpos : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.mpr hV₂.card_pos
  rw [mul_div_assoc', div_le_iff₀ hpos]
  linarith

end Bottleneck

end Papers.arxiv_2402_02403
