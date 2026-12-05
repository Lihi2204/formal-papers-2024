module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Dutta, Arnab Bhattacharya, "RSVP:
   Beyond Weisfeiler Lehman Graph Isomorphism Test", arXiv:2409.20157,
   https://arxiv.org/abs/2409.20157. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20157.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique-Predecessor Detour Bound for RSVP Step 4 Complexity (`arXiv:2409.20157`)

This module proves the combinatorial bound needed to rigorously establish the `O(m^2 + m n^2 + n^3)`
runtime bound of **Theorem 2** (`\label{th:run}`, `main.tex`,
lines 365–400) for computing all `AvPD(pl)` parent-list pairwise distances in Step 4 of RSVP.

For any fixed vertex `p` in a finite simple graph `G` with `n = |V|` vertices and `m = |E|` edges:
- Every neighbor `s` of `v₁` either retains its original distance `d_{G - v₁}(s, p) = d_G(s, p)`,
  which lies in `{d_G(v₁, p) - 1, d_G(v₁, p), d_G(v₁, p) + 1}` (at most `3` distinct values per
  `v₁`), or experiences a strict detour `d_{G - v₁}(s, p) > d_G(s, p)`.
- **Unique-predecessor lemma** (`unique_detour_predecessor`): for each `s ∈ V`, there is at most
  one neighbor `v₁` of `s` whose deletion strictly increases the distance from `s` to `p`.
- Consequently, summing the number of distinct reachable deleted-graph distances to `p` across all
  `v₁ ∈ V` yields at most `4 n` (`sum_deletedDistSet_card_le`).
- Summing `|pl(v₁, vₜ, h)|²` over all `v₁, vₜ ∈ V` and active hops `h` therefore yields at most
  `8 m n²` (`sum_rsvpParentSet_card_sq_le`), showing that exact pairwise-distance evaluation in
  Step 4 fits strictly inside `O(m n²)`.

## Main results

- `Papers.arxiv_2409_20157.unique_detour_predecessor`
- `Papers.arxiv_2409_20157.sum_deletedDistSet_card_le`
- `Papers.arxiv_2409_20157.sum_rsvpParentSet_card_sq_le`
- `Papers.arxiv_2409_20157.sum_rsvpParentSet_card_le`
- `Papers.arxiv_2409_20157.sum_rsvpActiveHops_card_le`
-/

public section

namespace Papers.arxiv_2409_20157

open Finset

variable {V : Type*}

/-- Lift a walk in `G` avoiding vertex `v` to a walk of identical length in `deleteVertex G v`. -/
private noncomputable def liftWalkAvoiding {G : SimpleGraph V} {v : V} :
    ∀ {a b : V} (w : G.Walk a b) (ha : a ≠ v) (hb : b ≠ v), v ∉ w.support →
    {w' : (deleteVertex G v).Walk ⟨a, ha⟩ ⟨b, hb⟩ // w'.length = w.length}
  | _, _, .nil, _, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons hxy rest, ha, hb, havoid =>
    have hy : _ ≠ v := fun hy_eq ↦ havoid (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr (hy_eq ▸ rest.start_mem_support))
    have hrest : v ∉ rest.support := fun hmem ↦ havoid (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr hmem)
    let ⟨w', hw'⟩ := liftWalkAvoiding rest hy hb hrest
    ⟨SimpleGraph.Walk.cons ((deleteVertex_adj_iff G v ⟨_, ha⟩ ⟨_, hy⟩).mpr hxy) w', by
      simp only [SimpleGraph.Walk.length_cons, hw']⟩

/-- Project a walk in `deleteVertex G v` back to a walk of identical length in `G`. -/
private noncomputable def unliftWalk {G : SimpleGraph V} {v : V} :
    ∀ {a b : {u : V // u ≠ v}} (w : (deleteVertex G v).Walk a b),
    {w' : G.Walk a.1 b.1 // w'.length = w.length}
  | _, _, .nil => ⟨.nil, rfl⟩
  | _, _, .cons hxy rest =>
    let ⟨w', hw'⟩ := unliftWalk rest
    ⟨SimpleGraph.Walk.cons ((deleteVertex_adj_iff G v _ _).mp hxy) w', by
      simp only [SimpleGraph.Walk.length_cons, hw']⟩

/-- Deleting a vertex cannot decrease shortest-path distance between vertices that remain
reachable. -/
theorem dist_le_deleteVertex_dist {G : SimpleGraph V} {v a b : V} (ha : a ≠ v) (hb : b ≠ v)
    (hr : (deleteVertex G v).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    G.dist a b ≤ (deleteVertex G v).dist ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨w', hw'⟩ := unliftWalk w
  calc
    G.dist a b ≤ w'.length := G.dist_le w'
    _ = w.length := hw'
    _ = (deleteVertex G v).dist ⟨a, ha⟩ ⟨b, hb⟩ := hw

/-- If `a` and `b` are reachable in `deleteVertex G v`, they are reachable in `G`. -/
theorem reachable_of_deleteVertex_reachable {G : SimpleGraph V} {v a b : V} (ha : a ≠ v)
    (hb : b ≠ v) (hr : (deleteVertex G v).Reachable ⟨a, ha⟩ ⟨b, hb⟩) : G.Reachable a b := by
  obtain ⟨w⟩ := hr
  exact ⟨(unliftWalk w).1⟩

/-- If deleting a neighbor `v₁` of `s` strictly increases the distance from `p` to `s` (or
disconnects them while they were reachable in `G`), then `G.dist p v₁ + 1 = G.dist p s`. -/
private theorem dist_pred_of_detour {G : SimpleGraph V} {p s v₁ : V}
    (hp : p ≠ v₁) (hs : s ≠ v₁) (hadj : G.Adj v₁ s) (hr : G.Reachable p s)
    (hdet : G.dist p s < (deleteVertex G v₁).dist ⟨p, hp⟩ ⟨s, hs⟩) :
    G.dist p v₁ + 1 = G.dist p s := by
  classical
  obtain ⟨π, hπ_len⟩ := hr.exists_walk_length_eq_dist
  have hv₁_mem : v₁ ∈ π.support := by
    by_contra hnot
    obtain ⟨w', hw'⟩ := liftWalkAvoiding π hp hs hnot
    have hle := (deleteVertex G v₁).dist_le w'
    omega
  have hprefix_lt : (π.takeUntil v₁ hv₁_mem).length < π.length := by
    have hspec := π.take_spec hv₁_mem
    have hlen_add : (π.takeUntil v₁ hv₁_mem).length + (π.dropUntil v₁ hv₁_mem).length =
        π.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hdrop_pos : 0 < (π.dropUntil v₁ hv₁_mem).length := by
      by_contra hzero
      have h0 : (π.dropUntil v₁ hv₁_mem).length = 0 := by omega
      exact hs (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
    omega
  have hdist_lt : G.dist p v₁ < G.dist p s := by
    calc
      G.dist p v₁ ≤ (π.takeUntil v₁ hv₁_mem).length := G.dist_le _
      _ < π.length := hprefix_lt
      _ = G.dist p s := hπ_len
  have hhr_pv₁ : G.Reachable p v₁ := ⟨π.takeUntil v₁ hv₁_mem⟩
  have htri : G.dist p s ≤ G.dist p v₁ + 1 := by
    calc
      G.dist p s ≤ G.dist p v₁ + G.dist v₁ s := hhr_pv₁.dist_triangle_left s
      _ = G.dist p v₁ + 1 := by rw [G.dist_eq_one_iff_adj.mpr hadj]
  omega

/-- **Unique-predecessor detour lemma**: for fixed vertices `p` and `s`, at most one neighbor `v₁`
of `s` can have `G.dist s p < (deleteVertex G v₁).dist s p` while `s` remains reachable from `p`
in `G - v₁`. -/
theorem unique_detour_predecessor {G : SimpleGraph V} {p s v₁ v₂ : V}
    (hp₁ : p ≠ v₁) (hs₁ : s ≠ v₁) (hadj₁ : G.Adj v₁ s)
    (hr₁ : (deleteVertex G v₁).Reachable ⟨s, hs₁⟩ ⟨p, hp₁⟩)
    (hdet₁ : G.dist s p < (deleteVertex G v₁).dist ⟨s, hs₁⟩ ⟨p, hp₁⟩)
    (hp₂ : p ≠ v₂) (hs₂ : s ≠ v₂) (hadj₂ : G.Adj v₂ s)
    (hdet₂ : G.dist s p < (deleteVertex G v₂).dist ⟨s, hs₂⟩ ⟨p, hp₂⟩) :
    v₁ = v₂ := by
  classical
  have hrG : G.Reachable p s := (reachable_of_deleteVertex_reachable hs₁ hp₁ hr₁).symm
  have hdet₁' : G.dist p s < (deleteVertex G v₁).dist ⟨p, hp₁⟩ ⟨s, hs₁⟩ := by
    rwa [G.dist_comm, (deleteVertex G v₁).dist_comm]
  have hdet₂' : G.dist p s < (deleteVertex G v₂).dist ⟨p, hp₂⟩ ⟨s, hs₂⟩ := by
    rwa [G.dist_comm, (deleteVertex G v₂).dist_comm]
  have hd₁ : G.dist p v₁ + 1 = G.dist p s := dist_pred_of_detour hp₁ hs₁ hadj₁ hrG hdet₁'
  have hd₂ : G.dist p v₂ + 1 = G.dist p s := dist_pred_of_detour hp₂ hs₂ hadj₂ hrG hdet₂'
  have hdeq : G.dist p v₁ = G.dist p v₂ := by omega
  by_contra hne
  have hr_pv₂ : G.Reachable p v₂ := hrG.trans (SimpleGraph.Adj.reachable hadj₂.symm)
  obtain ⟨ρ, hρ_len⟩ := hr_pv₂.exists_walk_length_eq_dist
  have hv₁_not_mem : v₁ ∉ ρ.support := by
    intro hmem
    have hspec := ρ.take_spec hmem
    have hlen_add : (ρ.takeUntil v₁ hmem).length + (ρ.dropUntil v₁ hmem).length = ρ.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hdrop_pos : 0 < (ρ.dropUntil v₁ hmem).length := by
      by_contra hzero
      have h0 : (ρ.dropUntil v₁ hmem).length = 0 := by omega
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    have hle := G.dist_le (ρ.takeUntil v₁ hmem)
    omega
  let walkPS : G.Walk p s := ρ.concat hadj₂
  have hv₁_not_ps : v₁ ∉ walkPS.support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hv₁_not_mem h
    · exact hs₁ h.symm
  obtain ⟨w', hw'⟩ := liftWalkAvoiding walkPS hp₁ hs₁ hv₁_not_ps
  have hle := (deleteVertex G v₁).dist_le w'
  have hlen : walkPS.length = G.dist p s := by
    rw [SimpleGraph.Walk.length_concat, hρ_len, hd₂]
  omega

/-- The finite set of RSVP hop counts `h` at which `p` can appear as a parent for source `v₁`. -/
noncomputable def deletedDistSet [Fintype V] (G : SimpleGraph V) (p v₁ : V) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 2)).filter fun h ↦
    ∃ (hp : p ≠ v₁) (s : V) (hs : s ≠ v₁),
      G.Adj v₁ s ∧
      (deleteVertex G v₁).Reachable ⟨s, hs⟩ ⟨p, hp⟩ ∧
      (deleteVertex G v₁).dist ⟨s, hs⟩ ⟨p, hp⟩ + 2 = h

theorem mem_deletedDistSet_iff [Fintype V] {G : SimpleGraph V} {p v₁ : V} {h : ℕ} :
    h ∈ deletedDistSet G p v₁ ↔
      h < Fintype.card V + 2 ∧
      ∃ (hp : p ≠ v₁) (s : V) (hs : s ≠ v₁),
        G.Adj v₁ s ∧
        (deleteVertex G v₁).Reachable ⟨s, hs⟩ ⟨p, hp⟩ ∧
        (deleteVertex G v₁).dist ⟨s, hs⟩ ⟨p, hp⟩ + 2 = h := by
  classical
  simp only [deletedDistSet, Finset.mem_filter, Finset.mem_range]

/-- **Linear deleted-distance diversity bound**: for every fixed vertex `p` of an `n`-vertex graph
`G`, the sum over all deleted vertices `v₁ ∈ V` of the number of distinct hop distances from
neighbors of `v₁` to `p` in `G - v₁` is at most `4 n`. -/
theorem sum_deletedDistSet_card_le [Fintype V] (G : SimpleGraph V) (p : V) :
    ∑ v₁ : V, (deletedDistSet G p v₁).card ≤ 4 * Fintype.card V := by
  classical
  let nonDetour (v₁ : V) : Finset ℕ :=
    (deletedDistSet G p v₁).filter fun h ↦
      h = G.dist v₁ p + 1 ∨ h = G.dist v₁ p + 2 ∨ h = G.dist v₁ p + 3
  let detour (v₁ : V) : Finset ℕ :=
    (deletedDistSet G p v₁).filter fun h ↦
      ¬(h = G.dist v₁ p + 1 ∨ h = G.dist v₁ p + 2 ∨ h = G.dist v₁ p + 3)
  have hsplit : ∀ v₁ : V, (deletedDistSet G p v₁).card =
      (nonDetour v₁).card + (detour v₁).card := fun v₁ ↦
    (Finset.card_filter_add_card_filter_not _).symm
  have hnonDetour_le : ∀ v₁ : V, (nonDetour v₁).card ≤ 3 := by
    intro v₁
    have hsub : nonDetour v₁ ⊆ {G.dist v₁ p + 1, G.dist v₁ p + 2, G.dist v₁ p + 3} := by
      intro h hh
      have hh' := (Finset.mem_filter.mp hh).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hh'
    calc
      (nonDetour v₁).card
          ≤ ({G.dist v₁ p + 1, G.dist v₁ p + 2, G.dist v₁ p + 3} : Finset ℕ).card :=
            Finset.card_le_card hsub
      _ ≤ 3 := by
        calc
          ({G.dist v₁ p + 1, G.dist v₁ p + 2, G.dist v₁ p + 3} : Finset ℕ).card
              ≤ ({G.dist v₁ p + 2, G.dist v₁ p + 3} : Finset ℕ).card + 1 :=
                Finset.card_insert_le _ _
          _ ≤ ({G.dist v₁ p + 3} : Finset ℕ).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp only [Finset.card_singleton]
  -- Every pair `(v₁, h)` with `h ∈ detour v₁` has a witness `s` that uniquely determines BOTH `v₁`
  -- (by `unique_detour_predecessor`) and `h` (since `h = d_{G-v₁}(s, p) + 2`).
  let D : Finset (V × ℕ) := Finset.univ.sigma detour |>.map
    ⟨fun x ↦ (x.1, x.2), fun a b hab ↦ by
      cases a; cases b
      simp only [Prod.mk.injEq] at hab
      rw [Sigma.mk.inj_iff]
      exact ⟨hab.1, heq_of_eq hab.2⟩⟩
  have hD_card : D.card = ∑ v₁ : V, (detour v₁).card := by
    rw [Finset.card_map, Finset.card_sigma]
  have hD_witness : ∀ x ∈ D,
      ∃ (hp : p ≠ x.1) (s : V) (hs : s ≠ x.1),
        G.Adj x.1 s ∧
        (deleteVertex G x.1).Reachable ⟨s, hs⟩ ⟨p, hp⟩ ∧
        (deleteVertex G x.1).dist ⟨s, hs⟩ ⟨p, hp⟩ + 2 = x.2 ∧
        G.dist s p < (deleteVertex G x.1).dist ⟨s, hs⟩ ⟨p, hp⟩ := by
    intro ⟨v₁, h⟩ hx
    simp only [D, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨v₁', h'⟩, hmem, heq⟩ := hx
    have hv : v₁' = v₁ := congrArg Prod.fst heq
    have hh : h' = h := congrArg Prod.snd heq
    rcases hv with rfl
    rcases hh with rfl
    have hdel : h' ∈ deletedDistSet G p v₁' := (Finset.mem_filter.mp hmem).1
    have hnot : ¬(h' = G.dist v₁' p + 1 ∨ h' = G.dist v₁' p + 2 ∨ h' = G.dist v₁' p + 3) :=
      (Finset.mem_filter.mp hmem).2
    obtain ⟨_, hp, s, hs, hadj, hreach, hdist⟩ := mem_deletedDistSet_iff.mp hdel
    have hle : G.dist s p ≤ (deleteVertex G v₁').dist ⟨s, hs⟩ ⟨p, hp⟩ :=
      dist_le_deleteVertex_dist hs hp hreach
    have hne : G.dist s p ≠ (deleteVertex G v₁').dist ⟨s, hs⟩ ⟨p, hp⟩ := by
      intro heq_d
      have hdiff := SimpleGraph.Adj.diff_dist_adj (u := p) hadj
      rw [G.dist_comm (u := p) (v := s), G.dist_comm (u := p) (v := v₁')] at hdiff
      rcases hdiff with h0 | h1 | h2
      · exact hnot (Or.inr (Or.inl (by omega)))
      · exact hnot (Or.inr (Or.inr (by omega)))
      · by_cases hz : G.dist v₁' p = 0
        · exact hnot (Or.inr (Or.inl (by omega)))
        · exact hnot (Or.inl (by omega))
    exact ⟨hp, s, hs, hadj, hreach, hdist, lt_of_le_of_ne hle hne⟩
  let witnessS : ∀ x : V × ℕ, x ∈ D → V := fun x hx ↦ (hD_witness x hx).choose_spec.choose
  have hinj : ∀ x hx y hy, witnessS x hx = witnessS y hy → x = y := by
    intro ⟨v₁, h₁⟩ hx ⟨v₂, h₂⟩ hy hseq
    have hp₁ := (hD_witness (v₁, h₁) hx).choose
    have hp₂ := (hD_witness (v₂, h₂) hy).choose
    have hw₁ := (hD_witness (v₁, h₁) hx).choose_spec.choose_spec
    have hw₂ := (hD_witness (v₂, h₂) hy).choose_spec.choose_spec
    change (hD_witness (v₁, h₁) hx).choose_spec.choose =
      (hD_witness (v₂, h₂) hy).choose_spec.choose at hseq
    generalize hs₁_eq : (hD_witness (v₁, h₁) hx).choose_spec.choose = s₁ at hw₁ hseq
    generalize hs₂_eq : (hD_witness (v₂, h₂) hy).choose_spec.choose = s₂ at hw₂ hseq
    rcases hseq with rfl
    obtain ⟨hs₁, hadj₁, hr₁, hd₁, hdet₁⟩ := hw₁
    obtain ⟨hs₂, hadj₂, _, hd₂, hdet₂⟩ := hw₂
    have hv_eq : v₁ = v₂ :=
      unique_detour_predecessor hp₁ hs₁ hadj₁ hr₁ hdet₁ hp₂ hs₂ hadj₂ hdet₂
    rcases hv_eq with rfl
    have hh_eq : h₁ = h₂ := by
      dsimp only at hd₁ hd₂
      have hd_eq : (deleteVertex G v₁).dist ⟨s₁, hs₁⟩ ⟨p, hp₁⟩ =
          (deleteVertex G v₁).dist ⟨s₁, hs₂⟩ ⟨p, hp₂⟩ := rfl
      rw [hd_eq] at hd₁
      omega
    rw [hh_eq]
  have hD_le : D.card ≤ Fintype.card V := by
    have hcard_image : (D.attach.image fun x ↦ witnessS x.1 x.2).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    have hcard_eq : (D.attach.image fun x ↦ witnessS x.1 x.2).card = D.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        exact Subtype.ext (hinj a ha b hb hab)
    omega
  calc
    ∑ v₁ : V, (deletedDistSet G p v₁).card
        = ∑ v₁ : V, ((nonDetour v₁).card + (detour v₁).card) :=
          Finset.sum_congr rfl fun v₁ _ ↦ hsplit v₁
    _ = (∑ v₁ : V, (nonDetour v₁).card) + ∑ v₁ : V, (detour v₁).card := Finset.sum_add_distrib
    _ ≤ (∑ _v₁ : V, 3) + Fintype.card V := by
          have h1 : ∑ v₁ : V, (nonDetour v₁).card ≤ ∑ _v₁ : V, 3 :=
            Finset.sum_le_sum fun v₁ _ ↦ hnonDetour_le v₁
          omega
    _ = 4 * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          omega

/-- Sum of `|rsvpParentSet G v₁ vₜ h|` over all `v₁` and active hops `h` is at most
`4 * n * deg(vₜ)`. -/
theorem sum_rsvpParentSet_card_target_le [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (vₜ : V) :
    ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ≤
      4 * Fintype.card V * G.degree vₜ := by
  classical
  have hinner : ∀ v₁ : V,
      ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card =
        ∑ p ∈ G.neighborFinset vₜ,
          ((rsvpActiveHops G v₁ vₜ).filter fun h ↦ p ∈ rsvpParentSet G v₁ vₜ h).card := by
    intro v₁
    calc
      ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card
          = ∑ h ∈ rsvpActiveHops G v₁ vₜ,
              ∑ p ∈ G.neighborFinset vₜ, if p ∈ rsvpParentSet G v₁ vₜ h then 1 else 0 := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [← Finset.card_filter]
            congr 1
            ext p
            simp only [Finset.mem_filter, iff_and_self]
            exact fun hp ↦ rsvpParentSet_subset_neighborFinset G v₁ vₜ h hp
      _ = ∑ p ∈ G.neighborFinset vₜ,
              ∑ h ∈ rsvpActiveHops G v₁ vₜ, if p ∈ rsvpParentSet G v₁ vₜ h then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ p ∈ G.neighborFinset vₜ,
              ((rsvpActiveHops G v₁ vₜ).filter fun h ↦ p ∈ rsvpParentSet G v₁ vₜ h).card := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.card_filter]
  calc
    ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card
        = ∑ v₁ : V, ∑ p ∈ G.neighborFinset vₜ,
            ((rsvpActiveHops G v₁ vₜ).filter fun h ↦ p ∈ rsvpParentSet G v₁ vₜ h).card :=
          Finset.sum_congr rfl fun v₁ _ ↦ hinner v₁
    _ = ∑ p ∈ G.neighborFinset vₜ, ∑ v₁ : V,
            ((rsvpActiveHops G v₁ vₜ).filter fun h ↦ p ∈ rsvpParentSet G v₁ vₜ h).card :=
          Finset.sum_comm
    _ ≤ ∑ p ∈ G.neighborFinset vₜ, ∑ v₁ : V, (deletedDistSet G p v₁).card := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun v₁ _ ↦ Finset.card_le_card ?_
          intro h hh
          have hp := (Finset.mem_filter.mp hh).2
          have hlt := lt_card_add_two_of_mem_rsvpParentSet hp
          obtain ⟨_, hp', _, s, hs, hsadj, hreach, hdist⟩ := mem_rsvpParentSet_iff.mp hp
          exact mem_deletedDistSet_iff.mpr ⟨hlt, hp', s, hs, hsadj, hreach, hdist⟩
    _ ≤ ∑ _p ∈ G.neighborFinset vₜ, (4 * Fintype.card V) :=
          Finset.sum_le_sum fun p _ ↦ sum_deletedDistSet_card_le G p
    _ = 4 * Fintype.card V * G.degree vₜ := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]

/-- **Quadratic parent-list bound for Step 4 (`AvPD` pair summation)**:
`∑ v₁, ∑ vₜ, ∑ h ∈ rsvpActiveHops G v₁ vₜ, |pl(v₁, vₜ, h)|² ≤ 8 * m * n²`. -/
theorem sum_rsvpParentSet_card_sq_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v₁ : V, ∑ vₜ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ^ 2 ≤
      8 * G.edgeFinset.card * (Fintype.card V) ^ 2 := by
  have hswap :
      ∑ v₁ : V, ∑ vₜ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ^ 2 =
        ∑ vₜ : V, ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ^ 2 :=
    Finset.sum_comm
  rw [hswap]
  have hterm : ∀ vₜ : V,
      ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ^ 2 ≤
        4 * (Fintype.card V) ^ 2 * G.degree vₜ := by
    intro vₜ
    have hdeg_le : G.degree vₜ ≤ Fintype.card V := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_univ _
    calc
      ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ^ 2
          ≤ ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
              G.degree vₜ * (rsvpParentSet G v₁ vₜ h).card := by
            refine Finset.sum_le_sum fun v₁ _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
            have hsub : (rsvpParentSet G v₁ vₜ h).card ≤ G.degree vₜ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card (rsvpParentSet_subset_neighborFinset G v₁ vₜ h)
            rw [sq]
            exact Nat.mul_le_mul_right _ hsub
      _ = G.degree vₜ * ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ,
              (rsvpParentSet G v₁ vₜ h).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₁ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ G.degree vₜ * (4 * Fintype.card V * G.degree vₜ) :=
            Nat.mul_le_mul_left _ (sum_rsvpParentSet_card_target_le G vₜ)
      _ ≤ Fintype.card V * (4 * Fintype.card V * G.degree vₜ) :=
            Nat.mul_le_mul_right _ hdeg_le
      _ = 4 * (Fintype.card V) ^ 2 * G.degree vₜ := by ring
  calc
    ∑ vₜ : V, ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ^ 2
        ≤ ∑ vₜ : V, 4 * (Fintype.card V) ^ 2 * G.degree vₜ := Finset.sum_le_sum fun vₜ _ ↦ hterm vₜ
    _ = 4 * (Fintype.card V) ^ 2 * ∑ vₜ : V, G.degree vₜ := (Finset.mul_sum _ _ _).symm
    _ = 4 * (Fintype.card V) ^ 2 * (2 * G.edgeFinset.card) := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    _ = 8 * G.edgeFinset.card * (Fintype.card V) ^ 2 := by ring

/-- **Linear parent-list bound for Step 4**:
`∑ v₁, ∑ vₜ, ∑ h ∈ rsvpActiveHops G v₁ vₜ, |pl(v₁, vₜ, h)| ≤ 8 * m * n`. -/
theorem sum_rsvpParentSet_card_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v₁ : V, ∑ vₜ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card ≤
      8 * G.edgeFinset.card * Fintype.card V := by
  rw [Finset.sum_comm]
  calc
    ∑ vₜ : V, ∑ v₁ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card
        ≤ ∑ vₜ : V, 4 * Fintype.card V * G.degree vₜ :=
          Finset.sum_le_sum fun vₜ _ ↦ sum_rsvpParentSet_card_target_le G vₜ
    _ = 4 * Fintype.card V * ∑ vₜ : V, G.degree vₜ := (Finset.mul_sum _ _ _).symm
    _ = 4 * Fintype.card V * (2 * G.edgeFinset.card) := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    _ = 8 * G.edgeFinset.card * Fintype.card V := by ring

/-- **Total active-hop bound**:
`∑ v₁, ∑ vₜ, |rsvpActiveHops G v₁ vₜ| ≤ 8 * m * n`. -/
theorem sum_rsvpActiveHops_card_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v₁ : V, ∑ vₜ : V, (rsvpActiveHops G v₁ vₜ).card ≤
      8 * G.edgeFinset.card * Fintype.card V := by
  calc
    ∑ v₁ : V, ∑ vₜ : V, (rsvpActiveHops G v₁ vₜ).card
        = ∑ v₁ : V, ∑ vₜ : V, ∑ _h ∈ rsvpActiveHops G v₁ vₜ, 1 := by
          refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun vₜ _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ v₁ : V, ∑ vₜ : V, ∑ h ∈ rsvpActiveHops G v₁ vₜ, (rsvpParentSet G v₁ vₜ h).card := by
          refine Finset.sum_le_sum fun v₁ _ ↦ Finset.sum_le_sum fun vₜ _ ↦
            Finset.sum_le_sum fun h hh ↦ (mem_rsvpActiveHops_iff.mp hh).card_pos
    _ ≤ 8 * G.edgeFinset.card * Fintype.card V := sum_rsvpParentSet_card_le G

end Papers.arxiv_2409_20157
