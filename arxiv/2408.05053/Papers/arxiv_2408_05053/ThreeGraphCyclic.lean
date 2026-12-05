module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Ta Sheng Tan, "Odd covers of
   complete graphs and hypergraphs", arXiv:2408.05053, https://arxiv.org/abs/2408.05053, DOI:
   https://doi.org/10.1016/j.ejc.2025.104299. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompletePartiteCover
public import PaperLib.Combinatorics.Hypergraph.GrahamPollak
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Odd Covers of Even Complete 3-Graphs and Odd Complete Graphs

This module formalizes Section 2 Theorem 1 and Corollary 2 of
Leader and Tan (2026), *"Odd Covers of Complete Graphs and Hypergraphs"* (`arXiv:2408.05053`),
under standard Lean axioms:

- `Papers.arxiv_2408_05053.cyclicTripartition`: the diametral cyclic tripartition `H_i` of
  `ℤ / 2kℤ` (`0 ≤ i ≤ k - 1`) into `{i, i + k}` and the two open semicircular arcs
  `{i + 1, ..., i + k - 1}` and `{i + k + 1, ..., i - 1}`.
- `Papers.arxiv_2408_05053.isCompletePartiteOddCover_cyclicTripartition`: proof that
  `{H_0, ..., H_{k - 1}}` forms a complete-`3`-partite odd cover of `K_{2k}^{(3)}` for `k ≥ 2`,
  covering every `3`-subset `1` or `3` times.
- `Papers.arxiv_2408_05053.oddCoverNumber_two_mul` and
  `Papers.arxiv_2408_05053.oddCoverNumber_even`: Theorem 1,
  establishing `b_3(2k) = k` for `k ≥ 2` and `b_3(n) = n / 2` for every even `n ≥ 4`.
- `Papers.arxiv_2408_05053.bicliqueOddCoverNumber_odd`: Corollary 2, establishing
  `b(n) = (n + 1) / 2` for every odd `n ≥ 3` via the vertex-link inequality `b(2k - 1) ≤ b_3(2k)`
  together with the odd-order Babai–Frankl lower bound.
-/

@[expose] public section

namespace Papers.arxiv_2408_05053

open Finset

section CyclicTripartition

/-- The `i`-th diametral cyclic tripartition `H_i` of `ZMod (2 * k)` (`0 ≤ i < k`):
- Part `0`: `{i, i + k}` (the two antipodal vertices on diameter `i`),
- Part `1`: `{i + 1, ..., i + k - 1}` (the first open semicircle),
- Part `2`: `{i + k + 1, ..., i - 1}` (the second open semicircle). -/
def cyclicTripartition {k : ℕ} (i : Fin k) : Fin 3 → Finset (ZMod (2 * k)) :=
  fun j ↦
    if j = 0 then {(i.1 : ZMod (2 * k)), ((i.1 + k : ℕ) : ZMod (2 * k))}
    else if j = 1 then (Finset.Ioo i.1 (i.1 + k)).image (fun t : ℕ ↦ (t : ZMod (2 * k)))
    else (Finset.Ioo (i.1 + k) (i.1 + 2 * k)).image (fun t : ℕ ↦ (t : ZMod (2 * k)))

/-- Definitional unfolding of `cyclicTripartition`. -/
lemma cyclicTripartition_def {k : ℕ} (i : Fin k) :
    cyclicTripartition i =
      fun j ↦
        if j = 0 then {(i.1 : ZMod (2 * k)), ((i.1 + k : ℕ) : ZMod (2 * k))}
        else if j = 1 then (Finset.Ioo i.1 (i.1 + k)).image (fun t : ℕ ↦ (t : ZMod (2 * k)))
        else (Finset.Ioo (i.1 + k) (i.1 + 2 * k)).image (fun t : ℕ ↦ (t : ZMod (2 * k))) := rfl

/-- Membership characterization for Part `0` (`{i, i + k}`) of `cyclicTripartition`. -/
@[simp, grind =]
theorem mem_cyclicTripartition_zero {k : ℕ} (i : Fin k) (x : ZMod (2 * k)) :
    x ∈ cyclicTripartition i 0 ↔ x.val = i.1 ∨ x.val = i.1 + k := by
  have hi : i.val < k := i.2
  have : NeZero (2 * k) := ⟨by omega⟩
  have hx : x.val < 2 * k := ZMod.val_lt x
  simp only [cyclicTripartition, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · left
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · right
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · rintro (h | h)
    · left
      apply ZMod.val_injective (2 * k)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), h]
    · right
      apply ZMod.val_injective (2 * k)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), h]

/-- Membership characterization for Part `1` (`{i + 1, ..., i + k - 1}`) of `cyclicTripartition`. -/
@[simp, grind =]
theorem mem_cyclicTripartition_one {k : ℕ} (i : Fin k) (x : ZMod (2 * k)) :
    x ∈ cyclicTripartition i 1 ↔ i.1 < x.val ∧ x.val < i.1 + k := by
  have hi : i.val < k := i.2
  have : NeZero (2 * k) := ⟨by omega⟩
  simp only [cyclicTripartition, Fin.reduceEq, ↓reduceIte, Finset.mem_image, Finset.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨ht1, ht2⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨x.val, ⟨hx1, hx2⟩, ?_⟩
    apply ZMod.val_injective (2 * k)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Membership characterization for Part `2` (`{i + k + 1, ..., i - 1}`) of `cyclicTripartition`. -/
@[simp, grind =]
theorem mem_cyclicTripartition_two {k : ℕ} (i : Fin k) (x : ZMod (2 * k)) :
    x ∈ cyclicTripartition i 2 ↔ x.val < i.1 ∨ i.1 + k < x.val := by
  have hi : i.val < k := i.2
  have : NeZero (2 * k) := ⟨by omega⟩
  have hx : x.val < 2 * k := ZMod.val_lt x
  simp only [cyclicTripartition, Fin.reduceEq, ↓reduceIte, Finset.mem_image, Finset.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [ZMod.val_natCast]
    by_cases hlt : t < 2 * k
    · rw [Nat.mod_eq_of_lt hlt]
      right
      exact ht1
    · have hmod : t % (2 * k) = t - 2 * k := by
        have hsub : t - 2 * k < 2 * k := by omega
        have heq : t = (t - 2 * k) + 2 * k := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [hmod]
      left
      omega
  · rintro (hx1 | hx2)
    · refine ⟨x.val + 2 * k, ⟨by omega, by omega⟩, ?_⟩
      apply ZMod.val_injective (2 * k)
      rw [ZMod.val_natCast, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · refine ⟨x.val, ⟨hx2, by omega⟩, ?_⟩
      apply ZMod.val_injective (2 * k)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

/-- The three parts of `cyclicTripartition i` are pairwise disjoint. -/
theorem pairwise_disjoint_cyclicTripartition {k : ℕ} (i : Fin k) :
    Pairwise (Function.onFun Disjoint (cyclicTripartition i)) := by
  intro j₁ j₂ hj
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  fin_cases j₁ <;> fin_cases j₂
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mem_cyclicTripartition_zero, mem_cyclicTripartition_one, mem_cyclicTripartition_two]
      at hx₁ hx₂ hj
    first | exact absurd rfl hj | omega

/-- Exact membership criterion for an ordered `3`-set `{a, b, c}` (`a.val < b.val < c.val`) to be
a hyperedge of `completePartiteOfParts (cyclicTripartition i)`. -/
theorem mem_completePartite_cyclicTripartition_iff {k : ℕ} [NeZero (2 * k)]
    (i : Fin k) {a b c : ZMod (2 * k)} (hab : a.val < b.val) (hbc : b.val < c.val) :
    ({a, b, c} : Finset (ZMod (2 * k))) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges ↔
      (i.1 = a.val ∧ i.1 < b.val ∧ b.val < i.1 + k ∧ i.1 + k < c.val) ∨
      (i.1 < a.val ∧ b.val = i.1 + k ∧ i.1 + k < c.val) ∨
      (a.val < i.1 ∧ i.1 = b.val ∧ i.1 < c.val ∧ c.val < i.1 + k) ∨
      (a.val < i.1 ∧ i.1 < b.val ∧ c.val = i.1 + k) := by
  have hdisj := pairwise_disjoint_cyclicTripartition i
  have hab_ne : a ≠ b := fun h ↦ by subst h; omega
  have hac_ne : a ≠ c := fun h ↦ by subst h; omega
  have hbc_ne : b ≠ c := fun h ↦ by subst h; omega
  have hcard : ({a, b, c} : Finset (ZMod (2 * k))).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩
  rw [TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges]
  constructor
  · rintro ⟨_, _, hall⟩
    obtain ⟨x₀, hx₀⟩ := hall 0
    obtain ⟨x₁, hx₁⟩ := hall 1
    obtain ⟨x₂, hx₂⟩ := hall 2
    rcases Finset.mem_inter.mp hx₀ with ⟨hx₀_mem, hx₀_p⟩
    rcases Finset.mem_inter.mp hx₁ with ⟨hx₁_mem, hx₁_p⟩
    rcases Finset.mem_inter.mp hx₂ with ⟨hx₂_mem, hx₂_p⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀_mem hx₁_mem hx₂_mem
    rcases hx₀_mem with rfl | rfl | rfl <;>
      rcases hx₁_mem with rfl | rfl | rfl <;>
      rcases hx₂_mem with rfl | rfl | rfl
    all_goals
      first
      | exact absurd hx₁_p (Finset.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) hx₀_p)
      | exact absurd hx₂_p (Finset.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) hx₀_p)
      | exact absurd hx₂_p (Finset.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) hx₁_p)
      | (simp only [mem_cyclicTripartition_zero, mem_cyclicTripartition_one,
          mem_cyclicTripartition_two] at hx₀_p hx₁_p hx₂_p
         omega)
  · rintro (h1 | h2 | h3 | h4)
    · refine ⟨hcard, hdisj, fun j ↦ ?_⟩
      fin_cases j
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_zero i a).mpr (Or.inl h1.1.symm)⟩⟩
      · exact ⟨b, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_one i b).mpr ⟨h1.2.1, h1.2.2.1⟩⟩⟩
      · exact ⟨c, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_two i c).mpr (Or.inr h1.2.2.2)⟩⟩
    · refine ⟨hcard, hdisj, fun j ↦ ?_⟩
      fin_cases j
      · exact ⟨b, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_zero i b).mpr (Or.inr h2.2.1)⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_one i a).mpr ⟨h2.1, by omega⟩⟩⟩
      · exact ⟨c, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_two i c).mpr (Or.inr h2.2.2)⟩⟩
    · refine ⟨hcard, hdisj, fun j ↦ ?_⟩
      fin_cases j
      · exact ⟨b, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_zero i b).mpr (Or.inl h3.2.1.symm)⟩⟩
      · exact ⟨c, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_one i c).mpr ⟨h3.2.2.1, h3.2.2.2⟩⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_two i a).mpr (Or.inl h3.1)⟩⟩
    · refine ⟨hcard, hdisj, fun j ↦ ?_⟩
      fin_cases j
      · exact ⟨c, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_zero i c).mpr (Or.inr h4.2.2)⟩⟩
      · exact ⟨b, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_one i b).mpr ⟨h4.2.1, by omega⟩⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨by simp, (mem_cyclicTripartition_two i a).mpr (Or.inl h4.1)⟩⟩

end CyclicTripartition

section OddCoverProof

private lemma exists_ordered_triple_of_card_three {k : ℕ} [NeZero (2 * k)]
    {e : Finset (ZMod (2 * k))} (he : e.card = 3) :
    ∃ a b c : ZMod (2 * k), a.val < b.val ∧ b.val < c.val ∧ e = {a, b, c} := by
  let vals := e.image ZMod.val
  have hvals_card : vals.card = 3 := by
    rw [Finset.card_image_of_injective e (ZMod.val_injective (2 * k)), he]
  let s := vals.sort (· ≤ ·)
  have hs_len : s.length = 3 := by
    rw [Finset.length_sort, hvals_card]
  have hs_nd : s.Nodup := Finset.sort_nodup _ _
  have hs_sorted : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  rcases List.length_eq_three.mp hs_len with ⟨u, v, w, hs_eq⟩
  rw [hs_eq] at hs_nd hs_sorted
  have huv : u < v := lt_of_le_of_ne
    ((List.pairwise_cons.mp hs_sorted).1 v List.mem_cons_self)
    (fun h ↦ (List.nodup_cons.mp hs_nd).1 (h ▸ List.mem_cons_self))
  have hs_sorted2 : ([v, w] : List ℕ).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hs_sorted).2
  have hs_nd2 : ([v, w] : List ℕ).Nodup := (List.nodup_cons.mp hs_nd).2
  have hvw : v < w := lt_of_le_of_ne
    ((List.pairwise_cons.mp hs_sorted2).1 w List.mem_cons_self)
    (fun h ↦ (List.nodup_cons.mp hs_nd2).1 (h ▸ List.mem_cons_self))
  have hvals_eq : vals = {u, v, w} := by
    have h1 : vals = s.toFinset := (Finset.sort_toFinset _ _).symm
    rw [h1, hs_eq]
    ext z
    simp
  have hu_mem : u ∈ vals := by simp [hvals_eq]
  have hv_mem : v ∈ vals := by simp [hvals_eq]
  have hw_mem : w ∈ vals := by simp [hvals_eq]
  obtain ⟨a, hae, rfl⟩ := Finset.mem_image.mp hu_mem
  obtain ⟨b, hbe, rfl⟩ := Finset.mem_image.mp hv_mem
  obtain ⟨c, hce, rfl⟩ := Finset.mem_image.mp hw_mem
  have hab_ne : a ≠ b := fun h ↦ by subst h; omega
  have hac_ne : a ≠ c := fun h ↦ by subst h; omega
  have hbc_ne : b ≠ c := fun h ↦ by subst h; omega
  have hsub : ({a, b, c} : Finset (ZMod (2 * k))) ⊆ e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset (ZMod (2 * k))).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩
  exact ⟨a, b, c, huv, hvw, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

private lemma card_filter_cyclicTripartition_mod_two {k : ℕ} [NeZero (2 * k)]
    {a b c : ZMod (2 * k)} (hab : a.val < b.val) (hbc : b.val < c.val) :
    #{i : Fin k | ({a, b, c} : Finset (ZMod (2 * k))) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts
          (cyclicTripartition i)).edges} % 2 = 1 := by
  have ha_lt : a.val < 2 * k := ZMod.val_lt a
  have hb_lt : b.val < 2 * k := ZMod.val_lt b
  have hc_lt : c.val < 2 * k := ZMod.val_lt c
  by_cases hb_opp_a : b.val = a.val + k
  · let i₀ : Fin k := ⟨c.val - k, by omega⟩
    have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
          {i₀} := by
      ext i
      have hi : i.1 < k := i.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton, Fin.ext_iff]
      dsimp only [i₀]
      omega
    rw [hset, Finset.card_singleton]
  · by_cases hc_opp_a : c.val = a.val + k
    · by_cases hb_lt_k : b.val < k
      · let i₀ : Fin k := ⟨b.val, hb_lt_k⟩
        have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
              {i₀} := by
          ext i
          have hi : i.1 < k := i.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton,
            Fin.ext_iff]
          dsimp only [i₀]
          omega
        rw [hset, Finset.card_singleton]
      · let i₀ : Fin k := ⟨b.val - k, by omega⟩
        have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
              {i₀} := by
          ext i
          have hi : i.1 < k := i.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton,
            Fin.ext_iff]
          dsimp only [i₀]
          omega
        rw [hset, Finset.card_singleton]
    · by_cases hc_opp_b : c.val = b.val + k
      · let i₀ : Fin k := ⟨a.val, by omega⟩
        have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
              {i₀} := by
          ext i
          have hi : i.1 < k := i.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton,
            Fin.ext_iff]
          dsimp only [i₀]
          omega
        rw [hset, Finset.card_singleton]
      · by_cases hc_lt_ak : c.val < a.val + k
        · by_cases hb_lt_k : b.val < k
          · let i₀ : Fin k := ⟨b.val, hb_lt_k⟩
            have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
                (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
                  {i₀} := by
              ext i
              have hi : i.1 < k := i.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton,
                Fin.ext_iff]
              dsimp only [i₀]
              omega
            rw [hset, Finset.card_singleton]
          · let i₀ : Fin k := ⟨b.val - k, by omega⟩
            have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
                (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
                  {i₀} := by
              ext i
              have hi : i.1 < k := i.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton,
                Fin.ext_iff]
              dsimp only [i₀]
              omega
            rw [hset, Finset.card_singleton]
        · by_cases hak_lt_b : a.val + k < b.val
          · let i₀ : Fin k := ⟨c.val - k, by omega⟩
            have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
                (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
                  {i₀} := by
              ext i
              have hi : i.1 < k := i.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton,
                Fin.ext_iff]
              dsimp only [i₀]
              omega
            rw [hset, Finset.card_singleton]
          · by_cases hbk_lt_c : b.val + k < c.val
            · let i₀ : Fin k := ⟨a.val, by omega⟩
              have hset : Finset.univ.filter (fun i : Fin k ↦ ({a, b, c} : Finset (ZMod (2 * k))) ∈
                  (TauCeti.UniformHypergraph.completePartiteOfParts (cyclicTripartition i)).edges) =
                    {i₀} := by
                ext i
                have hi : i.1 < k := i.2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_singleton,
                  Fin.ext_iff]
                dsimp only [i₀]
                omega
              rw [hset, Finset.card_singleton]
            · by_cases hb_lt_k : b.val < k
              · let i₁ : Fin k := ⟨a.val, by omega⟩
                let i₂ : Fin k := ⟨b.val, hb_lt_k⟩
                let i₃ : Fin k := ⟨c.val - k, by omega⟩
                have hset : Finset.univ.filter (fun i : Fin k ↦
                    ({a, b, c} : Finset (ZMod (2 * k))) ∈
                      (TauCeti.UniformHypergraph.completePartiteOfParts
                        (cyclicTripartition i)).edges) =
                        {i₁, i₂, i₃} := by
                  ext i
                  have hi : i.1 < k := i.2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_insert,
                    Finset.mem_singleton, Fin.ext_iff]
                  dsimp only [i₁, i₂, i₃]
                  omega
                have h12 : i₁ ≠ i₂ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
                have h13 : i₁ ≠ i₃ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i₁, i₃] at this; omega
                have h23 : i₂ ≠ i₃ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i₂, i₃] at this; omega
                rw [hset, Finset.card_eq_three.mpr ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩]
              · let i₁ : Fin k := ⟨a.val, by omega⟩
                let i₂ : Fin k := ⟨b.val - k, by omega⟩
                let i₃ : Fin k := ⟨c.val - k, by omega⟩
                have hset : Finset.univ.filter (fun i : Fin k ↦
                    ({a, b, c} : Finset (ZMod (2 * k))) ∈
                      (TauCeti.UniformHypergraph.completePartiteOfParts
                        (cyclicTripartition i)).edges) =
                        {i₁, i₂, i₃} := by
                  ext i
                  have hi : i.1 < k := i.2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    mem_completePartite_cyclicTripartition_iff i hab hbc, Finset.mem_insert,
                    Finset.mem_singleton, Fin.ext_iff]
                  dsimp only [i₁, i₂, i₃]
                  omega
                have h12 : i₁ ≠ i₂ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
                have h13 : i₁ ≠ i₃ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i₁, i₃] at this; omega
                have h23 : i₂ ≠ i₃ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i₂, i₃] at this; omega
                rw [hset, Finset.card_eq_three.mpr ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩]

/-- For every `k ≥ 1`, the `k` diametral cyclic tripartitions `cyclicTripartition` form a
complete-`3`-partite odd cover of `K_{2k}^{(3)}` on `ZMod (2 * k)`. -/
theorem isCompletePartiteOddCover_cyclicTripartition {k : ℕ} [NeZero (2 * k)] :
    TauCeti.UniformHypergraph.IsCompletePartiteOddCover Finset.univ
      (cyclicTripartition (k := k))
      (TauCeti.UniformHypergraph.complete 3 (ZMod (2 * k))) := by
  refine ⟨fun i _ ↦ pairwise_disjoint_cyclicTripartition i, fun e ↦ ?_⟩
  by_cases he : e.card = 3
  · have hmem : e ∈ (TauCeti.UniformHypergraph.complete 3 (ZMod (2 * k))).edges :=
      TauCeti.UniformHypergraph.mem_edges_complete.mpr he
    simp only [hmem, ↓reduceIte]
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_ordered_triple_of_card_three he
    exact card_filter_cyclicTripartition_mod_two hab hbc
  · have hnot : e ∉ (TauCeti.UniformHypergraph.complete 3 (ZMod (2 * k))).edges := by
      simp [he]
    have hemp : Finset.univ.filter (fun i : Fin k ↦
        e ∈ (TauCeti.UniformHypergraph.completePartiteOfParts
          (cyclicTripartition i)).edges) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hmem
      exact he (TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges.mp hmem).1
    simp [hnot, hemp]

end OddCoverProof

section TheoremOneAndCorollaryTwo

/-- Upper bound in Theorem 1: `b_3(2k) ≤ k` for every `k ≥ 2`. -/
theorem oddCoverNumber_two_mul_le {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (2 * k) ≤ k := by
  have : NeZero (2 * k) := ⟨by omega⟩
  exact TauCeti.UniformHypergraph.oddCoverNumber_le_of_isCompletePartiteOddCover
    (ZMod.card (2 * k)) isCompletePartiteOddCover_cyclicTripartition

/-- **Theorem 1 (`\label{theorem_b3_even}`, parameterized form)**: `b_3(2k) = k` for every
`k ≥ 2`. -/
theorem oddCoverNumber_two_mul {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (2 * k) = k := by
  apply le_antisymm (oddCoverNumber_two_mul_le hk)
  have hge := TauCeti.UniformHypergraph.threeUniform_oddCoverNumber_ge_half
    (n := 2 * k) (by omega)
  omega

/-- **Theorem 1**: for every even `n ≥ 4`, `b_3(n) = n / 2`. -/
theorem oddCoverNumber_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 n = n / 2 := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 2 ≤ k := by omega
  have h2 : k + k = 2 * k := by omega
  rw [h2, oddCoverNumber_two_mul hk]
  omega

/-- **Corollary 2**: for every odd `n ≥ 3`, `b(n) = (n + 1) / 2`. -/
theorem bicliqueOddCoverNumber_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    SimpleGraph.bicliqueOddCoverNumber n = (n + 1) / 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  have hge : k + 1 ≤ SimpleGraph.bicliqueOddCoverNumber (2 * k + 1) :=
    SimpleGraph.odd_bicliqueOddCoverNumber_ge hk
  have hle : SimpleGraph.bicliqueOddCoverNumber (2 * k + 1) ≤ k + 1 := by
    rw [SimpleGraph.bicliqueOddCoverNumber_eq_oddCoverNumber]
    have hlink := TauCeti.UniformHypergraph.oddCoverNumber_le_oddCoverNumber_succ 1 (2 * k + 1)
    have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2k, oddCoverNumber_two_mul (by omega : 2 ≤ k + 1)] at hlink
    exact hlink
  omega

end TheoremOneAndCorollaryTwo

end Papers.arxiv_2408_05053
