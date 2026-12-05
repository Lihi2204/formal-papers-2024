module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boštjan Brešar, Jaka Hedžet, Michael A.
   Henning, "Spreading in claw-free cubic graphs", arXiv:2411.14889,
   https://arxiv.org/abs/2411.14889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14889.Necklaces
public import Papers.arxiv_2411_14889.ThreePercolation
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# `2`-Percolation and `(2, q)`-Spreading in Claw-Free Cubic Graphs

Formalization of Section 4 of `arXiv:2411.14889` (*Spreading in claw-free cubic graphs*):
the exact `2`-percolation number `m(N_k, 2) = u(N_k) + 1` of diamond-necklaces
(`prop:2percolation-diamond-neck`), the separating triangle-unit lemma (`lem:special triangle
unit`), a `14`-vertex counterexample to the distance-`2` condition in `obs:adjacent units`
together with its sharp adjacency repair, the classification theorem `m(G, 2) = u(G) + 1` if
`G ∈ 𝒩_cubic` and `u(G)` otherwise (`thm:2percolation`), and its corollary for `(2, q)`-spreading
(`q ≥ 3`, `cor:2percolation`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_14889.unitCount_le_percolationNumber_two`,
  `Papers.arxiv_2411_14889.unitCount_le_neighborPercolationNum_two`
- `Papers.arxiv_2411_14889.percolationNumber_diamondNecklace_two`,
  `Papers.arxiv_2411_14889.neighborPercolationNum_diamondNecklace_two`,
  `Papers.arxiv_2411_14889.prop_2percolation_diamond_neck`,
  `Papers.arxiv_2411_14889.prop_2percolation_diamond_neck_percolationNumber`
- `Papers.arxiv_2411_14889.lem_special_triangle_unit_card`,
  `Papers.arxiv_2411_14889.lem_special_triangle_unit`
- `Papers.arxiv_2411_14889.adjacentUnitsCounterexampleEdges`,
  `Papers.arxiv_2411_14889.adjacentUnitsCounterexampleGraph`,
  `Papers.arxiv_2411_14889.obs_adjacent_units_counterexample`,
  `Papers.arxiv_2411_14889.obs_adjacent_units_subset`,
  `Papers.arxiv_2411_14889.obs_adjacent_units`
- `Papers.arxiv_2411_14889.percolationNumber_two_eq_unitCount_of_not_inNCubic`,
  `Papers.arxiv_2411_14889.thm_2percolation`,
  `Papers.arxiv_2411_14889.thm_2percolation_percolationNumber`,
  `Papers.arxiv_2411_14889.cor_2percolation`,
  `Papers.arxiv_2411_14889.cor_2percolation_three`

## Source correspondence & errata

- `revised.tex`, Section 4 (`\label{sec:2-percolation}`, lines
  1011–1344).
- Minor, repairable discrepancy in `obs:adjacent units` (`revised.tex:1133-1139`): replacing
  `G.Adj v v₁` with `G.dist v₁ u = 2` fails on `adjacentUnitsCounterexampleGraph` (`14` vertices);
  repaired via `G.Adj v v₁`. Similarly, Case 3 of `thm:2percolation` (`revised.tex:1306`) chooses
  a dominating vertex of `U₁` when `U₁` is a diamond-unit double-bonded to `T₁`.
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 1. Lower Bound and Diamond-Necklaces (`prop:2percolation-diamond-neck`) -/

section DiamondNecklacePercolation

variable {V : Type*}

private lemma unit_nonempty {G : SimpleGraph V} {U : Set V} (hU : U ∈ units G) : U.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h0 ↦ (isPartition_units G).1 (h0 ▸ hU)

private lemma isPercolatingSet_inter_unit_nonempty [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {U : Set V} (hU : U ∈ units G) {S : Set V}
    (hS : IsPercolatingSet G 2 S) : (S ∩ U).Nonempty := by
  refine lem_subgraph_condition_set (r := 2) le_rfl (unit_nonempty hU) (fun v hv ↦ ?_) hS
  rw [← (Set.toFinite _).cast_ncard_eq]
  exact_mod_cast
    (ncard_neighborSet_sdiff_unit_le_one hconn hcf hreg hne hU hv).trans_lt (by omega)

private lemma isDominatingInUnit_of_ncard_inter_le_one [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) {D : Set V}
    (hD : D ∈ diamondUnits G) {S : Set V} (hS : IsPercolatingSet G 2 S)
    (hle : (S ∩ D).ncard ≤ 1) {x : V} (hxS : x ∈ S) (hxD : x ∈ D) :
    IsDominatingInUnit G D x := by
  obtain ⟨a, b, c, d, hab, _, _, _, _, _, hDeq, nab, _, _, _, _, _,
    hdomc, hdomd, hNc, hNd, ⟨wa, hwa, hwa_u⟩, ⟨wb, hwb, hwb_u⟩, _⟩ :=
    diamondUnit_structure hcf hreg hD
  have hnot_dom : ∀ p q w : V, p ∈ D → q ∈ D → p ≠ q → ¬ G.Adj p q →
      (w ∉ D ∧ G.Adj q w) → (∀ y, y ∉ D ∧ G.Adj q y → y = w) →
      D = {p, q, c, d} → p = x → False := by
    rintro p q w _ hqD hpq npq ⟨_, _⟩ hw_u hDeq' rfl
    let H : Set V := D \ {p}
    have hHne : H.Nonempty := ⟨q, hqD, hpq.symm⟩
    have hHdeg : ∀ z ∈ H, (G.neighborSet z \ H).encard < (2 : ℕ∞) := by
      intro z ⟨hzD, hzp⟩
      rw [← (Set.toFinite _).cast_ncard_eq]
      have hz_cases : z = q ∨ z = c ∨ z = d := by
        rw [hDeq'] at hzD
        rcases hzD with rfl | rfl | rfl | rfl
        · exact (hzp rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hz_cases with rfl | rfl | rfl
      · have hsub : G.neighborSet z \ H ⊆ ({w} : Set V) := by
          rintro y ⟨gzy, hyH⟩
          by_cases hyD : y ∈ D
          · have hyp : y = p := by_contra fun hne ↦ hyH ⟨hyD, hne⟩
            exact absurd (hyp ▸ gzy.symm) npq
          · exact Set.mem_singleton_iff.mpr (hw_u y ⟨hyD, gzy⟩)
        exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (by rw [Set.ncard_singleton]; omega)
      · have hsub : G.neighborSet z \ H ⊆ ({p} : Set V) := fun y ⟨gzy, hyH⟩ ↦
          Set.mem_singleton_iff.mpr (by_contra fun hyp ↦ hyH ⟨hNc gzy, hyp⟩)
        exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (by rw [Set.ncard_singleton]; omega)
      · have hsub : G.neighborSet z \ H ⊆ ({p} : Set V) := fun y ⟨gzy, hyH⟩ ↦
          Set.mem_singleton_iff.mpr (by_contra fun hyp ↦ hyH ⟨hNd gzy, hyp⟩)
        exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (by rw [Set.ncard_singleton]; omega)
    obtain ⟨y, hyS, hyD, hyp⟩ := lem_subgraph_condition_set (r := 2) le_rfl hHne hHdeg hS
    have hpair : ({p, y} : Set V) ⊆ S ∩ D := by
      rintro z (rfl | rfl)
      · exact ⟨hxS, hxD⟩
      · exact ⟨hyS, hyD⟩
    have h2 := (Set.ncard_pair (Ne.symm hyp)).symm.trans_le
      (Set.ncard_le_ncard hpair ((Set.toFinite D).subset Set.inter_subset_right))
    omega
  have hxmem : x ∈ ({a, b, c, d} : Set V) := hDeq ▸ hxD
  rcases hxmem with hxa | hxb | hxc | hxd
  · exact (hnot_dom a b wb (hDeq ▸ by simp) (hDeq ▸ by simp) hab nab hwb
      (fun y hy ↦ hwb_u y hy) hDeq hxa.symm).elim
  · have hDeq' : D = {b, a, c, d} := by
      rw [hDeq]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact (hnot_dom b a wa (hDeq ▸ by simp) (hDeq ▸ by simp) hab.symm
      (fun h ↦ nab h.symm) hwa (fun y hy ↦ hwa_u y hy) hDeq' hxb.symm).elim
  · exact hxc ▸ hdomc
  · exact hxd ▸ hdomd

/-- Every `2`-percolating set of a connected claw-free cubic graph `G ≇ K₄` meets every unit,
so `u(G) ≤ m(G, 2)`. -/
theorem unitCount_le_percolationNumber_two [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) : unitCount G ≤ percolationNumber G 2 := by
  refine le_percolationNumber_iff.mpr fun S hS ↦ ?_
  classical
  let f : Set V → V := fun U ↦ if hU : U ∈ units G then
    (isPercolatingSet_inter_unit_nonempty hconn hcf hreg hne hU hS).choose
    else hconn.nonempty.some
  have hf_mem : ∀ U ∈ units G, f U ∈ S := fun U hU ↦ by
    simp only [f, hU, ↓reduceDIte]
    exact (isPercolatingSet_inter_unit_nonempty hconn hcf hreg hne hU hS).choose_spec.1
  have hf_inj : Set.InjOn f (units G) := fun U hU W hW heq ↦ by
    have hmemU : f U ∈ U := by
      simp only [f, hU, ↓reduceDIte]
      exact (isPercolatingSet_inter_unit_nonempty hconn hcf hreg hne hU hS).choose_spec.2
    have hmemW : f W ∈ W := by
      simp only [f, hW, ↓reduceDIte]
      exact (isPercolatingSet_inter_unit_nonempty hconn hcf hreg hne hW hS).choose_spec.2
    exact (eq_or_disjoint_of_mem_units hU hW).resolve_right
      (Set.not_disjoint_iff.mpr ⟨f U, hmemU, heq ▸ hmemW⟩)
  simpa [unitCount_def] using Set.ncard_le_ncard_of_injOn f hf_mem hf_inj (Set.toFinite S)

/-- Finset percolation number form of `unitCount_le_percolationNumber_two`. -/
theorem unitCount_le_neighborPercolationNum_two [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) : unitCount G ≤ G.neighborPercolationNum 2 :=
  (unitCount_le_percolationNumber_two hconn hcf hreg hne).trans_eq
    (percolationNumber_eq_neighborPercolationNum G 2)

/-- For `k ≥ 2`, the `2`-percolation number of the diamond-necklace `N_k` is `k + 1`. -/
theorem percolationNumber_diamondNecklace_two {k : ℕ} (hk : 2 ≤ k) :
    percolationNumber (diamondNecklace k) 2 = k + 1 := by
  let G := diamondNecklace k
  refine le_antisymm ?_ ?_
  · let S : Set (Fin k × Fin 4) :=
      insert (⟨0, by omega⟩, (3 : Fin 4)) (Set.range fun i : Fin k ↦ (i, (2 : Fin 4)))
    let C : Set (Fin k × Fin 4) := percolationClosure G 2 S
    have hScard : S.ncard = k + 1 := by
      have hnot : (⟨0, by omega⟩, (3 : Fin 4)) ∉
          Set.range fun i : Fin k ↦ (i, (2 : Fin 4)) := by
        rintro ⟨i, hi⟩
        simp at hi
      rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_range_of_injective (fun _ _ h ↦ congrArg Prod.fst h), Nat.card_fin]
    have hmem_inf : ∀ {x y z : Fin k × Fin 4}, y ≠ z →
        G.Adj x y → G.Adj x z → y ∈ C → z ∈ C → x ∈ C := by
      intro x y z hyz gxy gxz hyC hzC
      refine mem_percolationClosure_of_encard_le ?_
      have hpair : ({y, z} : Set (Fin k × Fin 4)) ⊆ G.neighborSet x ∩ C := by
        rintro w (rfl | rfl)
        · exact ⟨gxy, hyC⟩
        · exact ⟨gxz, hzC⟩
      calc (2 : ℕ∞) = ({y, z} : Set (Fin k × Fin 4)).encard := (Set.encard_pair hyz).symm
        _ ≤ (G.neighborSet x ∩ C).encard := Set.encard_le_encard hpair
    have hdom_all : ∀ i : Fin k, (i, (2 : Fin 4)) ∈ C → (i, (3 : Fin 4)) ∈ C →
        (i, (0 : Fin 4)) ∈ C ∧ (i, (1 : Fin 4)) ∈ C := fun i h2 h3 ↦ by
      have hne23 : (i, (2 : Fin 4)) ≠ (i, (3 : Fin 4)) := by simp
      have hadj02 : G.Adj (i, 0) (i, 2) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      have hadj03 : G.Adj (i, 0) (i, 3) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      have hadj12 : G.Adj (i, 1) (i, 2) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      have hadj13 : G.Adj (i, 1) (i, 3) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      exact ⟨hmem_inf hne23 hadj02 hadj03 h2 h3, hmem_inf hne23 hadj12 hadj13 h2 h3⟩
    have hind : ∀ m : ℕ, (hm : m < k) → ∀ s : Fin 4, (⟨m, hm⟩, s) ∈ C := by
      intro m
      induction m with
      | zero =>
        intro hm s
        have h2 : (⟨0, hm⟩, (2 : Fin 4)) ∈ C :=
          subset_percolationClosure G 2 S (Or.inr ⟨⟨0, hm⟩, rfl⟩)
        have h3 : (⟨0, hm⟩, (3 : Fin 4)) ∈ C :=
          subset_percolationClosure G 2 S (Or.inl rfl)
        obtain ⟨h0, h1⟩ := hdom_all ⟨0, hm⟩ h2 h3
        fin_cases s <;> assumption
      | succ m ih =>
        intro hm s
        let im : Fin k := ⟨m, by omega⟩
        let im1 : Fin k := ⟨m + 1, hm⟩
        have h0_prev : (im, (0 : Fin 4)) ∈ C := ih (by omega) 0
        have h2_cur : (im1, (2 : Fin 4)) ∈ C :=
          subset_percolationClosure G 2 S (Or.inr ⟨im1, rfl⟩)
        have hne_cross : (im, (0 : Fin 4)) ≠ (im1, (2 : Fin 4)) := by
          intro h; simp [im, im1] at h
        have hadj_cross : G.Adj (im1, 1) (im, 0) := by
          rw [diamondNecklace_adj]
          refine Or.inr ⟨fun h ↦ by simp [im, im1] at h, Or.inr ⟨rfl, rfl, ?_⟩⟩
          simp [im, im1, Nat.mod_eq_of_lt hm]
        have hadj_in : G.Adj (im1, 1) (im1, 2) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have h1_cur : (im1, (1 : Fin 4)) ∈ C :=
          hmem_inf hne_cross hadj_cross hadj_in h0_prev h2_cur
        have hadj31 : G.Adj (im1, 3) (im1, 1) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have hadj32 : G.Adj (im1, 3) (im1, 2) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have h3_cur : (im1, (3 : Fin 4)) ∈ C :=
          hmem_inf (by simp) hadj31 hadj32 h1_cur h2_cur
        have h0_cur : (im1, (0 : Fin 4)) ∈ C := (hdom_all im1 h2_cur h3_cur).1
        fin_cases s
        · exact h0_cur
        · exact h1_cur
        · exact h2_cur
        · exact h3_cur
    have hperc : IsPercolatingSet G 2 S := (isPercolatingSet_iff G 2 S).mpr
      (Set.eq_univ_iff_forall.mpr fun ⟨i, s⟩ ↦ hind i.val i.isLt s)
    exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq hScard
  · refine le_percolationNumber_iff.mpr fun S hS ↦ ?_
    by_contra! hlt
    have hSle : S.ncard ≤ k := by omega
    have hconn := connected_diamondNecklace hk
    have hcf := isClawFree_diamondNecklace hk
    have hreg := isRegularOfDegree_diamondNecklace hk
    have hneK4 := isEmpty_iso_completeGraph_fin_four_diamondNecklace hk
    let Sf : Finset (Fin k × Fin 4) := (Set.toFinite S).toFinset
    have hSf : (Sf : Set (Fin k × Fin 4)) = S := Set.Finite.coe_toFinset _
    have hSf_card : Sf.card = S.ncard := by rw [← Set.ncard_coe_finset, hSf]
    have hfilter_coe : ∀ i : Fin k,
        ((Sf.filter fun u ↦ u.1 = i : Finset (Fin k × Fin 4)) : Set (Fin k × Fin 4)) =
          S ∩ diamondNecklaceUnit k i := fun i ↦ by
      ext u; simp [Sf]
    have hge1 : ∀ i : Fin k, 1 ≤ (Sf.filter fun u ↦ u.1 = i).card := fun i ↦ by
      have hU : diamondNecklaceUnit k i ∈ units G := by
        rw [units_diamondNecklace hk]; exact ⟨i, rfl⟩
      have hne := isPercolatingSet_inter_unit_nonempty hconn hcf hreg hneK4 hU hS
      rw [← hfilter_coe i, Finset.coe_nonempty, Finset.nonempty_iff_ne_empty] at hne
      exact Nat.pos_of_ne_zero (mt Finset.card_eq_zero.mp hne)
    have hsum : Sf.card = ∑ i : Fin k, (Sf.filter fun u ↦ u.1 = i).card := by
      have hbi : Sf = Finset.univ.biUnion fun i : Fin k ↦ Sf.filter fun u ↦ u.1 = i := by
        ext u; simp
      have hpwd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
          fun i ↦ Sf.filter fun u ↦ u.1 = i := fun i _ j _ hij ↦
        Finset.disjoint_left.mpr fun u hui huj ↦ hij
          ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
      conv_lhs => rw [hbi, Finset.card_biUnion hpwd]
    have heq1 : ∀ i : Fin k, (S ∩ diamondNecklaceUnit k i).ncard = 1 := fun i ↦ by
      rw [← hfilter_coe i, Set.ncard_coe_finset]
      by_contra hne1
      have hgt1 : 2 ≤ (Sf.filter fun u ↦ u.1 = i).card := by have := hge1 i; omega
      have hadd := Finset.add_sum_erase Finset.univ
        (fun j : Fin k ↦ (Sf.filter fun u ↦ u.1 = j).card) (Finset.mem_univ i)
      have hrest : k - 1 ≤ ∑ j ∈ Finset.univ.erase i, (Sf.filter fun u ↦ u.1 = j).card := by
        have h1 : k - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
          simp [Finset.card_erase_of_mem]
        rw [h1]
        exact Finset.sum_le_sum fun j _ ↦ hge1 j
      omega
    have hS_dom : ∀ x ∈ S, x.2 = 2 ∨ x.2 = 3 := fun x hxS ↦ by
      have hD : diamondNecklaceUnit k x.1 ∈ diamondUnits G := by
        rw [diamondUnits_diamondNecklace hk]; exact ⟨x.1, rfl⟩
      have hdom := isDominatingInUnit_of_ncard_inter_le_one hcf hreg hD hS
        (heq1 x.1).le hxS (mem_diamondNecklaceUnit_iff.mpr rfl)
      rcases (isDominatingInUnit_diamondNecklaceUnit hk x.1 x).mp hdom with h2 | h3
      · exact Or.inl (congrArg Prod.snd h2)
      · exact Or.inr (congrArg Prod.snd h3)
    have hHne : (Sᶜ : Set (Fin k × Fin 4)).Nonempty := by
      by_contra hempty
      have huniv : S = Set.univ := by
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty; exact hempty
      have hcardV : S.ncard = 4 * k := by
        rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
        omega
      omega
    have hHdeg : ∀ v ∈ (Sᶜ : Set (Fin k × Fin 4)),
        (G.neighborSet v \ Sᶜ).encard < (2 : ℕ∞) := fun v _ ↦ by
      rw [← (Set.toFinite _).cast_ncard_eq]
      have hsub : G.neighborSet v \ Sᶜ ⊆ S ∩ diamondNecklaceUnit k v.1 := by
        rintro w ⟨hvw, hwnot⟩
        have hwS : w ∈ S := by_contra fun h ↦ hwnot h
        have hw1 : w.1 = v.1 := by
          by_contra hne
          rw [mem_neighborSet, diamondNecklace_adj] at hvw
          rcases hvw with ⟨hvw1, _⟩ | ⟨_, h2⟩
          · exact hne hvw1.symm
          · rcases hS_dom w hwS with h23 | h23 <;>
              rcases h2 with ⟨_, h', _⟩ | ⟨h', _⟩ <;> simp [h23] at h'
        exact ⟨hwS, mem_diamondNecklaceUnit_iff.mpr hw1⟩
      exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
        (by rw [heq1 v.1]; omega)
    obtain ⟨x, hxS, hxC⟩ := lem_subgraph_condition_set (r := 2) le_rfl hHne hHdeg hS
    exact hxC hxS

/-- Finset percolation number form of `percolationNumber_diamondNecklace_two`. -/
theorem neighborPercolationNum_diamondNecklace_two {k : ℕ} (hk : 2 ≤ k) :
    (diamondNecklace k).neighborPercolationNum 2 = k + 1 :=
  (percolationNumber_eq_neighborPercolationNum (diamondNecklace k) 2).symm.trans
    (percolationNumber_diamondNecklace_two hk)

/-- **`prop:2percolation-diamond-neck`** (`percolationNumber` form): every diamond-necklace
`G ∈ 𝒩_cubic` satisfies `m(G, 2) = u(G) + 1`. -/
theorem prop_2percolation_diamond_neck_percolationNumber {V : Type*} {G : SimpleGraph V}
    (hG : InNCubic G) : percolationNumber G 2 = unitCount G + 1 := by
  obtain ⟨k, hk, ⟨e⟩⟩ := inNCubic_iff.mp hG
  rw [Iso.percolationNumber_eq e 2, Iso.unitCount_eq e, unitCount_diamondNecklace hk,
    percolationNumber_diamondNecklace_two hk]

/-- **`prop:2percolation-diamond-neck`**: every diamond-necklace `G ∈ 𝒩_cubic` satisfies
`b_2(G) = u(G) + 1`. -/
theorem prop_2percolation_diamond_neck {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : InNCubic G) : G.neighborPercolationNum 2 = unitCount G + 1 :=
  (percolationNumber_eq_neighborPercolationNum G 2).symm.trans
    (prop_2percolation_diamond_neck_percolationNumber hG)

end DiamondNecklacePercolation

/-! ### 2. Separating Triangle-Unit Lemma (`lem:special triangle unit`) -/

section SpecialTriangleUnit

private lemma exists_walk_to_set_first {V : Type*} {G : SimpleGraph V} {T : Set V} {x y : V}
    (p : G.Walk x y) (hx : x ∉ T) (hy : y ∈ T) :
    ∃ w : V, ∃ hw : w ∉ T, ∃ t ∈ T, G.Adj w t ∧
      (G.induce (Tᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨w, hw⟩ := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons x u y hadj q ih =>
    by_cases hu : u ∈ T
    · exact ⟨x, hx, u, hu, hadj, Reachable.rfl⟩
    · obtain ⟨w, hw, t, ht, hwt, hr⟩ := ih hu hy
      exact ⟨w, hw, t, ht, hwt,
        (SimpleGraph.Adj.reachable (G := G.induce (Tᶜ : Set V))
          (show (G.induce (Tᶜ : Set V)).Adj ⟨x, hx⟩ ⟨u, hu⟩ from hadj)).trans hr⟩

private lemma exists_adj_of_component {V : Type*} {G : SimpleGraph V} {T : Set V}
    (hconn : G.Connected) (hne : T.Nonempty)
    (C : (G.induce (Tᶜ : Set V)).ConnectedComponent) :
    ∃ w : V, ∃ hw : w ∉ T, ∃ t ∈ T, G.Adj w t ∧ ⟨w, hw⟩ ∈ C.supp := by
  obtain ⟨⟨x, hx⟩, hxC⟩ := C.nonempty_supp
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨p⟩ := hconn x t₀
  obtain ⟨w, hw, t, ht, hwt, hr⟩ := exists_walk_to_set_first p hx ht₀
  refine ⟨w, hw, t, ht, hwt, ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at hxC ⊢
  exact (ConnectedComponent.eq.mpr hr.symm).trans hxC

private lemma unit_preconnected {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hU : IsTriangleUnit G U ∨ IsDiamondUnit G U) : (G.induce U).Preconnected := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rcases hU with htri | hdia
  · rcases eq_or_ne x y with rfl | hxy
    · exact Reachable.rfl
    · exact SimpleGraph.Adj.reachable (G := G.induce U)
        ((isTriangleIn_iff.mp (isTriangleUnit_iff_isTriangleIn.mp htri)).2 hx hy hxy)
  · obtain ⟨a, b, c, d, _, hac, had, hbc, hbd, hcd, hUeq, _, gac, gad, gbc, gbd, gcd⟩ :=
      isDiamondUnit_iff_exists.mp hdia
    have hcU : c ∈ U := hUeq ▸ by simp
    have hto_c : ∀ {z : V} (hz : z ∈ U), (G.induce U).Reachable ⟨z, hz⟩ ⟨c, hcU⟩ := by
      intro z hz
      rw [hUeq] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Adj.reachable (G := G.induce U) gac
      · exact SimpleGraph.Adj.reachable (G := G.induce U) gbc
      · exact Reachable.rfl
      · exact SimpleGraph.Adj.reachable (G := G.induce U) gcd.symm
    exact (hto_c hx).trans (hto_c hy).symm

private lemma unique_bridge_of_three_le_card {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    {T : Set V} (hT : T ∈ triangleUnits G)
    (hcard3 : 3 ≤ Nat.card (G.induce (Tᶜ : Set V)).ConnectedComponent)
    (C : (G.induce (Tᶜ : Set V)).ConnectedComponent) :
    ∃ w₀ : V, ∃ hw₀ : w₀ ∉ T, ∃ t₀ ∈ T, G.Adj w₀ t₀ ∧ ⟨w₀, hw₀⟩ ∈ C.supp ∧
      ∀ w : V, w ∉ T → ∀ t ∈ T, G.Adj w t → (∀ hw : w ∉ T, ⟨w, hw⟩ ∈ C.supp) →
        w = w₀ ∧ t = t₀ := by
  cases nonempty_fintype V
  classical
  have hTtri : IsTriangleIn G T :=
    isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT).2
  have hTcard : T.ncard = 3 := (isTriangleIn_iff.mp hTtri).1
  have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hTcard]; omega)
  let extNbr (t : T) : {w : V // w ∉ T ∧ G.Adj t.1 w} :=
    let h := ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits hreg hT t.2
    ⟨h.choose, h.choose_spec.1⟩
  have hext_uniq : ∀ (t : T) {w : V}, w ∉ T → G.Adj t.1 w → w = (extNbr t).1 := by
    intro t w hw htw
    exact (ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits hreg hT t.2).choose_spec.2
      w ⟨hw, htw⟩
  let compOf (t : T) : (G.induce (Tᶜ : Set V)).ConnectedComponent :=
    (G.induce (Tᶜ : Set V)).connectedComponentMk ⟨(extNbr t).1, (extNbr t).2.1⟩
  have hsurj : Function.Surjective compOf := by
    intro C'
    obtain ⟨w, hw, t, ht, hwt, hwC'⟩ := exists_adj_of_component hconn hTne C'
    refine ⟨⟨t, ht⟩, ?_⟩
    have hweq : w = (extNbr ⟨t, ht⟩).1 := hext_uniq ⟨t, ht⟩ hw hwt.symm
    rw [ConnectedComponent.mem_supp_iff] at hwC'
    dsimp only [compOf]
    convert hwC' using 2
    exact Subtype.ext hweq.symm
  have hcardT : Fintype.card T = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hTcard]
  have hle_comp : Fintype.card (G.induce (Tᶜ : Set V)).ConnectedComponent ≤ 3 :=
    (Fintype.card_le_of_surjective compOf hsurj).trans_eq hcardT
  have hcard_comp : Fintype.card (G.induce (Tᶜ : Set V)).ConnectedComponent = 3 := by
    rw [Nat.card_eq_fintype_card] at hcard3; omega
  have hinj : Function.Injective compOf :=
    ((Fintype.bijective_iff_surjective_and_card compOf).mpr
      ⟨hsurj, hcardT.trans hcard_comp.symm⟩).1
  obtain ⟨w₀, hw₀, t₀, ht₀, gw₀t₀, hw₀C⟩ := exists_adj_of_component hconn hTne C
  refine ⟨w₀, hw₀, t₀, ht₀, gw₀t₀, hw₀C, fun w hw t ht gwt hwC ↦ ?_⟩
  have hcomp_t : compOf ⟨t, ht⟩ = C := by
    have hweq : w = (extNbr ⟨t, ht⟩).1 := hext_uniq ⟨t, ht⟩ hw gwt.symm
    have hm := hwC hw
    rw [ConnectedComponent.mem_supp_iff] at hm
    dsimp only [compOf]
    convert hm using 2
    exact Subtype.ext hweq.symm
  have hcomp_t₀ : compOf ⟨t₀, ht₀⟩ = C := by
    have hweq : w₀ = (extNbr ⟨t₀, ht₀⟩).1 := hext_uniq ⟨t₀, ht₀⟩ hw₀ gw₀t₀.symm
    rw [ConnectedComponent.mem_supp_iff] at hw₀C
    dsimp only [compOf]
    convert hw₀C using 2
    exact Subtype.ext hweq.symm
  have hteq : t = t₀ := congrArg Subtype.val (hinj (hcomp_t.trans hcomp_t₀.symm))
  subst hteq
  have h1 := hext_uniq ⟨t, ht⟩ hw gwt.symm
  have h2 := hext_uniq ⟨t, ht⟩ hw₀ gw₀t₀.symm
  exact ⟨h1.trans h2.symm, rfl⟩

/-- **`lem:special triangle unit`** (component-count form): if `G ≇ K₄` is a finite connected
claw-free cubic graph not in `𝒩_cubic`, then some triangle-unit `T` separates `G` into at most
`2` connected components. -/
theorem lem_special_triangle_unit_card {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) (hnot : ¬ InNCubic G) :
    ∃ T ∈ triangleUnits G, Nat.card (G.induce (Tᶜ : Set V)).ConnectedComponent ≤ 2 := by
  cases nonempty_fintype V
  classical
  by_contra hnot_le
  push Not at hnot_le
  have hge3 : ∀ T ∈ triangleUnits G,
      3 ≤ Nat.card (G.induce (Tᶜ : Set V)).ConnectedComponent := fun T hT ↦ hnot_le T hT
  let IsTriComp (S : Set V) : Prop :=
    ∃ T ∈ triangleUnits G, ∃ C : (G.induce (Tᶜ : Set V)).ConnectedComponent,
      S = Subtype.val '' C.supp
  let cands : Finset (Finset V) := Finset.univ.filter fun S ↦ IsTriComp (S : Set V)
  have hcands_ne : cands.Nonempty := by
    obtain ⟨T₀, hT₀⟩ := (not_inNCubic_iff_triangleUnits_nonempty hconn hcf hreg hne).mp hnot
    obtain ⟨t₀, ht₀⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [(isTriangleIn_iff.mp
        (isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT₀).2)).1]; omega)
    obtain ⟨w₀, ⟨hw₀, _⟩, _⟩ := ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits hreg hT₀ ht₀
    let C₀ := (G.induce (T₀ᶜ : Set V)).connectedComponentMk ⟨w₀, hw₀⟩
    let S₀ : Finset V := (Set.toFinite (Subtype.val '' C₀.supp)).toFinset
    refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀, hT₀, C₀, ?_⟩⟩
    exact Set.Finite.coe_toFinset _
  obtain ⟨S₁, hS₁mem, hS₁min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
  obtain ⟨T₁, hT₁, C₁, hS₁eq⟩ := (Finset.mem_filter.mp hS₁mem).2
  have hS₁_disj_T₁ : Disjoint (S₁ : Set V) T₁ := by
    rw [hS₁eq, Set.disjoint_left]
    rintro _ ⟨⟨v, hv⟩, _, rfl⟩
    exact hv
  have hno_tri : ∀ T' ∈ triangleUnits G, Disjoint T' (S₁ : Set V) := by
    intro T' hT'
    by_contra hnot_disj
    obtain ⟨x, hxT', hxS₁⟩ := Set.not_disjoint_iff.mp hnot_disj
    have hT'ne : T' ≠ T₁ := fun heq ↦
      Set.disjoint_left.mp hS₁_disj_T₁ hxS₁ (heq ▸ hxT')
    have hT'disj : Disjoint T' T₁ :=
      (eq_or_disjoint_of_mem_units (mem_triangleUnits_iff.mp hT').1
        (mem_triangleUnits_iff.mp hT₁).1).resolve_left hT'ne
    have hT'sub_compl : T' ⊆ T₁ᶜ := Set.disjoint_right.mp hT'disj.symm
    have hT'sub_S₁ : T' ⊆ (S₁ : Set V) := by
      intro y hyT'
      have hyT₁ : y ∉ T₁ := hT'sub_compl hyT'
      have hxT₁ : x ∉ T₁ := hT'sub_compl hxT'
      obtain ⟨p⟩ := unit_preconnected
        (Or.inl (mem_triangleUnits_iff.mp hT').2) ⟨y, hyT'⟩ ⟨x, hxT'⟩
      have hp' : (G.induce (T₁ᶜ : Set V)).Walk ⟨y, hyT₁⟩ ⟨x, hxT₁⟩ :=
        (p.map (Embedding.induce T').toHom).induce (T₁ᶜ) fun z hz ↦ by
          rw [Walk.support_map, List.mem_map] at hz
          obtain ⟨⟨u, hu⟩, _, hzu⟩ := hz
          dsimp at hzu
          rw [← hzu]
          exact hT'sub_compl hu
      have hxC₁ : ⟨x, hxT₁⟩ ∈ C₁.supp := by
        obtain ⟨⟨v, hv⟩, hvC₁, hvx⟩ := hS₁eq ▸ hxS₁
        obtain rfl : v = x := hvx
        exact hvC₁
      have hyC₁ : ⟨y, hyT₁⟩ ∈ C₁.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hxC₁ ⊢
        exact (ConnectedComponent.eq.mpr hp'.reachable).trans hxC₁
      exact hS₁eq ▸ ⟨⟨y, hyT₁⟩, hyC₁, rfl⟩
    obtain ⟨t₁, ht₁⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [(isTriangleIn_iff.mp
        (isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT₁).2)).1]; omega)
    have ht₁T' : t₁ ∉ T' := Set.disjoint_right.mp hT'disj ht₁
    let Cstar := (G.induce (T'ᶜ : Set V)).connectedComponentMk ⟨t₁, ht₁T'⟩
    have hcompl_sub : (S₁ : Set V)ᶜ ⊆ Subtype.val '' Cstar.supp := by
      intro u huS₁
      have huT' : u ∉ T' := fun huT' ↦ huS₁ (hT'sub_S₁ huT')
      refine ⟨⟨u, huT'⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff]
      apply ConnectedComponent.eq.mpr
      by_cases huT₁ : u ∈ T₁
      · obtain ⟨p⟩ := unit_preconnected
          (Or.inl (mem_triangleUnits_iff.mp hT₁).2) ⟨u, huT₁⟩ ⟨t₁, ht₁⟩
        exact ⟨(p.map (Embedding.induce T₁).toHom).induce (T'ᶜ) fun z hz ↦ by
          rw [Walk.support_map, List.mem_map] at hz
          obtain ⟨⟨a, ha⟩, _, hza⟩ := hz
          dsimp at hza
          rw [← hza]
          exact Set.disjoint_right.mp hT'disj ha⟩
      · let Cu := (G.induce (T₁ᶜ : Set V)).connectedComponentMk ⟨u, huT₁⟩
        have hCu_ne : Cu ≠ C₁ := fun heq ↦
          huS₁ (hS₁eq ▸ ⟨⟨u, huT₁⟩, (C₁.mem_supp_iff ⟨u, huT₁⟩).mpr heq, rfl⟩)
        have hCu_sub : ∀ a, ∀ ha : a ∉ T₁, ⟨a, ha⟩ ∈ Cu.supp → a ∉ T' := fun a ha haCu haT' ↦
          hCu_ne (ConnectedComponent.eq_of_common_vertex haCu
            (by
              obtain ⟨⟨v, hv⟩, hvC₁, hva⟩ := hS₁eq ▸ hT'sub_S₁ haT'
              obtain rfl : v = a := hva
              exact hvC₁))
        have hT₁ne : T₁.Nonempty := ⟨t₁, ht₁⟩
        obtain ⟨w, hwT₁, t, htT₁, gwt, hwCu⟩ := exists_adj_of_component hconn hT₁ne Cu
        obtain ⟨p⟩ :=
          Cu.connected_toSimpleGraph ⟨⟨u, huT₁⟩, (Cu.mem_supp_iff ⟨u, huT₁⟩).mpr rfl⟩
            ⟨⟨w, hwT₁⟩, hwCu⟩
        have hwT' : w ∉ T' := hCu_sub w hwT₁ hwCu
        have htT' : t ∉ T' := Set.disjoint_right.mp hT'disj htT₁
        have hp_ind : (G.induce (T'ᶜ : Set V)).Walk ⟨u, huT'⟩ ⟨w, hwT'⟩ :=
          (((p.map Cu.toSimpleGraph_hom).map (Embedding.induce (T₁ᶜ : Set V)).toHom).induce
            (T'ᶜ) fun z hz ↦ by
              rw [Walk.support_map, List.mem_map] at hz
              obtain ⟨⟨a, ha⟩, ha_supp, hza⟩ := hz
              rw [Walk.support_map, List.mem_map] at ha_supp
              obtain ⟨⟨x', hx'Cu⟩, _, hx'eq⟩ := ha_supp
              have hax' : x' = ⟨a, ha⟩ := hx'eq
              have hza' : a = z := hza
              exact hza' ▸ hCu_sub a ha (hax' ▸ hx'Cu)).copy rfl rfl
        obtain ⟨q⟩ := unit_preconnected
          (Or.inl (mem_triangleUnits_iff.mp hT₁).2) ⟨t, htT₁⟩ ⟨t₁, ht₁⟩
        have hq_ind : (G.induce (T'ᶜ : Set V)).Walk ⟨t, htT'⟩ ⟨t₁, ht₁T'⟩ :=
          (q.map (Embedding.induce T₁).toHom).induce (T'ᶜ) fun z hz ↦ by
            rw [Walk.support_map, List.mem_map] at hz
            obtain ⟨⟨a, ha⟩, _, hza⟩ := hz
            dsimp at hza
            rw [← hza]
            exact Set.disjoint_right.mp hT'disj ha
        exact ⟨(hp_ind.append
          (Walk.cons (show (G.induce (T'ᶜ : Set V)).Adj ⟨w, hwT'⟩ ⟨t, htT'⟩ from gwt)
            .nil)).append hq_ind⟩
    have hne_star : ∃ C₂ : (G.induce (T'ᶜ : Set V)).ConnectedComponent, C₂ ≠ Cstar := by
      by_contra! hall
      have : Subsingleton (G.induce (T'ᶜ : Set V)).ConnectedComponent :=
        ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      have : Finite (G.induce (T'ᶜ : Set V)).ConnectedComponent :=
        Finite.of_surjective _
          (fun C ↦ let ⟨v, hv⟩ := C.nonempty_supp; ⟨v, (C.mem_supp_iff v).mp hv⟩)
      cases nonempty_fintype (G.induce (T'ᶜ : Set V)).ConnectedComponent
      have h1 := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
      have h3 := hge3 T' hT'
      rw [Nat.card_eq_fintype_card] at h3
      omega
    obtain ⟨C₂, hC₂ne⟩ := hne_star
    have hC₂_sub : Subtype.val '' C₂.supp ⊆ (S₁ : Set V) := by
      rintro z ⟨⟨z, hzT'⟩, hzC₂, rfl⟩
      by_contra hzS₁
      obtain ⟨⟨w, hwT'⟩, hwCstar, hwz⟩ := hcompl_sub hzS₁
      obtain rfl : w = z := hwz
      exact hC₂ne (ConnectedComponent.eq_of_common_vertex hzC₂ hwCstar)
    have hC₂_ssub : Subtype.val '' C₂.supp ⊂ (S₁ : Set V) := by
      refine ssubset_iff_subset_ne.mpr ⟨hC₂_sub, fun heq ↦ ?_⟩
      have hxC₂ : x ∈ Subtype.val '' C₂.supp := heq.symm ▸ hxS₁
      obtain ⟨⟨x', hx'⟩, _, hxx'⟩ := hxC₂
      dsimp at hxx'
      rw [hxx'] at hx'
      exact hx' hxT'
    let S₂ : Finset V := (Set.toFinite (Subtype.val '' C₂.supp)).toFinset
    have hS₂ : (S₂ : Set V) = Subtype.val '' C₂.supp := Set.Finite.coe_toFinset _
    have hS₂mem : S₂ ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T', hT', C₂, hS₂⟩
    have hlt_card : S₂.card < S₁.card := Finset.card_lt_card (by
      rw [← Finset.coe_ssubset, hS₂]; exact hC₂_ssub)
    have hmin_le := hS₁min S₂ hS₂mem
    omega
  have hS₁_even : Even S₁.card := by
    let DU₁ : Finset (Set V) :=
      (units G).toFinset.filter fun U ↦ U ⊆ (S₁ : Set V)
    have hpart_unit : ∀ v ∈ (S₁ : Set V), unitOf G v ⊆ (S₁ : Set V) := by
      intro v hvS₁
      let U := unitOf G v
      have hU : U ∈ units G := unitOf_mem_units G v
      have hUT₁ : U ≠ T₁ := fun heq ↦
        Set.disjoint_left.mp hS₁_disj_T₁ hvS₁ (heq ▸ mem_unitOf_self G v)
      have hUdisj : Disjoint U T₁ :=
        (eq_or_disjoint_of_mem_units hU (mem_triangleUnits_iff.mp hT₁).1).resolve_left hUT₁
      have hUshape :=
        (isDeltaDPartition_iff.mp (isDeltaDPartition_units hconn hcf hreg hne)).2 U hU
      intro u huU
      have hvT₁ : v ∉ T₁ := Set.disjoint_left.mp hUdisj (mem_unitOf_self G v)
      have huT₁ : u ∉ T₁ := Set.disjoint_left.mp hUdisj huU
      obtain ⟨p⟩ := unit_preconnected hUshape ⟨u, huU⟩ ⟨v, mem_unitOf_self G v⟩
      have hp' : (G.induce (T₁ᶜ : Set V)).Walk ⟨u, huT₁⟩ ⟨v, hvT₁⟩ :=
        (p.map (Embedding.induce U).toHom).induce (T₁ᶜ) fun z hz ↦ by
          rw [Walk.support_map, List.mem_map] at hz
          obtain ⟨⟨a, ha⟩, _, hza⟩ := hz
          dsimp at hza
          rw [← hza]
          exact Set.disjoint_left.mp hUdisj ha
      have hvC₁ : ⟨v, hvT₁⟩ ∈ C₁.supp := by
        obtain ⟨⟨x, hx⟩, hxC₁, hxv⟩ := hS₁eq ▸ hvS₁
        obtain rfl : x = v := hxv
        exact hxC₁
      have huC₁ : ⟨u, huT₁⟩ ∈ C₁.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hvC₁ ⊢
        exact (ConnectedComponent.eq.mpr hp'.reachable).trans hvC₁
      exact hS₁eq ▸ ⟨⟨u, huT₁⟩, huC₁, rfl⟩
    have hbi : S₁ = DU₁.biUnion fun U ↦ (Set.toFinite U).toFinset := by
      ext v
      simp only [DU₁, Finset.mem_biUnion, Finset.mem_filter, Set.mem_toFinset,
        Set.Finite.mem_toFinset]
      constructor
      · intro hv
        exact ⟨unitOf G v, ⟨unitOf_mem_units G v, hpart_unit v hv⟩, mem_unitOf_self G v⟩
      · rintro ⟨U, ⟨_, hUS₁⟩, hvU⟩
        exact hUS₁ hvU
    have hpwd : (DU₁ : Set (Set V)).PairwiseDisjoint
        fun U ↦ (Set.toFinite U).toFinset := by
      intro U hU W hW hUW
      simp only [Function.onFun, Finset.disjoint_left, Set.Finite.mem_toFinset]
      intro v hvU hvW
      simp only [DU₁, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_toFinset] at hU hW
      exact Set.disjoint_left.mp
        ((eq_or_disjoint_of_mem_units hU.1 hW.1).resolve_left hUW) hvU hvW
    have hcard_sum : S₁.card = ∑ U ∈ DU₁, ((Set.toFinite U).toFinset).card := by
      conv_lhs => rw [hbi, Finset.card_biUnion hpwd]
    have h4 : ∀ U ∈ DU₁, ((Set.toFinite U).toFinset).card = 4 := fun U hU ↦ by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hUu : U ∈ units G := (Set.mem_toFinset.mp (Finset.mem_filter.mp hU).1)
      have hUS₁ : U ⊆ (S₁ : Set V) := (Finset.mem_filter.mp hU).2
      rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hUu with
        hT | hD
      · exfalso
        obtain ⟨v, hv⟩ := unit_nonempty hUu
        exact Set.disjoint_left.mp (hno_tri U hT) hv (hUS₁ hv)
      · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hUeq, _⟩ :=
          isDiamondUnit_iff_exists.mp (mem_diamondUnits_iff.mp hD).2
        rw [hUeq, Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
          Set.ncard_insert_of_notMem (by simp [hbc, hbd]), Set.ncard_pair hcd]
    rw [hcard_sum, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul]
    exact ⟨2 * DU₁.card, by ring⟩
  obtain ⟨w₀, hw₀, t₀, ht₀, gw₀t₀, hw₀C₁, huniq⟩ :=
    unique_bridge_of_three_le_card hconn hreg hT₁ (hge3 T₁ hT₁) C₁
  have hw₀S₁ : w₀ ∈ S₁ := by
    change w₀ ∈ (S₁ : Set V)
    rw [hS₁eq]; exact ⟨⟨w₀, hw₀⟩, hw₀C₁, rfl⟩
  let H : SimpleGraph S₁ := G.induce (S₁ : Set V)
  have hS₁_supp : ∀ v (hvS₁ : v ∈ S₁) (hvT₁ : v ∉ T₁),
      (⟨v, hvT₁⟩ : (T₁ᶜ : Set V)) ∈ C₁.supp := fun v hvS₁ hvT₁ ↦ by
    obtain ⟨⟨a, ha⟩, haC₁, hav⟩ := hS₁eq ▸ Finset.mem_coe.mpr hvS₁
    obtain rfl : a = v := hav
    exact haC₁
  have hdeg_out : ∀ v : S₁, ∀ y : V, G.Adj v.1 y → y ∉ (S₁ : Set V) → y ∈ T₁ := by
    intro ⟨v, hvS₁⟩ y gvy hyS₁
    by_contra hyT₁
    have hvC₁ := hS₁_supp v hvS₁ (Set.disjoint_left.mp hS₁_disj_T₁ hvS₁)
    have hyC₁ : ⟨y, hyT₁⟩ ∈ C₁.supp :=
      C₁.mem_supp_of_adj_mem_supp hvC₁ (show (G.induce (T₁ᶜ : Set V)).Adj _ _ from gvy)
    exact hyS₁ (hS₁eq ▸ ⟨⟨y, hyT₁⟩, hyC₁, rfl⟩)
  have hdeg_ne : ∀ v : S₁, v.1 ≠ w₀ → H.degree v = 3 := by
    intro ⟨v, hvS₁⟩ hvw₀
    have hbij : H.neighborFinset ⟨v, hvS₁⟩ =
        (G.neighborFinset v).attach.map
          ⟨fun y ↦ ⟨y.1, by
            by_contra hyS₁
            have hyT₁ := hdeg_out ⟨v, hvS₁⟩ y.1 ((G.mem_neighborFinset v y.1).mp y.2) hyS₁
            have hvT₁ : v ∉ T₁ := Set.disjoint_left.mp hS₁_disj_T₁ hvS₁
            exact hvw₀ (huniq v hvT₁ y.1 hyT₁ ((G.mem_neighborFinset v y.1).mp y.2)
              (hS₁_supp v hvS₁)).1⟩,
           fun ⟨a, _⟩ ⟨b, _⟩ hab ↦
             Subtype.ext (congrArg (fun z : S₁ ↦ z.1) hab)⟩ := by
      ext ⟨y, hyS₁⟩
      simp only [H, mem_neighborFinset, induce_adj, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists]
      exact ⟨fun gvy ↦ ⟨y, gvy, rfl⟩,
        fun ⟨z, hz, heq⟩ ↦ by
          obtain rfl : z = y := congrArg (fun w : S₁ ↦ w.1) heq
          exact hz⟩
    rw [← H.card_neighborFinset_eq_degree, hbij, Finset.card_map, Finset.card_attach,
      G.card_neighborFinset_eq_degree, hreg v]
  have hdeg_w₀ : H.degree ⟨w₀, hw₀S₁⟩ = 2 := by
    have hsub : (G.neighborFinset w₀).erase t₀ =
        (H.neighborFinset ⟨w₀, hw₀S₁⟩).map ⟨fun x ↦ x.1, fun _ _ h ↦ Subtype.ext h⟩ := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_map, H, mem_neighborFinset, induce_adj,
        Subtype.exists]
      constructor
      · rintro ⟨hyt₀, gw₀y⟩
        have hyS₁ : y ∈ (S₁ : Set V) := by
          by_contra hyS₁
          have hyT₁ := hdeg_out ⟨w₀, hw₀S₁⟩ y gw₀y hyS₁
          have hweq := huniq w₀ hw₀ y hyT₁ gw₀y (fun _ ↦ hw₀C₁)
          exact hyt₀ hweq.2
        exact ⟨y, hyS₁, gw₀y, rfl⟩
      · rintro ⟨y', hyS₁, gw₀y, hy'eq⟩
        change y' = y at hy'eq
        subst hy'eq
        exact ⟨fun heq ↦ Set.disjoint_left.mp hS₁_disj_T₁ hyS₁ (heq ▸ ht₀), gw₀y⟩
    have hcard := congrArg Finset.card hsub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w₀ t₀).mpr gw₀t₀),
      Finset.card_map, G.card_neighborFinset_eq_degree, hreg w₀,
      H.card_neighborFinset_eq_degree] at hcard
    omega
  have hodd_filter : (Finset.univ.filter fun x : S₁ ↦ Odd (H.degree x)) =
      Finset.univ.erase ⟨w₀, hw₀S₁⟩ := by
    ext ⟨x, hxS₁⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true, ne_eq]
    constructor
    · intro hodd hxw₀
      rw [hxw₀, hdeg_w₀] at hodd
      exact absurd hodd (by decide)
    · intro hne_w₀
      rw [hdeg_ne ⟨x, hxS₁⟩ (fun h ↦ hne_w₀ (Subtype.ext h))]
      exact ⟨1, rfl⟩
  have heven_odd := H.even_card_odd_degree_vertices
  rw [hodd_filter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_coe] at heven_odd
  have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨w₀, hw₀S₁⟩
  obtain ⟨a, ha⟩ := hS₁_even
  obtain ⟨b, hb⟩ := heven_odd
  omega

/-- **`lem:special triangle unit`**: if `G ≇ K₄` is a finite connected claw-free cubic graph not
in `𝒩_cubic`, then some triangle-unit `T` separates `G` into at most two connected components
`C₁` and `C₂`. -/
theorem lem_special_triangle_unit {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) (hnot : ¬ InNCubic G) :
    ∃ T ∈ triangleUnits G, ∃ C₁ C₂ : (G.induce (Tᶜ : Set V)).ConnectedComponent,
      ∀ C : (G.induce (Tᶜ : Set V)).ConnectedComponent, C = C₁ ∨ C = C₂ := by
  obtain ⟨T, hT, hcard⟩ := lem_special_triangle_unit_card hconn hcf hreg hne hnot
  obtain ⟨t₀, ht₀⟩ := Set.nonempty_of_ncard_ne_zero
    (by rw [(isTriangleIn_iff.mp
      (isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT).2)).1]; omega)
  obtain ⟨w₀, ⟨hw₀, _⟩, _⟩ := ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits hreg hT ht₀
  have : Nonempty (G.induce (Tᶜ : Set V)).ConnectedComponent :=
    ⟨(G.induce (Tᶜ : Set V)).connectedComponentMk ⟨w₀, hw₀⟩⟩
  cases nonempty_fintype (G.induce (Tᶜ : Set V)).ConnectedComponent
  classical
  rw [Nat.card_eq_fintype_card] at hcard
  rcases (by omega :
      Fintype.card (G.induce (Tᶜ : Set V)).ConnectedComponent = 0 ∨
      Fintype.card (G.induce (Tᶜ : Set V)).ConnectedComponent = 1 ∨
      Fintype.card (G.induce (Tᶜ : Set V)).ConnectedComponent = 2) with h0 | h1 | h2
  · have := Fintype.card_pos (α := (G.induce (Tᶜ : Set V)).ConnectedComponent); omega
  · have : Subsingleton (G.induce (Tᶜ : Set V)).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let C₀ := Classical.arbitrary (G.induce (Tᶜ : Set V)).ConnectedComponent
    exact ⟨T, hT, C₀, C₀, fun C ↦ Or.inl (Subsingleton.elim C C₀)⟩
  · have : (Finset.univ : Finset (G.induce (Tᶜ : Set V)).ConnectedComponent).card = 2 := by
      simpa using h2
    obtain ⟨C₁, C₂, _, huniv⟩ := Finset.card_eq_two.mp this
    refine ⟨T, hT, C₁, C₂, fun C ↦ ?_⟩
    have hmem : C ∈ ({C₁, C₂} : Finset _) := huniv ▸ Finset.mem_univ C
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

end SpecialTriangleUnit

/-! ### 3. Counterexample and Repair for `obs:adjacent units` -/

section AdjacentUnits

/-- Edge list of the `14`-vertex counterexample graph `adjacentUnitsCounterexampleGraph`. -/
def adjacentUnitsCounterexampleEdges : List (Fin 14 × Fin 14) :=
  [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6), (7, 8), (7, 9), (8, 9),
   (10, 12), (10, 13), (11, 12), (11, 13), (12, 13), (0, 3), (1, 4), (2, 7), (8, 10), (9, 11)]

theorem adjacentUnitsCounterexampleEdges_def :
    adjacentUnitsCounterexampleEdges =
      [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6), (7, 8), (7, 9), (8, 9),
       (10, 12), (10, 13), (11, 12), (11, 13), (12, 13), (0, 3), (1, 4), (2, 7), (8, 10),
       (9, 11)] := by rfl

/-- A `14`-vertex connected claw-free cubic graph consisting of two triangle-units and two
diamond-units (`T₀ = {0,1,2}` double-bonded to `D₀ = {3,4,5,6}`, bridged by `2-7` to
`T₁ = {7,8,9}` double-bonded to `D₁ = {10,11,12,13}`), falsifying the distance-`2` formulation
of `obs:adjacent units`. -/
def adjacentUnitsCounterexampleGraph : SimpleGraph (Fin 14) where
  Adj u v :=
    (u, v) ∈ adjacentUnitsCounterexampleEdges ∨ (v, u) ∈ adjacentUnitsCounterexampleEdges
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> rw [adjacentUnitsCounterexampleEdges_def] at h <;>
      fin_cases u <;> simp at h⟩

theorem adjacentUnitsCounterexampleGraph_def :
    adjacentUnitsCounterexampleGraph.Adj = fun u v ↦
      (u, v) ∈ adjacentUnitsCounterexampleEdges ∨
        (v, u) ∈ adjacentUnitsCounterexampleEdges := by rfl

@[simp, grind =]
theorem adjacentUnitsCounterexampleGraph_adj (u v : Fin 14) :
    adjacentUnitsCounterexampleGraph.Adj u v ↔
      (u, v) ∈ adjacentUnitsCounterexampleEdges ∨
        (v, u) ∈ adjacentUnitsCounterexampleEdges := by rfl

/-- Decidable adjacency relation for `adjacentUnitsCounterexampleGraph`. -/
instance instDecidableRelAdjacentUnitsCounterexampleGraphAdj :
    DecidableRel adjacentUnitsCounterexampleGraph.Adj := fun u v ↦
  decidable_of_iff' _ (adjacentUnitsCounterexampleGraph_adj u v)

/-- **`obs:adjacent units` (discrepancy counterexample)**: in `adjacentUnitsCounterexampleGraph`,
`T₀ = {0, 1, 2}` and `D₀ = {3, 4, 5, 6}` are adjacent units joined by `0-3`, with `4 ∈ D₀` at
distance `2` from `0`, yet `2`-percolation from `{0, 4}` (or even `{0, 1, 2, 4}`) stalls at
`{0, 1, 2, 4}` and fails to infect `D₀`. -/
theorem obs_adjacent_units_counterexample :
    let G := adjacentUnitsCounterexampleGraph
    let U : Set (Fin 14) := {0, 1, 2}
    let W : Set (Fin 14) := {3, 4, 5, 6}
    G.Connected ∧ G.IsClawFree ∧ G.IsRegularOfDegree 3 ∧
      IsEmpty (G ≃g completeGraph (Fin 4)) ∧
      UnitsAdj G U W ∧ (0 : Fin 14) ∈ U ∧ (3 : Fin 14) ∈ W ∧ G.Adj 0 3 ∧
      (4 : Fin 14) ∈ W ∧ G.dist 4 0 = 2 ∧ ¬ (W ⊆ percolationClosure G 2 {0, 4}) := by
  let G := adjacentUnitsCounterexampleGraph
  have hadj_of : ∀ u v : Fin 14,
      ((u, v) ∈ adjacentUnitsCounterexampleEdges ∨
        (v, u) ∈ adjacentUnitsCounterexampleEdges) → G.Adj u v := fun u v h ↦
    (adjacentUnitsCounterexampleGraph_adj u v).mpr h
  have hreach0 : ∀ v : Fin 14, G.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.rfl
    · exact Adj.reachable (hadj_of 0 1 (by decide))
    · exact Adj.reachable (hadj_of 0 2 (by decide))
    · exact Adj.reachable (hadj_of 0 3 (by decide))
    · exact (Adj.reachable (hadj_of 0 1 (by decide))).trans
        (Adj.reachable (hadj_of 1 4 (by decide)))
    · exact (Adj.reachable (hadj_of 0 3 (by decide))).trans
        (Adj.reachable (hadj_of 3 5 (by decide)))
    · exact (Adj.reachable (hadj_of 0 3 (by decide))).trans
        (Adj.reachable (hadj_of 3 6 (by decide)))
    · exact (Adj.reachable (hadj_of 0 2 (by decide))).trans
        (Adj.reachable (hadj_of 2 7 (by decide)))
    · exact ((Adj.reachable (hadj_of 0 2 (by decide))).trans
        (Adj.reachable (hadj_of 2 7 (by decide)))).trans
        (Adj.reachable (hadj_of 7 8 (by decide)))
    · exact ((Adj.reachable (hadj_of 0 2 (by decide))).trans
        (Adj.reachable (hadj_of 2 7 (by decide)))).trans
        (Adj.reachable (hadj_of 7 9 (by decide)))
    · exact (((Adj.reachable (hadj_of 0 2 (by decide))).trans
        (Adj.reachable (hadj_of 2 7 (by decide)))).trans
        (Adj.reachable (hadj_of 7 8 (by decide)))).trans
        (Adj.reachable (hadj_of 8 10 (by decide)))
    · exact (((Adj.reachable (hadj_of 0 2 (by decide))).trans
        (Adj.reachable (hadj_of 2 7 (by decide)))).trans
        (Adj.reachable (hadj_of 7 9 (by decide)))).trans
        (Adj.reachable (hadj_of 9 11 (by decide)))
    · exact ((((Adj.reachable (hadj_of 0 2 (by decide))).trans
        (Adj.reachable (hadj_of 2 7 (by decide)))).trans
        (Adj.reachable (hadj_of 7 8 (by decide)))).trans
        (Adj.reachable (hadj_of 8 10 (by decide)))).trans
        (Adj.reachable (hadj_of 10 12 (by decide)))
    · exact ((((Adj.reachable (hadj_of 0 2 (by decide))).trans
        (Adj.reachable (hadj_of 2 7 (by decide)))).trans
        (Adj.reachable (hadj_of 7 8 (by decide)))).trans
        (Adj.reachable (hadj_of 8 10 (by decide)))).trans
        (Adj.reachable (hadj_of 10 13 (by decide)))
  have hconn : G.Connected :=
    { preconnected := fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
      nonempty := ⟨0⟩ }
  have hreg : G.IsRegularOfDegree 3 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset v = Finset.univ.filter fun w ↦
        (v, w) ∈ adjacentUnitsCounterexampleEdges ∨
          (w, v) ∈ adjacentUnitsCounterexampleEdges := by
      ext w
      simp only [G.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hfilt]
    fin_cases v <;> decide
  have hcf : G.IsClawFree := by
    refine isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
      (fun v ↦ by rw [G.ncard_neighborSet v, hreg v]) (fun v ↦ ?_)
    fin_cases v
    · exact ⟨1, 2, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨0, 2, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨0, 1, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨5, 6, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨5, 6, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨3, 6, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨3, 5, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨8, 9, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨7, 9, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨7, 8, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨12, 13, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨12, 13, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨10, 13, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
    · exact ⟨10, 12, hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩
  have hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)) := ⟨fun e ↦ by
    have h := Fintype.card_congr e.toEquiv
    simp at h⟩
  let T₀ : Set (Fin 14) := {0, 1, 2}
  let D₀ : Set (Fin 14) := {3, 4, 5, 6}
  let T₁ : Set (Fin 14) := {7, 8, 9}
  let D₁ : Set (Fin 14) := {10, 11, 12, 13}
  let P14 : Set (Set (Fin 14)) := {T₀, D₀, T₁, D₁}
  have hP14 : IsDeltaDPartition G P14 := by
    rw [isDeltaDPartition_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h0
      rcases h0 with h | h | h | h
      · exact Set.Nonempty.ne_empty ⟨0, by simp [T₀]⟩ h.symm
      · exact Set.Nonempty.ne_empty ⟨3, by simp [D₀]⟩ h.symm
      · exact Set.Nonempty.ne_empty ⟨7, by simp [T₁]⟩ h.symm
      · exact Set.Nonempty.ne_empty ⟨10, by simp [D₁]⟩ h.symm
    · intro x
      fin_cases x
      · exact ⟨T₀, ⟨by simp [P14], by simp [T₀]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨T₀, ⟨by simp [P14], by simp [T₀]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨T₀, ⟨by simp [P14], by simp [T₀]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₀, ⟨by simp [P14], by simp [D₀]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₀, ⟨by simp [P14], by simp [D₀]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₀, ⟨by simp [P14], by simp [D₀]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₀, ⟨by simp [P14], by simp [D₀]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨T₁, ⟨by simp [P14], by simp [T₁]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨T₁, ⟨by simp [P14], by simp [T₁]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨T₁, ⟨by simp [P14], by simp [T₁]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₁, ⟨by simp [P14], by simp [D₁]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₁, ⟨by simp [P14], by simp [D₁]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₁, ⟨by simp [P14], by simp [D₁]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
      · exact ⟨D₁, ⟨by simp [P14], by simp [D₁]⟩, by
          rintro U ⟨rfl | rfl | rfl | rfl, hx⟩ <;> simp [T₀, D₀, T₁, D₁] at hx ⊢⟩
    · rintro U (rfl | rfl | rfl | rfl)
      · exact Or.inl (isTriangleUnit_iff_isTriangleIn.mpr (isTriangleIn_iff_exists_three.mpr
          ⟨0, 1, 2, by decide, by decide, by decide, rfl,
            hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩))
      · exact Or.inr (isDiamondUnit_iff_exists.mpr
          ⟨3, 4, 5, 6, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
            by rw [adjacentUnitsCounterexampleGraph_adj]; decide,
            hadj_of _ _ (by decide), hadj_of _ _ (by decide),
            hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩)
      · exact Or.inl (isTriangleUnit_iff_isTriangleIn.mpr (isTriangleIn_iff_exists_three.mpr
          ⟨7, 8, 9, by decide, by decide, by decide, rfl,
            hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩))
      · exact Or.inr (isDiamondUnit_iff_exists.mpr
          ⟨10, 11, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
            by rw [adjacentUnitsCounterexampleGraph_adj]; decide,
            hadj_of _ _ (by decide), hadj_of _ _ (by decide),
            hadj_of _ _ (by decide), hadj_of _ _ (by decide), hadj_of _ _ (by decide)⟩)
  have hP14_eq : P14 = units G := eq_units_of_isDeltaDPartition hreg hP14
  have hT₀u : T₀ ∈ units G := hP14_eq ▸ by simp [P14]
  have hD₀u : D₀ ∈ units G := hP14_eq ▸ by simp [P14]
  have hneT₀D₀ : T₀ ≠ D₀ := fun h ↦ by
    have : (0 : Fin 14) ∈ D₀ := h ▸ by simp [T₀]
    simp [D₀] at this
  have hdist : G.dist 4 0 = 2 := by
    have hle : G.dist 4 0 ≤ 2 :=
      (dist_le (Walk.cons (hadj_of 4 1 (by decide))
        (Walk.cons (hadj_of 1 0 (by decide)) .nil))).trans_eq (by simp)
    have hlt : 1 < G.dist 4 0 :=
      hconn.one_lt_dist_of_ne_of_not_adj (by decide)
        (by rw [adjacentUnitsCounterexampleGraph_adj]; decide)
    omega
  have hnot_sub : ¬ (D₀ ⊆ percolationClosure G 2 {0, 4}) := by
    let B : Set (Fin 14) := {0, 1, 2, 4}
    have hstepB : percolationStep G 2 B = B := by
      refine Set.Subset.antisymm (fun v hv ↦ ?_) (subset_percolationStep G 2 B)
      by_cases hvB : v ∈ B
      · exact hvB
      · exfalso
        have hcard : (2 : ℕ∞) ≤ (G.neighborSet v ∩ B).encard :=
          ((mem_percolationStep G 2 B v).mp hv).resolve_left hvB
        have hlt2 : (G.neighborSet v ∩ B).encard < (2 : ℕ∞) := by
          rw [← (Set.toFinite _).cast_ncard_eq]
          let nbrs (x : Fin 14) : Finset (Fin 14) :=
            ({0, 1, 2, 4} : Finset (Fin 14)).filter fun w ↦
              (x, w) ∈ adjacentUnitsCounterexampleEdges ∨
                (w, x) ∈ adjacentUnitsCounterexampleEdges
          have hfilter : G.neighborSet v ∩ B = (nbrs v : Set (Fin 14)) := by
            ext w
            simp only [Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe, nbrs,
              Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, B]
            rw [and_comm]
            rfl
          have hlt_all : ∀ x : Fin 14,
              x ∉ ({0, 1, 2, 4} : Finset (Fin 14)) → (nbrs x).card < 2 := by decide
          have hv_not_fin : v ∉ ({0, 1, 2, 4} : Finset (Fin 14)) := by
            simpa [B] using hvB
          rw [hfilter, Set.ncard_coe_finset]
          exact_mod_cast hlt_all v hv_not_fin
        exact (lt_of_le_of_lt hcard hlt2).false
    have hcl_sub : percolationClosure G 2 {0, 4} ⊆ B := by
      have hmono : percolationClosure G 2 {0, 4} ⊆ percolationClosure G 2 B :=
        percolationClosure_mono (by intro x hx; rcases hx with rfl | rfl <;> simp [B])
      have hiter : ∀ n : ℕ, (percolationStep G 2)^[n] B = B := fun n ↦
        Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hstepB]) n
      have hclB : percolationClosure G 2 B = B := by
        ext x; simp [mem_percolationClosure, hiter]
      exact hclB ▸ hmono
    intro hsub
    have h3B : (3 : Fin 14) ∈ B := hcl_sub (hsub (by simp [D₀]))
    simp [B] at h3B
  exact ⟨hconn, hcf, hreg, hneK4, unitsAdj_iff.mpr ⟨hT₀u, hD₀u, hneT₀D₀, 0, by simp, 3,
    by simp, hadj_of 0 3 (by decide)⟩, by simp, by simp, hadj_of 0 3 (by decide), by simp, hdist,
    hnot_sub⟩

/-- **Sharp repair of `obs:adjacent units`** (external-vertex form): if `W ∈ units G` has
`u ∉ W` adjacent to `v ∈ W`, and `v₁ ∈ W` is adjacent to `v`, with both `u` and `v₁` in
`percolationClosure G 2 S`, then `W ⊆ percolationClosure G 2 S`. -/
theorem obs_adjacent_units_subset {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {W : Set V} (hW : W ∈ units G) {S : Set V}
    {u v v₁ : V} (huW : u ∉ W) (hv : v ∈ W) (hv₁ : v₁ ∈ W) (huv : G.Adj u v)
    (hvv₁ : G.Adj v v₁) (huS : u ∈ percolationClosure G 2 S)
    (hv₁S : v₁ ∈ percolationClosure G 2 S) : W ⊆ percolationClosure G 2 S := by
  let C := percolationClosure G 2 S
  have hmem_inf : ∀ {x y z : V}, y ≠ z → G.Adj x y → G.Adj x z → y ∈ C → z ∈ C → x ∈ C := by
    intro x y z hyz gxy gxz hyC hzC
    refine mem_percolationClosure_of_encard_le ?_
    have hpair : ({y, z} : Set V) ⊆ G.neighborSet x ∩ C := by
      rintro w (rfl | rfl)
      · exact ⟨gxy, hyC⟩
      · exact ⟨gxz, hzC⟩
    calc (2 : ℕ∞) = ({y, z} : Set V).encard := (Set.encard_pair hyz).symm
      _ ≤ (G.neighborSet x ∩ C).encard := Set.encard_le_encard hpair
  have huv₁ : u ≠ v₁ := fun h ↦ huW (h ▸ hv₁)
  have hvC : v ∈ C := hmem_inf huv₁ huv.symm hvv₁ huS hv₁S
  rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hW with
    hT | hD
  · have htri : IsTriangleIn G W :=
      isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT).2
    have hclq : G.IsClique W := (isTriangleIn_iff.mp htri).2
    have hvv₁ne : v ≠ v₁ := hvv₁.ne
    intro x hxW
    rcases eq_or_ne x v with rfl | hxv
    · exact hvC
    · rcases eq_or_ne x v₁ with rfl | hxv₁
      · exact hv₁S
      · exact hmem_inf hvv₁ne (hclq hxW hv hxv) (hclq hxW hv₁ hxv₁) hvC hv₁S
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hWeq, _, gac, gad, gbc, gbd, gcd,
      hdomc, hdomd, _⟩ := diamondUnit_structure hcf hreg hD
    have hvv₁ne : v ≠ v₁ := hvv₁.ne
    have hdom_mem : ∀ z : V, IsDominatingInUnit G W z → z ∈ C := fun z hz ↦ by
      rcases eq_or_ne z v with rfl | hzv
      · exact hvC
      · rcases eq_or_ne z v₁ with rfl | hzv₁
        · exact hv₁S
        · exact hmem_inf hvv₁ne ((isDominatingInUnit_iff.mp hz).2 v hv hzv.symm)
            ((isDominatingInUnit_iff.mp hz).2 v₁ hv₁ hzv₁.symm) hvC hv₁S
    have hcC : c ∈ C := hdom_mem c hdomc
    have hdC : d ∈ C := hdom_mem d hdomd
    intro x hxW
    rw [hWeq] at hxW
    rcases hxW with rfl | rfl | rfl | rfl
    · exact hmem_inf hcd gac gad hcC hdC
    · exact hmem_inf hcd gbc gbd hcC hdC
    · exact hcC
    · exact hdC

/-- **Sharp repair of `obs:adjacent units`**: if `U` and `W` are adjacent units with `u ∈ U`,
`v, v₁ ∈ W`, `G.Adj u v`, `G.Adj v v₁`, and `u, v₁ ∈ percolationClosure G 2 S`, then
`W ⊆ percolationClosure G 2 S`. -/
theorem obs_adjacent_units {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {U W : Set V} (hUW : UnitsAdj G U W)
    {S : Set V} {u v v₁ : V} (huU : u ∈ U) (hvW : v ∈ W) (hv₁W : v₁ ∈ W)
    (huv : G.Adj u v) (hvv₁ : G.Adj v v₁) (huS : u ∈ percolationClosure G 2 S)
    (hv₁S : v₁ ∈ percolationClosure G 2 S) : W ⊆ percolationClosure G 2 S := by
  obtain ⟨hU, hW, hneUW, _⟩ := unitsAdj_iff.mp hUW
  have huW : u ∉ W := Set.disjoint_left.mp
    ((eq_or_disjoint_of_mem_units hU hW).resolve_left hneUW) huU
  exact obs_adjacent_units_subset hconn hcf hreg hne hW huW hvW hv₁W huv hvv₁ huS hv₁S

end AdjacentUnits

/-! ### 4. Classification Theorem (`thm:2percolation`) and `(2, q)`-Spreading -/

section MainTheorem

private lemma exists_entry_in_unit_of_minWalk {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {A U : Set V} (hAne : A.Nonempty) (hUne : U.Nonempty) :
    ∃ a ∈ A, ∃ v ∈ U, ∃ p : G.Walk a v,
      p.length = sInf {n : ℕ | ∃ x ∈ A, ∃ y ∈ U, ∃ q : G.Walk x y, q.length = n} := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨v₀, hv₀⟩ := hUne
  obtain ⟨p₀⟩ := hconn a₀ v₀
  exact Nat.sInf_mem (s := {n : ℕ | ∃ x ∈ A, ∃ y ∈ U, ∃ q : G.Walk x y, q.length = n})
    ⟨p₀.length, a₀, ha₀, v₀, hv₀, p₀, rfl⟩

private lemma walk_first_step {V : Type*} {G : SimpleGraph V} {x y : V}
    (r : G.Walk x y) (hxy : x ≠ y) :
    ∃ z : V, G.Adj x z ∧ ∃ q : G.Walk z y, q.length + 1 = r.length := by
  cases r with
  | nil => exact (hxy rfl).elim
  | cons hadj q => exact ⟨_, hadj, q, rfl⟩

/-- When a connected claw-free cubic graph `G ≇ K₄` does not belong to `𝒩_cubic`, its
`2`-percolation number equals its unit count: `m(G, 2) = u(G)`. -/
theorem percolationNumber_two_eq_unitCount_of_not_inNCubic {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hnot : ¬ InNCubic G) : percolationNumber G 2 = unitCount G := by
  cases nonempty_fintype V
  classical
  refine le_antisymm ?_ (unitCount_le_percolationNumber_two hconn hcf hreg hne)
  obtain ⟨T₁, hT₁, C_a, C_b, hComp⟩ := lem_special_triangle_unit hconn hcf hreg hne hnot
  have hT₁u : T₁ ∈ units G := (mem_triangleUnits_iff.mp hT₁).1
  have hT₁tri : IsTriangleIn G T₁ :=
    isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT₁).2
  have hT₁clq : G.IsClique T₁ := (isTriangleIn_iff.mp hT₁tri).2
  obtain ⟨a, b, c, hab, hac, hbc, hT₁eq, _, _, _⟩ := isTriangleIn_iff_exists_three.mp hT₁tri
  let H : SimpleGraph (T₁ᶜ : Set V) := G.induce (T₁ᶜ : Set V)
  have hex_ext : ∀ t ∈ T₁, ∃ w : V, w ∉ T₁ ∧ G.Adj t w := fun t ht ↦ by
    obtain ⟨w, hw, _⟩ := ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits hreg hT₁ ht
    exact ⟨w, hw⟩
  have haT : a ∈ T₁ := hT₁eq ▸ by simp
  have hbT : b ∈ T₁ := hT₁eq ▸ by simp
  have hcT : c ∈ T₁ := hT₁eq ▸ by simp
  let wa := (hex_ext a haT).choose
  let wb := (hex_ext b hbT).choose
  let wc := (hex_ext c hcT).choose
  have hwa : wa ∉ T₁ ∧ G.Adj a wa := (hex_ext a haT).choose_spec
  have hwb : wb ∉ T₁ ∧ G.Adj b wb := (hex_ext b hbT).choose_spec
  have hwc : wc ∉ T₁ ∧ G.Adj c wc := (hex_ext c hcT).choose_spec
  let ca := H.connectedComponentMk ⟨wa, hwa.1⟩
  let cb := H.connectedComponentMk ⟨wb, hwb.1⟩
  let cc := H.connectedComponentMk ⟨wc, hwc.1⟩
  have hpair_same : ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₁, t₁ ≠ t₂ ∧ ∃ w₁ w₂ : V,
      ∃ hw₁ : w₁ ∉ T₁, ∃ hw₂ : w₂ ∉ T₁, G.Adj t₁ w₁ ∧ G.Adj t₂ w₂ ∧
      H.connectedComponentMk ⟨w₁, hw₁⟩ = H.connectedComponentMk ⟨w₂, hw₂⟩ := by
    by_cases h12 : ca = cb
    · exact ⟨a, haT, b, hbT, hab, wa, wb, hwa.1, hwb.1, hwa.2, hwb.2, h12⟩
    · by_cases h13 : ca = cc
      · exact ⟨a, haT, c, hcT, hac, wa, wc, hwa.1, hwc.1, hwa.2, hwc.2, h13⟩
      · have h23 : cb = cc := by
          rcases hComp ca with h1 | h1 <;> rcases hComp cb with h2 | h2 <;>
            rcases hComp cc with h3 | h3 <;> simp_all
        exact ⟨b, hbT, c, hcT, hbc, wb, wc, hwb.1, hwc.1, hwb.2, hwc.2, h23⟩
  obtain ⟨t₁, ht₁T, t₂, ht₂T, ht₁₂, w₁, w₂, hw₁T, hw₂T, gt₁w₁, gt₂w₂, hw₁₂⟩ := hpair_same
  let C₁ : H.ConnectedComponent := H.connectedComponentMk ⟨w₁, hw₁T⟩
  let S₁ : Set V := Subtype.val '' C₁.supp
  have hw₁S₁ : w₁ ∈ S₁ := ⟨⟨w₁, hw₁T⟩, rfl, rfl⟩
  have hw₂S₁ : w₂ ∈ S₁ := ⟨⟨w₂, hw₂T⟩, hw₁₂.symm, rfl⟩
  have hS₁_disj_T₁ : Disjoint S₁ T₁ := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  let U₁ : Set V := unitOf G w₁
  have hU₁ : U₁ ∈ units G := unitOf_mem_units G w₁
  have hU₁ne : U₁ ≠ T₁ := fun heq ↦ hw₁T (heq ▸ mem_unitOf_self G w₁)
  have hunit_sub_or_disj : ∀ U ∈ units G, U ≠ T₁ → (U ⊆ S₁ ↔ (U ∩ S₁).Nonempty) := by
    intro U hU hUT₁
    refine ⟨fun hsub ↦ let ⟨x, hx⟩ := unit_nonempty hU; ⟨x, hx, hsub hx⟩, fun ⟨x, hxU, hxS₁⟩ ↦ ?_⟩
    have hUdisj : Disjoint U T₁ := (eq_or_disjoint_of_mem_units hU hT₁u).resolve_left hUT₁
    have hUshape := (isDeltaDPartition_iff.mp (isDeltaDPartition_units hconn hcf hreg hne)).2 U hU
    intro y hyU
    have hxT₁ : x ∉ T₁ := Set.disjoint_left.mp hUdisj hxU
    have hyT₁ : y ∉ T₁ := Set.disjoint_left.mp hUdisj hyU
    obtain ⟨p⟩ := unit_preconnected hUshape ⟨y, hyU⟩ ⟨x, hxU⟩
    have hp' : H.Walk ⟨y, hyT₁⟩ ⟨x, hxT₁⟩ :=
      (p.map (Embedding.induce U).toHom).induce (T₁ᶜ) fun z hz ↦ by
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨⟨a, ha⟩, _, hza⟩ := hz
        dsimp at hza
        rw [← hza]
        exact Set.disjoint_left.mp hUdisj ha
    obtain ⟨⟨a, ha⟩, haC₁, hax⟩ := hxS₁
    have hxC₁ : ⟨x, hxT₁⟩ ∈ C₁.supp := by cases hax; exact haC₁
    have hyC₁ : ⟨y, hyT₁⟩ ∈ C₁.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hxC₁ ⊢
      exact (ConnectedComponent.eq.mpr hp'.reachable).trans hxC₁
    exact ⟨⟨y, hyT₁⟩, hyC₁, rfl⟩
  have hU₁sub : U₁ ⊆ S₁ := (hunit_sub_or_disj U₁ hU₁ hU₁ne).mpr ⟨w₁, mem_unitOf_self G w₁, hw₁S₁⟩
  have hnbr_in_unit : ∀ {U : Set V}, U ∈ units G → ∀ {v : V}, v ∈ U →
      ∃ s ∈ U, G.Adj v s := fun {U} hU {v} hv ↦ by
    have h2 := two_le_ncard_neighborSet_inter_unit hconn hcf hreg hne hU hv
    obtain ⟨s, hvs, hsU⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v ∩ U).ncard ≠ 0)
    exact ⟨s, hsU, hvs⟩
  let dIn (U : Set V) : ℕ := sInf {n : ℕ | ∃ u ∈ U₁, ∃ v ∈ U,
    ∃ hu : u ∉ T₁, ∃ hv : v ∉ T₁, ∃ p : H.Walk ⟨u, hu⟩ ⟨v, hv⟩, p.length = n}
  have hexIn : ∀ U ∈ units G, U ⊆ S₁ → U ≠ U₁ →
      ∃ v ∈ U, ∃ y : V, y ∉ U ∧ y ∈ S₁ ∧ G.Adj y v ∧
        (unitOf G y = U₁ ∨ dIn (unitOf G y) < dIn U) := by
    intro U hU hUS₁ hUU₁
    obtain ⟨v₀, hv₀⟩ := unit_nonempty hU
    obtain ⟨⟨a₀, ha₀⟩, ha₀C₁, ha₀eq⟩ := hUS₁ hv₀
    have hv₀T₁ : v₀ ∉ T₁ := by cases ha₀eq; exact ha₀
    have hv₀C₁ : ⟨v₀, hv₀T₁⟩ ∈ C₁.supp := by cases ha₀eq; exact ha₀C₁
    obtain ⟨p₀⟩ := C₁.connected_toSimpleGraph ⟨⟨w₁, hw₁T⟩, rfl⟩ ⟨⟨v₀, hv₀T₁⟩, hv₀C₁⟩
    let p₀H : H.Walk ⟨w₁, hw₁T⟩ ⟨v₀, hv₀T₁⟩ := p₀.map C₁.toSimpleGraph_hom
    have hne_set : {n : ℕ | ∃ u ∈ U₁, ∃ v ∈ U, ∃ hu : u ∉ T₁, ∃ hv : v ∉ T₁,
        ∃ p : H.Walk ⟨u, hu⟩ ⟨v, hv⟩, p.length = n}.Nonempty :=
      ⟨p₀H.length, w₁, mem_unitOf_self G w₁, v₀, hv₀, hw₁T, hv₀T₁, p₀H, rfl⟩
    obtain ⟨u, huU₁, v, hvU, huT, hvT, p, hplen⟩ := Nat.sInf_mem hne_set
    have huv : (⟨u, huT⟩ : (T₁ᶜ : Set V)) ≠ ⟨v, hvT⟩ := fun h ↦ by
      have huv' : u = v := congrArg Subtype.val h
      rw [huv'] at huU₁
      exact Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hU₁ hU).resolve_left hUU₁.symm)
        huU₁ hvU
    obtain ⟨⟨y, hyT⟩, hvy, q, hqlen⟩ := walk_first_step p.reverse huv.symm
    have hqrev_len : q.reverse.length + 1 = dIn U := by
      simpa [Walk.length_reverse, hplen] using hqlen
    have hyU : y ∉ U := fun hyU' ↦ by
      have hle : dIn U ≤ q.reverse.length :=
        Nat.sInf_le ⟨u, huU₁, y, hyU', huT, hyT, q.reverse, rfl⟩
      omega
    have hvC₁ : ⟨v, hvT⟩ ∈ C₁.supp := by
      obtain ⟨⟨a', ha'⟩, ha'C₁, ha'eq⟩ := hUS₁ hvU
      cases ha'eq; exact ha'C₁
    have hyC₁ : ⟨y, hyT⟩ ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp hvC₁ hvy
    have hyS₁ : y ∈ S₁ := ⟨⟨y, hyT⟩, hyC₁, rfl⟩
    refine ⟨v, hvU, y, hyU, hyS₁, hvy.symm, ?_⟩
    by_cases hWU₁ : unitOf G y = U₁
    · exact Or.inl hWU₁
    · refine Or.inr ?_
      have hle : dIn (unitOf G y) ≤ q.reverse.length :=
        Nat.sInf_le ⟨u, huU₁, y, mem_unitOf_self G y, huT, hyT, q.reverse, rfl⟩
      omega
  let dOut (U : Set V) : ℕ :=
    sInf {n : ℕ | ∃ t ∈ T₁, ∃ v ∈ U, ∃ p : G.Walk t v, p.length = n}
  have hexOut : ∀ U ∈ units G, ¬ U ⊆ S₁ → U ≠ T₁ →
      ∃ v ∈ U, ∃ y : V, y ∉ U ∧ y ∉ S₁ ∧ G.Adj y v ∧
        (unitOf G y = T₁ ∨ dOut (unitOf G y) < dOut U) := by
    intro U hU hnotS₁ hUT₁
    obtain ⟨t, htT₁, v, hvU, p, hplen⟩ :=
      exists_entry_in_unit_of_minWalk hconn ⟨t₁, ht₁T⟩ (unit_nonempty hU)
    have htv : t ≠ v := fun h ↦
      Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hT₁u hU).resolve_left hUT₁.symm)
        htT₁ (h ▸ hvU)
    obtain ⟨y, hvy, q, hqlen⟩ := walk_first_step p.reverse htv.symm
    have hqrev_len : q.reverse.length + 1 = dOut U := by
      simpa [Walk.length_reverse, hplen] using hqlen
    have hyU : y ∉ U := fun hyU' ↦ by
      have hle : dOut U ≤ q.reverse.length :=
        Nat.sInf_le ⟨t, htT₁, y, hyU', q.reverse, rfl⟩
      omega
    have hyS₁ : y ∉ S₁ := fun ⟨⟨a', ha'⟩, ha'C₁, ha'eq⟩ ↦ by
      cases ha'eq
      have hvT₁ : v ∉ T₁ :=
        Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hU hT₁u).resolve_left hUT₁) hvU
      have hvC₁ : ⟨v, hvT₁⟩ ∈ C₁.supp :=
        C₁.mem_supp_of_adj_mem_supp ha'C₁ (show H.Adj ⟨a', ha'⟩ ⟨v, hvT₁⟩ from hvy.symm)
      have hvS₁ : v ∈ S₁ := ⟨⟨v, hvT₁⟩, hvC₁, rfl⟩
      exact hnotS₁ ((hunit_sub_or_disj U hU hUT₁).mpr ⟨v, hvU, hvS₁⟩)
    refine ⟨v, hvU, y, hyU, hyS₁, hvy.symm, ?_⟩
    by_cases hWT₁ : unitOf G y = T₁
    · exact Or.inl hWT₁
    · refine Or.inr ?_
      have hle : dOut (unitOf G y) ≤ q.reverse.length :=
        Nat.sInf_le ⟨t, htT₁, y, mem_unitOf_self G y, q.reverse, rfl⟩
      omega
  let pick (U : Set V) : V :=
    if hU : U ∈ units G then
      if hT : U = T₁ then t₁
      else if hU1 : U = U₁ then (hnbr_in_unit hU₁ (mem_unitOf_self G w₁)).choose
      else if hS1 : U ⊆ S₁ then
        (hnbr_in_unit hU (hexIn U hU hS1 hU1).choose_spec.1).choose
      else
        (hnbr_in_unit hU (hexOut U hU hS1 hT).choose_spec.1).choose
    else t₁
  let S : Set V := pick '' units G
  have hScard : S.ncard ≤ unitCount G :=
    (Set.ncard_image_le (Set.toFinite (units G))).trans_eq (unitCount_def G).symm
  let C : Set V := percolationClosure G 2 S
  have hpick_in_C : ∀ U ∈ units G, pick U ∈ C := fun U hU ↦
    subset_percolationClosure G 2 S ⟨U, hU, rfl⟩
  have ht₁C : t₁ ∈ C := by
    have hpt : pick T₁ = t₁ := by dsimp only [pick]; split_ifs <;> first | rfl | contradiction
    exact hpt ▸ hpick_in_C T₁ hT₁u
  have hU₁C : U₁ ⊆ C := by
    let s₁ := (hnbr_in_unit hU₁ (mem_unitOf_self G w₁)).choose
    have hs₁_spec := (hnbr_in_unit hU₁ (mem_unitOf_self G w₁)).choose_spec
    have hpU₁ : pick U₁ = s₁ := by
      dsimp only [pick]; split_ifs <;> first | rfl | contradiction
    have hs₁C : s₁ ∈ C := hpU₁ ▸ hpick_in_C U₁ hU₁
    have ht₁notU₁ : t₁ ∉ U₁ :=
      Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hT₁u hU₁).resolve_left hU₁ne.symm) ht₁T
    exact obs_adjacent_units_subset hconn hcf hreg hne hU₁ ht₁notU₁ (mem_unitOf_self G w₁)
      hs₁_spec.1 gt₁w₁ hs₁_spec.2 ht₁C hs₁C
  have hS₁C_ind : ∀ n : ℕ, ∀ U ∈ units G, U ⊆ S₁ → dIn U = n → U ⊆ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hU hUS₁ hdn
      by_cases hUU₁ : U = U₁
      · exact hUU₁ ▸ hU₁C
      · have hUT₁ : U ≠ T₁ := fun heq ↦
          let ⟨x, hx⟩ := unit_nonempty hU
          Set.disjoint_left.mp hS₁_disj_T₁ (hUS₁ hx) (heq ▸ hx)
        let v := (hexIn U hU hUS₁ hUU₁).choose
        have hvU : v ∈ U := (hexIn U hU hUS₁ hUU₁).choose_spec.1
        obtain ⟨y, hyU, hyS₁, gyv, hor⟩ := (hexIn U hU hUS₁ hUU₁).choose_spec.2
        let s := (hnbr_in_unit hU (hexIn U hU hUS₁ hUU₁).choose_spec.1).choose
        have hs_spec := (hnbr_in_unit hU (hexIn U hU hUS₁ hUU₁).choose_spec.1).choose_spec
        have hpU : pick U = s := by
          dsimp only [pick]; split_ifs; rfl
        have hsC : s ∈ C := hpU ▸ hpick_in_C U hU
        have hyC : y ∈ C := by
          have hWT₁ : unitOf G y ≠ T₁ := fun heq ↦
            Set.disjoint_left.mp hS₁_disj_T₁ hyS₁ (heq ▸ mem_unitOf_self G y)
          have hWS₁ : unitOf G y ⊆ S₁ :=
            (hunit_sub_or_disj _ (unitOf_mem_units G y) hWT₁).mpr ⟨y, mem_unitOf_self G y, hyS₁⟩
          rcases hor with hWU₁ | hlt
          · exact hU₁C (hWU₁ ▸ mem_unitOf_self G y)
          · exact ih (dIn (unitOf G y)) (hdn ▸ hlt) (unitOf G y) (unitOf_mem_units G y)
              hWS₁ rfl (mem_unitOf_self G y)
        exact obs_adjacent_units_subset hconn hcf hreg hne hU hyU hvU hs_spec.1 gyv hs_spec.2
          hyC hsC
  have hS₁C : S₁ ⊆ C := fun x hxS₁ ↦ by
    have hxT₁ : unitOf G x ≠ T₁ := fun heq ↦
      Set.disjoint_left.mp hS₁_disj_T₁ hxS₁ (heq ▸ mem_unitOf_self G x)
    have hxsub : unitOf G x ⊆ S₁ :=
      (hunit_sub_or_disj _ (unitOf_mem_units G x) hxT₁).mpr ⟨x, mem_unitOf_self G x, hxS₁⟩
    exact hS₁C_ind (dIn (unitOf G x)) (unitOf G x) (unitOf_mem_units G x) hxsub rfl
      (mem_unitOf_self G x)
  have hT₁C : T₁ ⊆ C := obs_adjacent_units_subset hconn hcf hreg hne hT₁u hw₂T ht₂T ht₁T
    gt₂w₂.symm (hT₁clq ht₂T ht₁T ht₁₂.symm) (hS₁C hw₂S₁) ht₁C
  have hOutC_ind : ∀ n : ℕ, ∀ U ∈ units G, ¬ U ⊆ S₁ → U ≠ T₁ → dOut U = n → U ⊆ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hU hnotS₁ hUT₁ hdn
      have hUU₁ : U ≠ U₁ := fun heq ↦ hnotS₁ (heq ▸ hU₁sub)
      let v := (hexOut U hU hnotS₁ hUT₁).choose
      have hvU : v ∈ U := (hexOut U hU hnotS₁ hUT₁).choose_spec.1
      obtain ⟨y, hyU, hyS₁, gyv, hor⟩ := (hexOut U hU hnotS₁ hUT₁).choose_spec.2
      let s := (hnbr_in_unit hU (hexOut U hU hnotS₁ hUT₁).choose_spec.1).choose
      have hs_spec := (hnbr_in_unit hU (hexOut U hU hnotS₁ hUT₁).choose_spec.1).choose_spec
      have hpU : pick U = s := by
        dsimp only [pick]; split_ifs; rfl
      have hsC : s ∈ C := hpU ▸ hpick_in_C U hU
      have hyC : y ∈ C := by
        by_cases hWT₁ : unitOf G y = T₁
        · exact hT₁C (hWT₁ ▸ mem_unitOf_self G y)
        · have hlt : dOut (unitOf G y) < dOut U := hor.resolve_left hWT₁
          have hWnotS₁ : ¬ unitOf G y ⊆ S₁ := fun hsub ↦ hyS₁ (hsub (mem_unitOf_self G y))
          exact ih (dOut (unitOf G y)) (hdn ▸ hlt) (unitOf G y) (unitOf_mem_units G y)
            hWnotS₁ hWT₁ rfl (mem_unitOf_self G y)
      exact obs_adjacent_units_subset hconn hcf hreg hne hU hyU hvU hs_spec.1 gyv hs_spec.2
        hyC hsC
  have hperc : IsPercolatingSet G 2 S := by
    refine (isPercolatingSet_iff G 2 S).mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    let U := unitOf G x
    have hU : U ∈ units G := unitOf_mem_units G x
    by_cases hUT₁ : U = T₁
    · exact hT₁C (hUT₁ ▸ mem_unitOf_self G x)
    · by_cases hUS₁ : U ⊆ S₁
      · exact hS₁C (hUS₁ (mem_unitOf_self G x))
      · exact hOutC_ind (dOut U) U hU hUS₁ hUT₁ rfl (mem_unitOf_self G x)
  exact (percolationNumber_le_of_isPercolatingSet hperc).trans hScard

/-- **`thm:2percolation`** (`percolationNumber` form): for every finite connected claw-free cubic
graph `G ≇ K₄`, `m(G, 2) = u(G) + 1` if `G ∈ 𝒩_cubic`, and `m(G, 2) = u(G)` otherwise. -/
theorem thm_2percolation_percolationNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    percolationNumber G 2 =
      @ite ℕ (InNCubic G) (Classical.propDecidable _) (unitCount G + 1) (unitCount G) := by
  split_ifs with hG
  · exact prop_2percolation_diamond_neck_percolationNumber hG
  · exact percolationNumber_two_eq_unitCount_of_not_inNCubic hconn hcf hreg hne hG

/-- **`thm:2percolation`**: for every finite connected claw-free cubic graph `G ≇ K₄`,
`b_2(G) = u(G) + 1` if `G ∈ 𝒩_cubic`, and `b_2(G) = u(G)` otherwise. -/
theorem thm_2percolation {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    G.neighborPercolationNum 2 =
      @ite ℕ (InNCubic G) (Classical.propDecidable _) (unitCount G + 1) (unitCount G) :=
  (percolationNumber_eq_neighborPercolationNum G 2).symm.trans
    (thm_2percolation_percolationNumber hconn hcf hreg hne)

/-- **`cor:2percolation`** (general `q ≥ 3` form): for every finite connected claw-free cubic
graph `G ≇ K₄` and every `q ≥ 3`, `σ_{(2, q)}(G) = u(G) + 1` if `G ∈ 𝒩_cubic`, and
`σ_{(2, q)}(G) = u(G)` otherwise. -/
theorem cor_2percolation {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {q : ℕ∞} (hq : 3 ≤ q) :
    spreadingNumber G 2 q =
      @ite ℕ (InNCubic G) (Classical.propDecidable _) (unitCount G + 1) (unitCount G) := by
  have hspread : spreadingNumber G 2 q = percolationNumber G 2 := by
    have hdeg : ∀ u : V, (G.neighborSet u).encard ≤ q := fun u ↦ by
      rw [← (Set.toFinite _).cast_ncard_eq, G.ncard_neighborSet u, hreg u]
      exact hq
    have hcl : ∀ B : Set V, spreadingClosure G 2 q B = percolationClosure G 2 B :=
      spreadingClosure_eq_percolationClosure_of_forall_encard_neighborSet_le (by omega) hdeg
    simp only [spreadingNumber_def, percolationNumber_def, isSpreadingSet_iff,
      isPercolatingSet_iff, hcl]
  exact hspread.trans (thm_2percolation_percolationNumber hconn hcf hreg hne)

/-- **`cor:2percolation`**: for every finite connected claw-free cubic graph `G ≇ K₄`,
`σ_{(2, 3)}(G) = u(G) + 1` if `G ∈ 𝒩_cubic`, and `σ_{(2, 3)}(G) = u(G)` otherwise. -/
theorem cor_2percolation_three {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    spreadingNumber G 2 3 =
      @ite ℕ (InNCubic G) (Classical.propDecidable _) (unitCount G + 1) (unitCount G) :=
  cor_2percolation hconn hcf hreg hne le_rfl

end MainTheorem

end Papers.arxiv_2411_14889

end
