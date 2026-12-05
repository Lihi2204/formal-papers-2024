module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.StarConstructions
public import Papers.arxiv_2412_18853.StarBlockDecomp
public import Papers.arxiv_2412_18853.BlockStructure

import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitConnectivity
import PaperLib.Combinatorics.ExtremalGraphTheory.LuoCliqueCircumference
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Cycle Generalized Turán Theorem (Lemma 3.1, Theorem 1.7, Corollary 1.8)

Formalizes the odd-circumference results from Xiamiao Zhao and Mei Lu, *Generalized Turán
problems for a matching and long cycles* (`arXiv:2412.18853`):

- `tau_lt_two_mul_of_three_le` and `two_mul_le_tau_iff`: characterization of `2 * k ≤ tau k r`.
- `lemma_3_1_minBlocks`: Lemma 3.1 (minimum-block uniqueness of `H_{n, 2k+1, k}`).
- `exists_genTuranNum_odd_eq`: Theorem 1.7 (exact value and extremal graphs in all three regimes).
- `exists_genTuranNum_odd_two`: Corollary 1.8 (the edge case `r = 2`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 1: Threshold `tau k r` for `r ≥ 3` -/

private lemma mul_choose_lt_two_mul_choose {k r : ℕ} (hk : 2 ≤ k) (hr3 : 3 ≤ r) (hr : r ≤ k + 1) :
    (2 * k - 1) * k.choose (r - 1) < (2 * k).choose r := by
  induction r, hr3 using Nat.le_induction with
  | base =>
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hc1 := Nat.choose_succ_right_eq (2 * k) 2
    have hc2 : 2 * (2 * k).choose 2 = 2 * k * (2 * k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * k)).two_dvd]
    have h3 : 6 * (2 * k).choose 3 = 4 * ((2 * k - 1) * k * (k - 1)) := by
      have : 2 * k - 2 = 2 * (k - 1) := by omega
      nlinarith
    have hpos : 0 < (2 * k - 1) * k * (k - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith
  | succ r hr3 ih =>
    have h1 : k.choose r * r = k.choose (r - 1) * (k - (r - 1)) := by
      simpa [show r - 1 + 1 = r by omega] using Nat.choose_succ_right_eq k (r - 1)
    have h2 := Nat.choose_succ_right_eq (2 * k) r
    have hcoef : (k - (r - 1)) * (r + 1) ≤ (2 * k - r) * r := by
      zify [show r - 1 ≤ k by omega, show r ≤ 2 * k by omega, show 1 ≤ r by omega]; nlinarith
    have hstep1 := Nat.mul_lt_mul_of_pos_right (ih (by omega))
      (Nat.mul_pos (show 0 < k - (r - 1) by omega) (show 0 < r + 1 by omega))
    have hstep2 := Nat.mul_le_mul_left ((2 * k).choose r) hcoef
    have hlhs : ((2 * k - 1) * k.choose r) * (r * (r + 1)) =
        (2 * k - 1) * k.choose (r - 1) * ((k - (r - 1)) * (r + 1)) := by
      rw [show ((2 * k - 1) * k.choose r) * (r * (r + 1)) =
        (2 * k - 1) * (k.choose r * r) * (r + 1) by ring, h1]; ring
    have hrhs : (2 * k).choose (r + 1) * (r * (r + 1)) =
        (2 * k).choose r * ((2 * k - r) * r) := by
      rw [show (2 * k).choose (r + 1) * (r * (r + 1)) =
        ((2 * k).choose (r + 1) * (r + 1)) * r by ring, h2]; ring
    exact Nat.lt_of_mul_lt_mul_right (by omega :
      ((2 * k - 1) * k.choose r) * (r * (r + 1)) < (2 * k).choose (r + 1) * (r * (r + 1)))

/-- For `k ≥ 2` and `3 ≤ r ≤ k + 1`, the threshold satisfies `tau k r ≤ 2 * k - 1`. -/
theorem tau_lt_two_mul_of_three_le {k r : ℕ} (hk : 2 ≤ k) (hr3 : 3 ≤ r) (hr : r ≤ k + 1) :
    tau k r ≤ 2 * k - 1 := by
  rw [tau_def]; refine Nat.sInf_le ⟨by omega, ?_⟩
  rw [show 2 * k - 1 + 1 = 2 * k by omega]; exact mul_choose_lt_two_mul_choose hk hr3 hr

/-- For `k ≥ 2` and `2 ≤ r ≤ k + 1`, the inequality `2 * k ≤ tau k r` holds iff `r = 2`. -/
theorem two_mul_le_tau_iff {k r : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k + 1) :
    2 * k ≤ tau k r ↔ r = 2 :=
  ⟨fun htau ↦ by by_contra hne; have := tau_lt_two_mul_of_three_le hk (by omega) hr; omega,
   fun h ↦ by subst h; rw [tau_two (by omega)]⟩

/-! ### Section 2: Star-Block Counting and Matching Helpers -/

private lemma card_coe {V : Type*} (S : Finset V) [Fintype (S : Set V)] :
    Fintype.card (S : Set V) = S.card := Fintype.card_coe S

private lemma starBlockData_card_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s₁ : V} (d : StarBlockData G s₁) :
    Fintype.card V = (d.blocks ⟨0, d.h_pos⟩).card +
      ∑ i ∈ Finset.univ.filter (fun i : Fin d.h ↦ i.1 ≠ 0), ((d.blocks i).card - 1) := by
  classical
  let nonZero : Finset (Fin d.h) := Finset.univ.filter (fun i : Fin d.h ↦ i.1 ≠ 0)
  have hdisj_sub : (nonZero : Set (Fin d.h)).PairwiseDisjoint (fun i ↦ (d.blocks i).erase s₁) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦
      hij (d.eq_of_mem_of_ne (mem_erase.mp hvi).2 (mem_erase.mp hvj).2 (mem_erase.mp hvi).1)
  have hdisj0 : Disjoint (d.blocks ⟨0, d.h_pos⟩)
      (nonZero.biUnion fun i ↦ (d.blocks i).erase s₁) :=
    Finset.disjoint_left.mpr fun v hv0 hvu ↦ by
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvu
      exact (mem_filter.mp hi).2
        (congrArg Fin.val (d.eq_of_mem_of_ne (mem_erase.mp hvi).2 hv0 (mem_erase.mp hvi).1))
  have huniv : Finset.univ = d.blocks ⟨0, d.h_pos⟩ ∪
      nonZero.biUnion (fun i ↦ (d.blocks i).erase s₁) := by
    ext v; simp only [mem_univ, mem_union, mem_biUnion, mem_erase]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    by_cases hv : v ∈ d.blocks ⟨0, d.h_pos⟩
    · exact .inl hv
    · obtain ⟨i, hi⟩ := d.cover v
      exact .inr ⟨i, mem_filter.mpr ⟨mem_univ i, fun h ↦ hv ((Fin.ext h : i = ⟨0, d.h_pos⟩) ▸ hi)⟩,
        fun h ↦ hv (h ▸ d.s₁_mem ⟨0, d.h_pos⟩), hi⟩
  change (Finset.univ : Finset V).card = _
  rw [huniv, card_union_of_disjoint hdisj0, card_biUnion hdisj_sub]
  exact congrArg _ (sum_congr rfl fun i _ ↦ card_erase_of_mem (d.s₁_mem i))

private lemma starBlockData_clique_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s₁ : V} (d : StarBlockData G s₁) {r : ℕ} (hr : 2 ≤ r) :
    (G.cliqueFinset r).card = (G.cliqueFinsetOn (d.blocks ⟨0, d.h_pos⟩) r).card +
      ∑ i ∈ Finset.univ.filter (fun i : Fin d.h ↦ i.1 ≠ 0),
        (G.cliqueFinsetOn (d.blocks i) r).card := by
  rw [d.card_cliqueFinset_eq_sum hr,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, d.h_pos⟩ : Fin d.h))]
  exact congrArg _ (sum_congr (by ext i; simp [Fin.ext_iff]) fun _ _ ↦ rfl)

private lemma card_cliqueFinsetOn_of_isClique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Finset V} (hK : G.IsClique (B : Set V)) (r : ℕ) :
    (G.cliqueFinsetOn B r).card = B.card.choose r := by
  rw [show G.cliqueFinsetOn B r = B.powersetCard r by
    ext t; rw [mem_cliqueFinsetOn_iff, mem_powersetCard]
    exact ⟨fun ⟨hs, _, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hK.subset (coe_subset.mpr hs), hc⟩⟩,
    card_powersetCard]

private lemma card_div_two_le_matchingNumber_of_isClique {V : Type*} {G : SimpleGraph V}
    {B : Finset V} (hK : G.IsClique (B : Set V)) :
    B.card / 2 ≤ (G.induce (B : Set V)).matchingNumber := by
  classical
  let eB : Fin (Fintype.card (B : Set V)) ≃ (B : Set V) := (Fintype.equivFin (B : Set V)).symm
  have hcard : Fintype.card (B : Set V) = B.card := card_coe B
  let f : Fin (B.card / 2) → (B : Set V) := fun i ↦ eB ⟨2 * i.1, by omega⟩
  let g : Fin (B.card / 2) → (B : Set V) := fun i ↦ eB ⟨2 * i.1 + 1, by omega⟩
  refine (le_matchingNumber_iff.trans cliqueUnion_two_isContained_iff).mpr ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro i j h; have := congrArg Fin.val (eB.injective h); exact Fin.ext (by dsimp at this; omega)
  · intro i j h; have := congrArg Fin.val (eB.injective h); exact Fin.ext (by dsimp at this; omega)
  · intro i j h; have := congrArg Fin.val (eB.injective h); dsimp at this; omega
  · intro i; refine hK (f i).2 (g i).2 fun h ↦ ?_
    have := congrArg Fin.val (eB.injective (Subtype.ext h)); dsimp at this; omega

/-! ### Section 3: Lemma 3.1 (`lemma_3_1_minBlocks`) -/

private lemma nonFirst_block_cliques_le_of_two_mul_le_tau {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r s M_B₁ : ℕ}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k + 1) (htau : 2 * k ≤ tau k r)
    (data : StarExtremalData G r (2 * k + 1) s M_B₁) (i : Fin data.d.h) (hi : i.1 ≠ 0) :
    (G.cliqueFinsetOn (data.d.blocks i) r).card ≤
      ((data.d.blocks i).card - 1) * k.choose (r - 1) := by
  have hr_eq : r = 2 := (two_mul_le_tau_iff hk hr2 hr).mp htau; subst hr_eq
  set m := (data.d.blocks i).card; have hm2 : 2 ≤ m := data.d.card_ge_two i
  by_cases hm_le : m ≤ 2 * k
  · have h2 := choose_le_mul_of_lt_tau (k := k) (r := 2) (k₀ := m - 1) (by omega)
      (by rw [tau_two (by omega)]; omega)
    rw [show m - 1 + 1 = m by omega] at h2
    exact le_trans (card_cliqueFinsetOn_le G (data.d.blocks i) 2) h2
  · push Not at hm_le
    have hluo := card_cliqueFinset_le_max_extremalCliqueCount_of_isVertexConnected_two
      (G := G.induce (data.d.blocks i : Set V)) (k := 2 * k + 1) (r := 2) (by omega)
      (by rw [card_coe]; omega) le_rfl (data.d.isVertexConnected_two_of_three_le (i :=
        i) (by omega))
      ((data.d.isLongCycleFree_iff (2 * k + 1)).mp
        (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp data.ext).1).1 i)
    rw [card_cliqueFinset_induce_eq_card_cliqueFinsetOn, card_coe,
      show (2 * k + 1 - 1) / 2 = k by omega] at hluo
    change _ ≤ max (extremalCliqueCount m (2 * k + 1) 2 2)
      (extremalCliqueCount m (2 * k + 1) k 2) at hluo
    refine le_trans hluo (max_le ?_ ?_)
    · rw [extremalCliqueCount_two, Nat.choose_one_right, show 2 * k + 1 - 2 = 2 * k - 1 by omega]
      have hch : 2 * (2 * k - 1).choose 2 = (2 * k - 1) * (2 * k - 2) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * k - 1)).two_dvd,
          show 2 * k - 1 - 1 = 2 * k - 2 by omega]
      zify [show 2 * k - 1 ≤ m by omega, show 1 ≤ m by omega, show 1 ≤ 2 * k by omega,
        show 2 ≤ 2 * k by omega] at hch ⊢; nlinarith
    · rw [extremalCliqueCount_two, Nat.choose_one_right, show 2 * k + 1 - k = k + 1 by omega]
      have hch : 2 * (k + 1).choose 2 = (k + 1) * k := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd,
          Nat.add_sub_cancel]
      zify [show k + 1 ≤ m by omega, show 1 ≤ m by omega] at hch ⊢; nlinarith

private lemma starExtremalData_of_extremalSplitGraph {V : Type*} [Fintype V] [DecidableEq V]
    {k r s M_B₁ : ℕ} (hk : 2 ≤ k) (hs : 2 * k + 1 ≤ s)
    (hn_large : 2 * s + 3 * k + 6 ≤ Fintype.card V) (hn_M : M_B₁ ≤ Fintype.card V)
    (hext : IsExtremalGraph (extremalSplitGraph (Fintype.card V) (2 * k + 1) k) r (2 * k + 1) s) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj)
      (data : StarExtremalData H r (2 * k + 1) s M_B₁),
      data.d.h = 1 ∧ Nonempty (H ≃g extremalSplitGraph (Fintype.card V) (2 * k + 1) k) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ := extremalSplitGraph (Fintype.card V) (2 * k + 1) k
  let H : SimpleGraph V := SimpleGraph.comap e G₀
  let iso : H ≃g G₀ := { toEquiv := e, map_rel_iff' := Iff.rfl }
  let eUniv : H.induce (Finset.univ : Finset V) ≃g G₀ :=
    { toFun := fun x ↦ e x.1, invFun := fun y ↦ ⟨e.symm y, mem_univ _⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun _ ↦ by simp, map_rel_iff' := Iff.rfl }
  have h2conn_univ : (H.induce (Finset.univ : Finset V)).IsVertexConnected 2 := by
    have hG₀ := isVertexConnected_two_extremalSplitGraph (n := Fintype.card V) (k := 2 * k + 1)
      (a := k) hk (by omega) (by omega)
    rw [isVertexConnected_iff] at hG₀ ⊢
    refine ⟨by rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, card_univ]
               exact_mod_cast (by omega : 3 ≤ Fintype.card V), fun S hS u v ↦ ?_⟩
    have hu' : eUniv u.1 ∉ eUniv '' S := fun ⟨_, hw, hw'⟩ ↦ u.2 (eUniv.injective hw' ▸ hw)
    have hv' : eUniv v.1 ∉ eUniv '' S := fun ⟨_, hw, hw'⟩ ↦ v.2 (eUniv.injective hw' ▸ hw)
    obtain ⟨p⟩ := hG₀.2 (lt_of_le_of_lt (Set.encard_image_le eUniv S) hS) ⟨_, hu'⟩ ⟨_, hv'⟩
    let ι : G₀.induce (eUniv '' S)ᶜ →g (H.induce (Finset.univ : Finset V)).induce Sᶜ :=
      { toFun := fun x ↦ ⟨eUniv.symm x.1, fun hx ↦ x.2 ⟨_, hx, eUniv.apply_symm_apply _⟩⟩
        map_rel' := fun hxy ↦ eUniv.symm.map_rel_iff.mpr hxy }
    exact ⟨(Subtype.ext (eUniv.symm_apply_apply u.1) : ι ⟨_, hu'⟩ = u) ▸
      (Subtype.ext (eUniv.symm_apply_apply v.1) : ι ⟨_, hv'⟩ = v) ▸ p.map ι⟩
  have hblk_univ : H.IsBlock (Finset.univ : Finset V) := by
    rw [Finset.coe_univ]
    exact (isBlock_and_three_le_encard_iff_maximal_isVertexConnected_two.mpr
      ⟨by rwa [← Finset.coe_univ], fun _ _ _ ↦ Set.subset_univ _⟩).1
  let s₁ : V := e.symm ⟨0, by omega⟩
  let S₀ : Finset V := (extremalSplitGraphPartA (Fintype.card V) k).map e.symm.toEmbedding
  let Y : Finset V :=
    (extremalSplitGraphPartB (Fintype.card V) (2 * k + 1) k).map e.symm.toEmbedding
  let d : StarBlockData H s₁ :=
    { h := 1, h_pos := le_rfl, blocks := fun _ ↦ Finset.univ, s₁_mem := fun _ ↦ mem_univ _
      card_ge_two := fun _ ↦ by rw [card_univ]; omega
      pairwise_inter := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      cover := fun v ↦ ⟨⟨0, Nat.zero_lt_one⟩, mem_univ v⟩
      adj_iff := fun u v _ ↦ ⟨⟨0, Nat.zero_lt_one⟩, mem_univ u, mem_univ v⟩
      isBlock := fun _ ↦ hblk_univ }
  have hmatch_H : H.matchingNumber = k := by
    rw [iso.matchingNumber_eq, matchingNumber_extremalSplitGraph (by omega) (by omega)]; omega
  have hmatch_univ : (H.induce (Finset.univ : Finset V)).matchingNumber = k := by
    rw [eUniv.matchingNumber_eq, matchingNumber_extremalSplitGraph (by omega) (by omega)]; omega
  refine ⟨H, inferInstance,
    { S₀ := S₀, Y := Y, s₁ := s₁
      hs₁ := mem_map.mpr ⟨⟨0, by omega⟩, mem_extremalSplitGraphPartA.mpr (show 0 < k by omega), rfl⟩
      d := d, S₀_sub := subset_univ _, Y_sub := subset_univ _
      disj_S₀_Y := Finset.disjoint_left.mpr fun _ hvS hvY ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hvS; obtain ⟨y, hy, hyx⟩ := mem_map.mp hvY
        have hxy : x = y := e.symm.injective hyx.symm; subst hxy
        exact Finset.disjoint_left.mp (disjoint_extremalSplitGraphPartA_partB
          (n := Fintype.card V) (k := 2 * k + 1) (a := k) (by omega)) hx hy
      S₀_card := by rw [card_map, card_extremalSplitGraphPartA (by omega)]; omega
      S₀_clique := fun _ hx _ hy hxy ↦ by
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx; obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        change G₀.Adj (e (e.symm x')) (e (e.symm y'))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact isClique_extremalSplitGraph_partA_union_partC (by omega)
          (mem_union_left _ hx') (mem_union_left _ hy') fun h ↦ hxy (by rw [h])
      Y_nbr := fun y hy ↦ by
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        have hy'B : k + 1 ≤ y'.1 := by have := mem_extremalSplitGraphPartB.mp hy'; omega
        ext u; rw [mem_neighborFinset, mem_map]
        refine ⟨fun hadj ↦ ?_, fun ⟨x, hx, hx_eq⟩ ↦ ?_⟩
        · change G₀.Adj (e (e.symm y')) (e u) at hadj
          rw [e.apply_symm_apply, extremalSplitGraph_adj] at hadj
          refine ⟨e u, mem_extremalSplitGraphPartA.mpr ?_, e.symm_apply_apply u⟩
          rcases hadj.2 with h1 | h2 | ⟨h3, _⟩ <;> omega
        · subst hx_eq; have hxA : x.1 < k := mem_extremalSplitGraphPartA.mp hx
          change G₀.Adj (e (e.symm y')) (e (e.symm x))
          rw [e.apply_symm_apply, e.apply_symm_apply, extremalSplitGraph_adj]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, .inr (.inl hxA)⟩
      Y_ge := by rw [card_map, card_extremalSplitGraphPartB]; omega
      B₀_ge := by change M_B₁ ≤ (Finset.univ : Finset V).card; rw [card_univ]; exact hn_M
      ext := (Iso.isExtremalGraph_iff iso).mpr hext
      B₀_2conn := h2conn_univ
      B₀_match_ge := by
        change (2 * k + 1 - 1) / 2 ≤ (H.induce (Finset.univ : Finset V)).matchingNumber
        rw [hmatch_univ]; omega
      s₁_covered := by
        let eDel : ((H.induce (Finset.univ : Finset V)).induce
            ({⟨s₁, mem_univ s₁⟩}ᶜ : Set (Finset.univ : Finset V))) ≃g
            G₀.induce ({(⟨0, by omega⟩ : Fin (Fintype.card V))}ᶜ : Set (Fin (Fintype.card V))) :=
          { toFun := fun x ↦ ⟨e x.1.1, fun hx ↦ x.2 (Subtype.ext (e.injective (by
              simp only [Set.mem_singleton_iff] at hx; simp [s₁, hx])))⟩
            invFun := fun y ↦ ⟨⟨e.symm y.1, mem_univ _⟩, fun hy ↦ y.2 (e.symm.injective (by
              simpa [s₁] using congrArg Subtype.val hy))⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
            map_rel_iff' := Iff.rfl }
        change ((H.induce (Finset.univ : Finset V)).induce
          ({⟨s₁, mem_univ s₁⟩}ᶜ : Set (Finset.univ : Finset V))).matchingNumber + 1 =
          (H.induce (Finset.univ : Finset V)).matchingNumber
        rw [eDel.matchingNumber_eq, matchingNumber_extremalSplitGraph_delete_partA (by omega)
          (by omega) (by omega) ⟨0, by omega⟩ (show 0 < k by omega), hmatch_univ]; omega
      match_decomp := by
        have : IsEmpty {i : Fin d.h // i.1 ≠ 0} :=
          ⟨fun ⟨⟨v, hv⟩, hne⟩ ↦ hne (show v = 0 by dsimp [d] at hv; omega)⟩
        rw [Fintype.sum_empty, add_zero]
        change H.matchingNumber = (H.induce (Finset.univ : Finset V)).matchingNumber
        rw [hmatch_H, hmatch_univ] },
    rfl, ⟨iso⟩⟩

/-- **Lemma 3.1**: When `2 * k ≤ tau k r` (`k ≥ 2`, `2 ≤ r ≤ k + 1`, `s ≥ 2 * k + 1`),
for sufficiently large `M_B₁`, every star-extremal graph `G` with
`data : StarExtremalData G r (2 * k + 1) s M_B₁` satisfies
`(G.cliqueFinset r).card ≤ (k + 1).choose r + (|V| - k - 1) * k.choose (r - 1)`.
Moreover, if `data` minimizes the block count `data.d.h` among all star-extremal graphs on `V`,
then `data.d.h = 1` and `G ≃g extremalSplitGraph |V| (2 * k + 1) k`; and whenever `data.d.h = 1`,
equality in the `r`-clique bound holds iff `G ≃g extremalSplitGraph |V| (2 * k + 1) k`. -/
theorem lemma_3_1_minBlocks {k r s : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k + 1)
    (hs : 2 * k + 1 ≤ s) (htau : 2 * k ≤ tau k r) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {M_B₁ : ℕ}
      (data : StarExtremalData G r (2 * k + 1) s M_B₁),
      N ≤ M_B₁ →
      (G.cliqueFinset r).card ≤
        (k + 1).choose r + (Fintype.card V - k - 1) * k.choose (r - 1) ∧
      ((∀ (H : SimpleGraph V) [DecidableRel H.Adj]
          (data' : StarExtremalData H r (2 * k + 1) s M_B₁), data.d.h ≤ data'.d.h) →
        data.d.h = 1 ∧
        Nonempty (G ≃g extremalSplitGraph (Fintype.card V) (2 * k + 1) k)) ∧
      (data.d.h = 1 →
        ((G.cliqueFinset r).card =
          (k + 1).choose r + (Fintype.card V - k - 1) * k.choose (r - 1) ↔
        Nonempty (G ≃g extremalSplitGraph (Fintype.card V) (2 * k + 1) k))) := by
  obtain ⟨N_luo, hluo⟩ := exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half
    (k := 2 * k + 1) (r := r) (by omega) hr2 (by omega)
  refine ⟨max N_luo (2 * s + 3 * k + 6), ?_⟩
  intro V _ _ G _ M_B₁ data hM
  set n := Fintype.card V
  have hB₀_card : M_B₁ ≤ data.B₀.card := data.B₀_ge
  have hB₀_le_n : data.B₀.card ≤ n := card_le_univ _
  have hluo_B₀ := hluo (G.induce (data.B₀ : Set V)) (by rw [card_coe]; omega) data.B₀_2conn
    ((data.d.isLongCycleFree_iff (2 * k + 1)).mp
      (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp data.ext).1).1 ⟨0, data.d.h_pos⟩)
  rw [card_cliqueFinset_induce_eq_card_cliqueFinsetOn, card_coe,
    show (2 * k + 1 - 1) / 2 = k by omega, extremalCliqueCount_def,
    show 2 * k + 1 - k = k + 1 by omega] at hluo_B₀
  have hcard_eq := starBlockData_card_eq data.d
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin data.d.h ↦ i.1 ≠ 0),
        (G.cliqueFinsetOn (data.d.blocks i) r).card ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin data.d.h ↦ i.1 ≠ 0),
        ((data.d.blocks i).card - 1)) * k.choose (r - 1) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i hi ↦
      nonFirst_block_cliques_le_of_two_mul_le_tau hk hr2 hr htau data i (mem_filter.mp hi).2
  have hub : (G.cliqueFinset r).card ≤ (k + 1).choose r + (n - k - 1) * k.choose (r - 1) := by
    have hsub : data.B₀.card - (k + 1) + ∑ i ∈ Finset.univ.filter (fun i : Fin data.d.h ↦ i.1 ≠ 0),
        ((data.d.blocks i).card - 1) = n - k - 1 := by rw [data.B₀_def] at hB₀_card ⊢; omega
    have h1 := Nat.add_le_add hluo_B₀.1 hsum_le
    rw [data.B₀_def] at h1; rw [← starBlockData_clique_eq data.d hr2, ← data.B₀_def] at h1
    rw [add_assoc, ← add_mul, hsub] at h1; exact h1
  have hH_cmf : IsCycleMatchingFree (extremalSplitGraph n (2 * k + 1) k) (2 * k + 1) s :=
    isCycleMatchingFree_iff.mpr ⟨isLongCycleFree_extremalSplitGraph (by omega) (by omega), by
      rw [matchingNumber_extremalSplitGraph (by omega) (by omega)]; omega⟩
  have hH_clq : ((extremalSplitGraph n (2 * k + 1) k).cliqueFinset r).card =
      (k + 1).choose r + (n - k - 1) * k.choose (r - 1) := by
    rw [card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
      extremalCliqueCount_def, show 2 * k + 1 - k = k + 1 by omega,
      show n - (k + 1) = n - k - 1 by omega]
  have hH_le : ((extremalSplitGraph n (2 * k + 1) k).cliqueFinset r).card ≤
      genTuranNum n r (2 * k + 1) s := by
    simpa [Fintype.card_fin] using
      card_cliqueFinset_le_genTuranNum (extremalSplitGraph n (2 * k + 1) k) (r := r) hH_cmf
  have hdata_ext : (G.cliqueFinset r).card = genTuranNum n r (2 * k + 1) s :=
    (isExtremalGraph_iff.mp data.ext).2
  have hgt_eq : genTuranNum n r (2 * k + 1) s =
      (k + 1).choose r + (n - k - 1) * k.choose (r - 1) := by omega
  have hiff_of_h1 : data.d.h = 1 →
      ((G.cliqueFinset r).card = (k + 1).choose r + (n - k - 1) * k.choose (r - 1) ↔
      Nonempty (G ≃g extremalSplitGraph n (2 * k + 1) k)) := fun hh1 ↦ by
    have hB₀_univ : data.B₀ = Finset.univ := by
      ext v; simp only [mem_univ, iff_true]; obtain ⟨i, hi⟩ := data.d.cover v
      rwa [data.B₀_def, ← (Fin.ext (by omega) : i = ⟨0, data.d.h_pos⟩)]
    let eG : G.induce (data.B₀ : Set V) ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hB₀_univ ▸ mem_univ v⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    rw [show (G.cliqueFinset r).card = (G.cliqueFinsetOn data.B₀ r).card by
      rw [hB₀_univ, card_cliqueFinsetOn_univ], ← show data.B₀.card - (k + 1) = n - k - 1 by
        rw [hB₀_univ, card_univ]; omega,
      hluo_B₀.2, show data.B₀.card = n by rw [hB₀_univ, card_univ]]
    exact ⟨fun ⟨e⟩ ↦ ⟨eG.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eG.trans e⟩⟩
  refine ⟨hub, fun hmin ↦ ?_, hiff_of_h1⟩
  obtain ⟨H, _, data', hh1', _⟩ := starExtremalData_of_extremalSplitGraph (V := V) (M_B₁ := M_B₁)
    hk hs (by omega) (by omega) (isExtremalGraph_iff.mpr ⟨hH_cmf, by rw [Fintype.card_fin, hH_clq,
      hgt_eq]⟩)
  have hh1 : data.d.h = 1 := by have := hmin H data'; have := data.d.h_pos; omega
  exact ⟨hh1, (hiff_of_h1 hh1).mp (hdata_ext.trans hgt_eq)⟩

/-! ### Section 4: Block Gain and Lower-Bound Constructions -/

private def blockGain (k r m : ℕ) : ℤ :=
  (m.choose r : ℤ) - ((m - 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ)

private lemma hConst_of_not_two_mul_le {r k s : ℕ} (h1 : ¬ 2 * k ≤ tau k r) :
    hConst r k s = ((k + 1).choose r : ℤ) - ((k + 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) +
      (((s - k) / (k - 1) : ℕ) : ℤ) * blockGain k r (2 * k) +
      if 2 * ((s - k) % (k - 1)) + 1 < tau k r then 0
      else blockGain k r (2 * ((s - k) % (k - 1)) + 2) := by
  rw [hConst_def]; dsimp only; simp only [h1, ↓reduceIte]; unfold blockGain
  split_ifs
  · simp only [Nat.cast_add, Nat.cast_mul]; ring
  · simp only [show 2 * ((s - k) % (k - 1)) + 2 - 1 = 2 * ((s - k) % (k - 1)) + 1 by omega,
      Nat.cast_add, Nat.cast_mul]; ring

private lemma blockGain_le_zero_of_lt_tau {k r m : ℕ} (hm : 2 ≤ m) (hlt : m - 1 < tau k r) :
    blockGain k r m ≤ 0 := by
  have h := choose_le_mul_of_lt_tau (k := k) (r := r) (k₀ := m - 1) (by omega) hlt
  rw [show m - 1 + 1 = m by omega] at h
  have : (m.choose r : ℤ) ≤ ((m - 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) := by exact_mod_cast h
  unfold blockGain; linarith

private lemma blockGain_pos_of_tau_le {k r m : ℕ} (hr2 : 2 ≤ r) (hm : 2 ≤ m)
    (hle : tau k r ≤ m - 1) : 0 < blockGain k r m := by
  have h := lt_choose_of_tau_le (k := k) (r := r) (k' := m - 1) hr2 hle
  rw [show m - 1 + 1 = m by omega] at h
  have : ((m - 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) < (m.choose r : ℤ) := by exact_mod_cast h
  unfold blockGain; linarith

private lemma blockGain_le_of_le_of_tau_le {k r m M : ℕ} (hr2 : 2 ≤ r) (hm : 2 ≤ m) (hM : m ≤ M)
    (htau : tau k r ≤ M - 1) : blockGain k r m ≤ blockGain k r M := by
  by_cases hlt : m - 1 < tau k r
  · exact le_trans (blockGain_le_zero_of_lt_tau hm hlt)
      (le_of_lt (blockGain_pos_of_tau_le hr2 (by omega) htau))
  · push Not at hlt
    have hmono := choose_sub_mul_mono_of_tau_le (k := k) (r := r) (k' := m - 1) (b := M - m) hr2 hlt
    rwa [show m - 1 + 1 = m by omega, show m - 1 + (M - m) = M - 1 by omega,
      show M - 1 + 1 = M by omega] at hmono

private lemma regime1_construction {k r s n : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hs : 2 * k + 1 ≤ s)
    (htau : 2 * k ≤ tau k r) (hn : 2 * k + 1 ≤ n) :
    IsCycleMatchingFree (extremalSplitGraph n (2 * k + 1) k) (2 * k + 1) s ∧
    (((extremalSplitGraph n (2 * k + 1) k).cliqueFinset r).card : ℤ) =
      (k.choose (r - 1) : ℤ) * (n : ℤ) + hConst r k s := by
  refine ⟨isCycleMatchingFree_iff.mpr ⟨isLongCycleFree_extremalSplitGraph (by omega) (by omega),
    by rw [matchingNumber_extremalSplitGraph (by omega) hn]; omega⟩, ?_⟩
  rw [card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega),
    extremalCliqueCount_def, hConst_def]
  dsimp only; simp only [htau, ↓reduceIte, show 2 * k + 1 - k = k + 1 by omega]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show k + 1 ≤ n by omega)]; ring

private lemma regime2_construction {k r s n : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hs : 2 * k + 1 ≤ s)
    (h1 : ¬ 2 * k ≤ tau k r) (h2 : 2 * ((s - k) % (k - 1)) + 1 < tau k r)
    (hn : ((s - k) / (k - 1)) * (2 * k - 1) + (2 * k + 1) ≤ n) :
    let q := (s - k) / (k - 1)
    let G := starSplitCliqueGraph (n - q * (2 * k - 1)) (2 * k + 1) k (fun _ : Fin q ↦ 2 * k)
    Fintype.card (Fin (n - q * (2 * k - 1)) ⊕ (Σ _ : Fin q, Fin (2 * k - 1))) = n ∧
    IsCycleMatchingFree G (2 * k + 1) s ∧
    ((G.cliqueFinset r).card : ℤ) = (k.choose (r - 1) : ℤ) * (n : ℤ) + hConst r k s := by
  set q := (s - k) / (k - 1)
  have hdiv : q * (k - 1) + (s - k) % (k - 1) = s - k := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (s - k) (k - 1)
  refine ⟨?_, isCycleMatchingFree_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, sum_const, card_univ,
      smul_eq_mul]; omega
  · exact isLongCycleFree_starSplitCliqueGraph (by omega) (by omega) le_rfl (fun _ ↦ by omega)
  · refine le_trans (matchingNumber_starSplitCliqueGraph_le (by omega) (by omega) (by omega)) ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      show (2 * k + 1) / 2 = k by omega, show (2 * k - 1) / 2 = k - 1 by omega]; omega
  · rw [card_cliqueFinset_starSplitCliqueGraph (by omega) (by omega) (by omega) (fun _ ↦ by omega)
      hr2, extremalCliqueCount_def, hConst_of_not_two_mul_le h1]
    simp only [h2, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      show 2 * k + 1 - k = k + 1 by omega]; unfold blockGain
    have hle1 : q * (2 * k - 1) ≤ n := by omega
    have hle2 : k + 1 ≤ n - q * (2 * k - 1) := by omega
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle2, Nat.cast_sub hle1]; ring

private lemma regime3_construction {k r s n : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hs : 2 * k + 1 ≤ s)
    (h3 : tau k r ≤ 2 * ((s - k) % (k - 1)) + 1)
    (hn : ((s - k) / (k - 1)) * (2 * k - 1) + (2 * ((s - k) % (k - 1)) + 1) + (2 * k + 1) ≤ n) :
    let q := (s - k) / (k - 1)
    let t := (s - k) % (k - 1)
    let b : Fin (q + 1) → ℕ := fun i ↦ if i.1 < q then 2 * k else 2 * t + 2
    let G := starSplitCliqueGraph (n - q * (2 * k - 1) - (2 * t + 1)) (2 * k + 1) k b
    Fintype.card (Fin (n - q * (2 * k - 1) - (2 * t + 1)) ⊕ (Σ i : Fin (q + 1), Fin (b i - 1))) =
      n ∧
    IsCycleMatchingFree G (2 * k + 1) s ∧
    ((G.cliqueFinset r).card : ℤ) = (k.choose (r - 1) : ℤ) * (n : ℤ) + hConst r k s := by
  set q := (s - k) / (k - 1); set t := (s - k) % (k - 1)
  let b : Fin (q + 1) → ℕ := fun i ↦ if i.1 < q then 2 * k else 2 * t + 2
  have ht_lt : t < k - 1 := Nat.mod_lt (s - k) (by omega)
  have hdiv : q * (k - 1) + t = s - k := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (s - k) (k - 1)
  have hsum : ∀ f : ℕ → ℕ, ∑ i : Fin (q + 1), f (b i) = q * f (2 * k) + f (2 * t + 2) := fun f ↦ by
    rw [Fin.sum_univ_castSucc, sum_congr rfl fun (i : Fin q) _ ↦ (by simp [b, i.2] :
        f (b i.castSucc) = f (2 * k)),
      show f (b (Fin.last q)) = f (2 * t + 2) by simp [b],
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨?_, isCycleMatchingFree_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    have hv := hsum (· - 1)
    change n - q * (2 * k - 1) - (2 * t + 1) + ∑ i : Fin (q + 1), (b i - 1) = n; omega
  · exact isLongCycleFree_starSplitCliqueGraph (by omega) (by omega) le_rfl
      (fun i ↦ by split_ifs <;> omega)
  · refine le_trans (matchingNumber_starSplitCliqueGraph_le (by omega) (by omega) (by omega)) ?_
    have hm := hsum (fun x ↦ (x - 1) / 2)
    rw [hm, show (2 * k + 1) / 2 = k by omega, show (2 * k - 1) / 2 = k - 1 by omega,
      show (2 * t + 2 - 1) / 2 = t by omega]; omega
  · rw [card_cliqueFinset_starSplitCliqueGraph (by omega) (by omega) (by omega)
      (fun i ↦ by split_ifs <;> omega) hr2, extremalCliqueCount_def, hsum (·.choose r),
      hConst_of_not_two_mul_le (by omega), show 2 * k + 1 - k = k + 1 by omega]
    have hnot2 : ¬ 2 * ((s - k) % (k - 1)) + 1 < tau k r := by omega
    simp only [hnot2, ↓reduceIte]; unfold blockGain
    have hq_eq : (s - k) / (k - 1) = q := rfl
    have ht_eq : (s - k) % (k - 1) = t := rfl
    rw [hq_eq, ht_eq]
    have hle1 : q * (2 * k - 1) ≤ n := by omega
    have hle2 : 2 * t + 1 ≤ n - q * (2 * k - 1) := by omega
    have hle3 : k + 1 ≤ n - q * (2 * k - 1) - (2 * t + 1) := by omega
    simp only [show 2 * t + 2 - 1 = 2 * t + 1 by omega, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hle3, Nat.cast_sub hle2, Nat.cast_sub hle1]; ring

/-! ### Section 5: Upper Bound, Theorem 1.7, and Corollary 1.8 -/

private lemma sum_blockGain_med_bound {ι : Type*} {k r p q t : ℕ} {med : Finset ι} {sz : ι → ℕ}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (htau_k : tau k r ≤ 2 * k - 1) (hpq : p ≤ q) (hmed1 : med.card ≤ 1)
    (hsz : ∀ i ∈ med, 2 ≤ sz i ∧ sz i ≤ 2 * k - 1 ∧ Even (sz i))
    (hmatch : p * (k - 1) + ∑ i ∈ med, (sz i - 1) / 2 ≤ q * (k - 1) + t) :
    (p : ℤ) * blockGain k r (2 * k) + ∑ i ∈ med, blockGain k r (sz i) ≤
      (q : ℤ) * blockGain k r (2 * k) +
      if 2 * t + 1 < tau k r then 0 else blockGain k r (2 * t + 2) := by
  classical
  have hgk_pos : 0 < blockGain k r (2 * k) := blockGain_pos_of_tau_le hr2 (by omega) htau_k
  have hextra_nn : (0 : ℤ) ≤ if 2 * t + 1 < tau k r then 0 else blockGain k r (2 * t + 2) := by
    split_ifs with h; · exact le_rfl
    · exact le_of_lt (blockGain_pos_of_tau_le hr2 (by omega) (by omega))
  by_cases hemp : med = ∅
  · rw [hemp, Finset.sum_empty, add_zero]
    linarith [mul_le_mul_of_nonneg_right (show (p : ℤ) ≤ (q : ℤ) by exact_mod_cast hpq)
      (le_of_lt hgk_pos)]
  · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hmed_eq : med = {j₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj₀, fun x hx ↦ Finset.card_le_one.mp hmed1 x hx j₀ hj₀⟩
    rw [hmed_eq, Finset.sum_singleton]
    obtain ⟨hj_ge, hj_le, hj_ev⟩ := hsz j₀ hj₀
    by_cases heq : p = q
    · rw [hmed_eq, Finset.sum_singleton, heq] at hmatch; rw [Nat.even_iff] at hj_ev; rw [heq]
      split_ifs with hlt
      · linarith [blockGain_le_zero_of_lt_tau hj_ge (by omega : sz j₀ - 1 < tau k r)]
      · linarith [blockGain_le_of_le_of_tau_le hr2 hj_ge (by omega : sz j₀ ≤ 2 * t + 2)
          (by omega : tau k r ≤ 2 * t + 2 - 1)]
    · have hgb := blockGain_le_of_le_of_tau_le hr2 hj_ge (by omega : sz j₀ ≤ 2 * k) htau_k
      have hmul : ((p + 1 : ℕ) : ℤ) * blockGain k r (2 * k) ≤ (q : ℤ) * blockGain k r (2 * k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p + 1 ≤ q)) (le_of_lt hgk_pos)
      push_cast at hmul; linarith

private lemma odd_upper_bound {k r s : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k + 1)
    (hs : 2 * k + 1 ≤ s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (genTuranNum n r (2 * k + 1) s : ℤ) ≤
        (k.choose (r - 1) : ℤ) * (n : ℤ) + hConst r k s := by
  obtain ⟨N_luo, hluo⟩ := exists_card_cliqueFinset_le_and_eq_iff_extremalSplitGraph_half
    (k := 2 * k + 1) (r := r) (by omega) hr2 (by omega)
  obtain ⟨N_red, hred⟩ := exists_reduced_starExtremalGraph (a := 2 * k + 1) (r := r) (s := s)
    (M_B₁ := max N_luo (2 * k + 1)) (by omega) hr2 (by omega) (by omega)
  refine ⟨N_red, fun n hn ↦ ?_⟩
  obtain ⟨S, _, data, _, hbounds, hmed_card⟩ := hred (V := Fin n) (by simpa using hn)
  have hB₀_k : k + 1 ≤ data.B₀.card := by
    have := le_trans (le_max_right N_luo (2 * k + 1)) data.B₀_ge; rw [data.B₀_def]; omega
  have hluo_B₀ := (hluo (S.induce (data.B₀ : Set (Fin n)))
    (by rw [card_coe]; exact le_trans (le_max_left _ _) data.B₀_ge) data.B₀_2conn
    ((data.d.isLongCycleFree_iff (2 * k + 1)).mp
      (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp data.ext).1).1 ⟨0, data.d.h_pos⟩)).1
  rw [card_cliqueFinset_induce_eq_card_cliqueFinsetOn, card_coe,
    show (2 * k + 1 - 1) / 2 = k by omega, extremalCliqueCount_def,
    show 2 * k + 1 - k = k + 1 by omega] at hluo_B₀
  let nonZero : Finset (Fin data.d.h) := Finset.univ.filter (fun i : Fin data.d.h ↦ i.1 ≠ 0)
  let big : Finset (Fin data.d.h) := nonZero.filter (fun i ↦ (data.d.blocks i).card = 2 * k)
  let med : Finset (Fin data.d.h) := nonZero.filter (fun i ↦ (data.d.blocks i).card ≤ 2 * k - 1)
  have hdisj_bm : Disjoint big med := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunion_bm : nonZero = big ∪ med := by
    ext i; simp only [big, med, mem_union, mem_filter]
    refine ⟨fun hi ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    have := (hbounds i (mem_filter.mp hi).2).2.1
    by_cases heq : (data.d.blocks i).card = 2 * k
    · exact .inl ⟨hi, heq⟩
    · exact .inr ⟨hi, by omega⟩
  have hmed_le1 : med.card ≤ 1 := by
    have hodd : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
    simp only [hodd, ↓reduceIte, show 2 * k + 1 - 2 - 0 = 2 * k - 1 by omega] at hmed_card
    rwa [show med = (Finset.univ : Finset (Fin data.d.h)).filter
      (fun i ↦ i.1 ≠ 0 ∧ (data.d.blocks i).card ≤ 2 * k - 1) by ext i; simp [med, nonZero]]
  have hcard_n : n = data.B₀.card + ∑ i ∈ nonZero, ((data.d.blocks i).card - 1) := by
    rw [data.B₀_def]; simpa [Fintype.card_fin] using starBlockData_card_eq data.d
  have hclq_eq : (S.cliqueFinset r).card = (S.cliqueFinsetOn data.B₀ r).card +
      ∑ i ∈ nonZero, (data.d.blocks i).card.choose r := by
    rw [starBlockData_clique_eq data.d hr2]
    exact congrArg _ (sum_congr rfl fun i hi ↦
      card_cliqueFinsetOn_of_isClique (hbounds i (mem_filter.mp hi).2).2.2.1 r)
  set q := (s - k) / (k - 1); set t := (s - k) % (k - 1)
  have ht_lt : t < k - 1 := Nat.mod_lt (s - k) (by omega)
  have hdiv : q * (k - 1) + t = s - k := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (s - k) (k - 1)
  have hmatch_bm : big.card * (k - 1) + ∑ i ∈ med, ((data.d.blocks i).card - 1) / 2 ≤
      q * (k - 1) + t := by
    have hle_s := (isCycleMatchingFree_iff.mp (isExtremalGraph_iff.mp data.ext).1).2
    have hB₀_m : k ≤ (S.induce (data.d.blocks ⟨0, data.d.h_pos⟩ : Set (Fin n))).matchingNumber := by
      have := data.B₀_match_ge; omega
    have hsub_sum : ∑ i ∈ nonZero, ((data.d.blocks i).card - 1) / 2 ≤
        ∑ i : {i : Fin data.d.h // i.1 ≠ 0},
          (S.induce ((data.d.blocks i.1).erase data.s₁ : Set (Fin n))).matchingNumber := by
      rw [Finset.sum_subtype nonZero (p := fun i : Fin data.d.h ↦ i.1 ≠ 0)
        (fun i ↦ by simp [nonZero]) (fun i ↦ ((data.d.blocks i).card - 1) / 2)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := card_div_two_le_matchingNumber_of_isClique
        ((hbounds i.1 i.2).2.2.1.subset (coe_subset.mpr (erase_subset data.s₁ (data.d.blocks i.1))))
      rwa [card_erase_of_mem (data.d.s₁_mem i.1)] at this
    rw [data.match_decomp] at hle_s
    have hbig_m : ∑ i ∈ big, ((data.d.blocks i).card - 1) / 2 = big.card * (k - 1) := by
      rw [sum_congr rfl fun i hi ↦ (by rw [(mem_filter.mp hi).2]; omega :
        ((data.d.blocks i).card - 1) / 2 = k - 1), sum_const, smul_eq_mul]
    rw [hunion_bm, Finset.sum_union hdisj_bm, hbig_m] at hsub_sum; omega
  have hbig_le_q : big.card ≤ q := by
    by_contra hgt; push Not at hgt
    have h1 : (q + 1) * (k - 1) ≤ big.card * (k - 1) := Nat.mul_le_mul_right (k - 1) hgt
    have h2 : (q + 1) * (k - 1) = q * (k - 1) + (k - 1) := by ring
    omega
  have hmaster : (genTuranNum n r (2 * k + 1) s : ℤ) ≤
      (k.choose (r - 1) : ℤ) * (n : ℤ) + ((k + 1).choose r : ℤ) -
      ((k + 1 : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) + (big.card : ℤ) * blockGain k r (2 * k) +
      ∑ i ∈ med, blockGain k r (data.d.blocks i).card := by
    have hclq_z : (genTuranNum n r (2 * k + 1) s : ℤ) ≤ ((k + 1).choose r : ℤ) +
        ((data.B₀.card - (k + 1) : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) +
        ∑ i ∈ nonZero, ((data.d.blocks i).card.choose r : ℤ) := by
      rw [show genTuranNum n r (2 * k + 1) s = (S.cliqueFinset r).card by
        simpa [Fintype.card_fin] using (isExtremalGraph_iff.mp data.ext).2.symm, hclq_eq]
      exact_mod_cast Nat.add_le_add_right hluo_B₀ _
    have hsum_id : ∑ i ∈ nonZero, ((data.d.blocks i).card.choose r : ℤ) =
        (big.card : ℤ) * blockGain k r (2 * k) + ∑ i ∈ med, blockGain k r (data.d.blocks i).card +
        ((∑ i ∈ nonZero, ((data.d.blocks i).card - 1) : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) := by
      have h1 : ∑ i ∈ nonZero, ((data.d.blocks i).card.choose r : ℤ) =
          (∑ i ∈ nonZero, blockGain k r (data.d.blocks i).card) +
          ((∑ i ∈ nonZero, ((data.d.blocks i).card - 1) : ℕ) : ℤ) * (k.choose (r - 1) : ℤ) := by
        push_cast [Finset.sum_mul]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by unfold blockGain; ring
      rw [h1, hunion_bm, Finset.sum_union hdisj_bm,
        Finset.sum_congr rfl fun i hi ↦ (by rw [(mem_filter.mp hi).2] :
          blockGain k r (data.d.blocks i).card = blockGain k r (2 * k)),
        Finset.sum_const, nsmul_eq_mul]
    have hB₀_z : ((data.B₀.card - (k + 1) : ℕ) : ℤ) +
        ((∑ i ∈ nonZero, ((data.d.blocks i).card - 1) : ℕ) : ℤ) = (n : ℤ) - ((k + 1 : ℕ) : ℤ) := by
      have : (data.B₀.card - (k + 1)) + ∑ i ∈ nonZero, ((data.d.blocks i).card - 1) + (k + 1) = n :=
        by omega
      zify [hB₀_k] at this ⊢; linarith
    rw [hsum_id] at hclq_z; nlinarith
  by_cases h1 : 2 * k ≤ tau k r
  · rw [hConst_def]; dsimp only; simp only [h1, ↓reduceIte]
    have hg_med : ∑ i ∈ med, blockGain k r (data.d.blocks i).card ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ blockGain_le_zero_of_lt_tau
        (by have := (hbounds i (mem_filter.mp (mem_filter.mp hi).1).2).1; omega)
        (by have := (mem_filter.mp hi).2; omega)
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg big.card)
      (blockGain_le_zero_of_lt_tau (k := k) (r := r) (m := 2 * k) (by omega) (by omega))
    linarith
  · rw [hConst_of_not_two_mul_le h1]
    have hrem := sum_blockGain_med_bound (sz := fun i ↦ (data.d.blocks i).card) hk hr2 (by omega)
      hbig_le_q hmed_le1 (fun i hi ↦ by
        have hb := hbounds i (mem_filter.mp (mem_filter.mp hi).1).2
        have hle := (mem_filter.mp hi).2
        exact ⟨by omega, hle, hb.2.2.2 (by omega)⟩) hmatch_bm
    linarith

/-- **Theorem 1.7**: For `k ≥ 2`, `2 ≤ r ≤ k + 1`, and `s ≥ 2 * k + 1`, letting
`q := (s - k) / (k - 1)` and `t := (s - k) % (k - 1)`, for all sufficiently large `n`:
1. `(genTuranNum n r (2 * k + 1) s : ℤ) = (k.choose (r - 1) : ℤ) * (n : ℤ) + hConst r k s`,
2. if `2 * k ≤ tau k r`, then `extremalSplitGraph n (2 * k + 1) k` is extremal,
3. if `2 * t + 1 < tau k r ∧ tau k r ≤ 2 * k - 1`, then
   `starSplitCliqueGraph (n - q * (2 * k - 1)) (2 * k + 1) k (fun _ : Fin q ↦ 2 * k)` is extremal,
4. if `tau k r ≤ 2 * t + 1`, then
   `starSplitCliqueGraph (n - q * (2 * k - 1) - (2 * t + 1)) (2 * k + 1) k
     (fun i : Fin (q + 1) ↦ if i.1 < q then 2 * k else 2 * t + 2)` is extremal. -/
theorem exists_genTuranNum_odd_eq {k r s : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k + 1)
    (hs : 2 * k + 1 ≤ s) :
    let q := (s - k) / (k - 1)
    let t := (s - k) % (k - 1)
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (genTuranNum n r (2 * k + 1) s : ℤ) = (k.choose (r - 1) : ℤ) * (n : ℤ) + hConst r k s ∧
      (2 * k ≤ tau k r →
        IsExtremalGraph (extremalSplitGraph n (2 * k + 1) k) r (2 * k + 1) s) ∧
      (2 * t + 1 < tau k r ∧ tau k r ≤ 2 * k - 1 →
        IsExtremalGraph
          (starSplitCliqueGraph (n - q * (2 * k - 1)) (2 * k + 1) k (fun _ : Fin q ↦ 2 * k))
          r (2 * k + 1) s) ∧
      (tau k r ≤ 2 * t + 1 →
        IsExtremalGraph
          (starSplitCliqueGraph (n - q * (2 * k - 1) - (2 * t + 1)) (2 * k + 1) k
            (fun i : Fin (q + 1) ↦ if i.1 < q then 2 * k else 2 * t + 2))
          r (2 * k + 1) s) := by
  set q := (s - k) / (k - 1); set t := (s - k) % (k - 1)
  obtain ⟨N_up, hup⟩ := odd_upper_bound hk hr2 hr hs
  refine ⟨max N_up (q * (2 * k - 1) + (2 * t + 1) + (2 * k + 1)), fun n hn ↦ ?_⟩
  have hn_ge : q * (2 * k - 1) + (2 * t + 1) + (2 * k + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge2 : q * (2 * k - 1) + (2 * k + 1) ≤ n := by omega
  have hlb_n : (k.choose (r - 1) : ℤ) * (n : ℤ) + hConst r k s ≤
      (genTuranNum n r (2 * k + 1) s : ℤ) := by
    by_cases h1 : 2 * k ≤ tau k r
    · obtain ⟨hcmf, hclq⟩ := regime1_construction (n := n) hk hr2 hs h1 (by omega)
      have hle := card_cliqueFinset_le_genTuranNum (extremalSplitGraph n (2 * k + 1) k) (r :=
        r) hcmf
      rw [Fintype.card_fin] at hle; linarith [Int.ofNat_le.mpr hle]
    · by_cases h2 : 2 * t + 1 < tau k r
      · obtain ⟨hcard, hcmf, hclq⟩ := regime2_construction (n := n) hk hr2 hs h1 h2 hn_ge2
        have hle := card_cliqueFinset_le_genTuranNum _ (r := r) hcmf
        rw [hcard] at hle; linarith [Int.ofNat_le.mpr hle]
      · obtain ⟨hcard, hcmf, hclq⟩ := regime3_construction (n := n) hk hr2 hs (by omega) hn_ge
        have hle := card_cliqueFinset_le_genTuranNum _ (r := r) hcmf
        rw [hcard] at hle; linarith [Int.ofNat_le.mpr hle]
  have heq := le_antisymm (hup n (le_trans (le_max_left _ _) hn)) hlb_n
  refine ⟨heq, fun h1 ↦ ?_, fun ⟨h2, h1'⟩ ↦ ?_, fun h3 ↦ ?_⟩
  · obtain ⟨hcmf, hclq⟩ := regime1_construction (n := n) hk hr2 hs h1 (by omega)
    exact isExtremalGraph_iff.mpr
      ⟨hcmf, by rw [Fintype.card_fin]; exact Int.ofNat.inj (hclq.trans heq.symm)⟩
  · obtain ⟨hcard, hcmf, hclq⟩ := regime2_construction (n := n) hk hr2 hs (by omega) h2 hn_ge2
    exact isExtremalGraph_iff.mpr ⟨hcmf, by rw [hcard]; exact Int.ofNat.inj (hclq.trans heq.symm)⟩
  · obtain ⟨hcard, hcmf, hclq⟩ := regime3_construction (n := n) hk hr2 hs h3 hn_ge
    exact isExtremalGraph_iff.mpr ⟨hcmf, by rw [hcard]; exact Int.ofNat.inj (hclq.trans heq.symm)⟩

/-- **Corollary 1.8**: For `k ≥ 2` and `s ≥ 2 * k + 1`, for all sufficiently large `n`,
`genTuranNum n 2 (2 * k + 1) s = k.choose 2 + k * (n - k)` and
`extremalSplitGraph n (2 * k + 1) k` is extremal. -/
theorem exists_genTuranNum_odd_two {k s : ℕ} (hk : 2 ≤ k) (hs : 2 * k + 1 ≤ s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      genTuranNum n 2 (2 * k + 1) s = k.choose 2 + k * (n - k) ∧
      IsExtremalGraph (extremalSplitGraph n (2 * k + 1) k) 2 (2 * k + 1) s := by
  obtain ⟨N, hN⟩ := exists_genTuranNum_odd_eq (k := k) (r := 2) (s := s) hk le_rfl (by omega) hs
  refine ⟨max N (k + 1), fun n hn ↦ ?_⟩
  have htau : 2 * k ≤ tau k 2 := by rw [tau_two (by omega)]
  obtain ⟨heq, hext, _, _⟩ := hN n (le_trans (le_max_left _ _) hn)
  refine ⟨?_, hext htau⟩
  rw [hConst_def] at heq; dsimp only at heq
  simp only [htau, ↓reduceIte, show 2 - 1 = 1 by rfl, Nat.choose_one_right] at heq
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  exact Int.ofNat.inj (by
    change (genTuranNum n 2 (2 * k + 1) s : ℤ) = ((k.choose 2 + k * (n - k) : ℕ) : ℤ)
    rw [heq, hch]; push_cast [show k ≤ n by omega]; ring)

end Papers.arxiv_2412_18853
