module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.P8FreeFiveBase

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Girth-$5$ Classification for Connected $\{C_3, C_4, P_8\}$-Free Graphs with $\delta(G) \ge 3$

This module completes the girth-$5$ case of Theorem A (`\label{Thm-P8-free}`, Chudnovsky and
Stacho) under standard Lean axioms: combining `P8FreeFiveBase` with exact neighborhood and
uniqueness analysis around a distance-$2$ hub when `fiveCycleD G v` is nonempty, every finite
connected $\{C_3, C_4, P_8\}$-free simple graph $G$ with $\delta(G) \ge 3$ containing an induced
$5$-cycle is isomorphic either to `petersenGraph` or to `heawoodContracted`.

## Main declarations

- `nonempty_iso_heawoodContracted_of_nonemptyD`.
- `nonempty_iso_petersen_or_heawoodContracted_of_fiveCycle`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 1.1 (`main.tex` lines
  602–607), Theorem A (`\label{Thm-P8-free}`, Chudnovsky and Stacho): `D ≠ ∅` contracted-Heawood
  subcase and full $5$-cycle dichotomy.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### Hub neighbor forcing and uniqueness of `heawoodContracted` when `D ≠ ∅` -/

section NonemptyDClassification

private lemma fiveCycleD_hub_left_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    (hdeg : 3 ≤ G.minDegree) {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {z a₀ a₁ a₃ : V} (hz : z ∈ fiveCycleD G v)
    (ha₀ : a₀ ∈ fiveCycleA G v 0) (ha₁ : a₁ ∈ fiveCycleA G v 1)
    (ha₃ : a₃ ∈ fiveCycleA G v 3) (hNz : G.neighborSet z = {a₀, a₁, a₃}) :
    ∃ b₂ ∈ fiveCycleA G v 2, G.neighborSet a₀ = {v 0, z, b₂} := by
  have hza₀ : G.Adj z a₀ := by rw [← mem_neighborSet, hNz]; simp
  have hza₁ : G.Adj z a₁ := by rw [← mem_neighborSet, hNz]; simp
  have hza₃ : G.Adj z a₃ := by rw [← mem_neighborSet, hNz]; simp
  have ha₀₁_ne : a₀ ≠ a₁ := fun h ↦ by
    have := fiveCycleA_disj hc34 hv_inj hv_adj ha₀ (h ▸ ha₁); simp at this
  have hn_a₀_A3 : ∀ {u₉' : V}, u₉' ∈ fiveCycleA G v 3 → ¬ G.Adj a₀ u₉' := by
    intro u₉' hu₉' ha₀u₉'
    have hnd_u₉' : ¬ G.Adj z u₉' := hc34.not_adj_of_adj_adj hza₀ ha₀u₉'
    have ha₃_ne : a₃ ≠ u₉' := fun h ↦ hnd_u₉' (h ▸ hza₃)
    have hna₁_u₉' : ¬ G.Adj a₁ u₉' :=
      hc34.not_adj_of_common_neighbors ha₀₁_ne (fiveCycleD_ne_A hz hu₉')
        hza₀.symm ha₀u₉' hza₁.symm
    obtain ⟨x₄, hx₄⟩ := fiveCycleA_nonempty hdeg hv_adj 4
    have hnz_x₄ : ¬ G.Adj z x₄ := by
      intro hzx₄
      have hmem : x₄ ∈ ({a₀, a₁, a₃} : Set V) := hNz ▸ hzx₄
      rcases hmem with rfl | rfl | rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₄ ha₀; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₄ ha₁; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₄ ha₃; simp at this
    by_cases ha₁x₄ : G.Adj a₁ x₄
    · exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := a₃) (v₁ := v 3) (v₂ := u₉') (v₃ := a₀)
        (v₄ := v 0) (v₅ := v 1) (v₆ := a₁) (v₇ := x₄)
        (adj_of_mem_fiveCycleA ha₃).symm (adj_of_mem_fiveCycleA hu₉')
        ha₀u₉'.symm (adj_of_mem_fiveCycleA ha₀).symm
        ((hv_adj 0 1).mpr (Or.inl rfl)) (adj_of_mem_fiveCycleA ha₁) ha₁x₄
        ha₃_ne (mem_fiveCycleA_nonC ha₀ 3).symm (mem_fiveCycleA_nonC hu₉' 0)
        (mem_fiveCycleA_nonC ha₀ 1) (mem_fiveCycleA_nonC ha₁ 0).symm
        (mem_fiveCycleA_nonC hx₄ 1).symm
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₃ (by decide))
        ((hv_adj 3 1).not.mpr (by decide))
        (fun h ↦ hna₁_u₉' h.symm)
        (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hx₄ ha₀ h.symm)
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₃ (by decide))
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₁ (by decide) h.symm)
        (fiveCycleA_not_adj_succ hc34 hv_adj hu₉' hx₄)
        (hc34.not_adj_of_adj_adj hza₃.symm hza₁)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₄ (by decide) h.symm)
        (fiveCycleA_not_adj_succ hc34 hv_adj ha₃ hx₄))
    · exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v 1) (v₁ := a₁) (v₂ := z) (v₃ := a₀)
        (v₄ := u₉') (v₅ := v 3) (v₆ := v 4) (v₇ := x₄)
        (adj_of_mem_fiveCycleA ha₁) hza₁.symm hza₀ ha₀u₉' (adj_of_mem_fiveCycleA hu₉').symm
        ((hv_adj 3 4).mpr (Or.inl rfl)) (adj_of_mem_fiveCycleA hx₄)
        (fiveCycleD_ne_v hz 1).symm ha₀₁_ne.symm (fiveCycleD_ne_A hz hu₉')
        (mem_fiveCycleA_nonC ha₀ 3) (mem_fiveCycleA_nonC hu₉' 4)
        (mem_fiveCycleA_nonC hx₄ 3).symm
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₉' (by decide) h.symm)
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₁ (by decide))
        (fiveCycleD_not_adj_v hz 4)
        (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hx₄ ha₀ h.symm)
        ((hv_adj 1 3).not.mpr (by decide))
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₁ (by decide))
        hnz_x₄
        ((hv_adj 1 4).not.mpr (by decide))
        ha₁x₄
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₄ (by decide) h.symm))
  have ha₀_ext_mem : ∀ {w : V}, G.Adj a₀ w → w ≠ v 0 → w ≠ z → w ∈ fiveCycleA G v 2 := by
    intro w ha₀w hw0 hwz
    rcases fiveCycle_mem_U_or_D hc34 hv_inj hv_adj ha₀ ha₀w hw0 with ⟨j, hwj⟩ | hwD
    · rcases fiveCycleA_adj_offset hc34 hv_adj ha₀ hwj ha₀w with rfl | rfl
      · exact hwj
      · exact False.elim (hn_a₀_A3 hwj ha₀w)
    · exact False.elim (hwz (fiveCycleD_consec_unique_left hc34 hfree hv_inj hv_adj
        hz ha₀ ha₁ hza₀ hza₁ hwD ha₀w))
  obtain ⟨b₂, ha₀b₂, hb₂_ne_0, hb₂_ne_z⟩ :=
    exists_adj_ne_ne_of_three_le_minDegree hdeg a₀ (v 0) z
  have hb₂ : b₂ ∈ fiveCycleA G v 2 := ha₀_ext_mem ha₀b₂ hb₂_ne_0 hb₂_ne_z
  refine ⟨b₂, hb₂, ?_⟩
  ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ha₀w ↦ ?_, fun hw ↦ ?_⟩
  · by_cases hw0 : w = v 0
    · exact Or.inl hw0
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    exact Or.inr (Or.inr (fiveCycleA_inter_subsingleton hc34
      (not_mem_fiveCycleC_of_mem_fiveCycleA ha₀) 2
      ⟨ha₀w, ha₀_ext_mem ha₀w hw0 hwz⟩ ⟨ha₀b₂, hb₂⟩))
  · rcases hw with rfl | rfl | rfl
    · exact (adj_of_mem_fiveCycleA ha₀).symm
    · exact hza₀.symm
    · exact ha₀b₂

private lemma fiveCycleD_hub_right_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc34 : IsC3C4Free G) (hfree : ¬ (pathGraph 8 ⊴ G))
    (hdeg : 3 ≤ G.minDegree) {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {z a₀ a₁ a₃ : V} (hz : z ∈ fiveCycleD G v)
    (ha₀ : a₀ ∈ fiveCycleA G v 0) (ha₁ : a₁ ∈ fiveCycleA G v 1)
    (ha₃ : a₃ ∈ fiveCycleA G v 3) (hNz : G.neighborSet z = {a₀, a₁, a₃}) :
    ∃ b₄ ∈ fiveCycleA G v 4, G.neighborSet a₁ = {v 1, z, b₄} := by
  let v' : Fin 5 → V := fun k ↦ v (1 - k)
  have hz' : z ∈ fiveCycleD G v' := by rwa [fiveCycleD_reflect]
  have hc₀ : a₁ ∈ fiveCycleA G v' 0 := mem_fiveCycleA_reflect_of_eq (by decide) ha₁
  have hc₁ : a₀ ∈ fiveCycleA G v' 1 := mem_fiveCycleA_reflect_of_eq (by decide) ha₀
  have hc₃ : a₃ ∈ fiveCycleA G v' 3 := mem_fiveCycleA_reflect_of_eq (by decide) ha₃
  have hNz' : G.neighborSet z = {a₁, a₀, a₃} := by
    rw [hNz]; ext x; simp [or_left_comm]
  obtain ⟨b₄, hb₄, hNa₁⟩ := fiveCycleD_hub_left_nbr hc34 hfree hdeg
    (fiveCycle_reflect_inj hv_inj 1) (fiveCycle_reflect_adj hv_adj 1) hz' hc₀ hc₁ hc₃ hNz'
  have hb₄_orig : b₄ ∈ fiveCycleA G v 4 := by
    change b₄ ∈ fiveCycleA G (fun k ↦ v (1 - k)) 2 at hb₄
    rwa [fiveCycleA_reflect] at hb₄
  exact ⟨b₄, hb₄_orig, hNa₁⟩

private lemma fiveCycleD_hub_isolated_uniq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {z a₀ a₁ a₃ z' : V} (hz : z ∈ fiveCycleD G v)
    (ha₀ : a₀ ∈ fiveCycleA G v 0) (ha₁ : a₁ ∈ fiveCycleA G v 1)
    (ha₃ : a₃ ∈ fiveCycleA G v 3) (hNz : G.neighborSet z = {a₀, a₁, a₃})
    (hz' : z' ∈ fiveCycleD G v) (ha₃z' : G.Adj a₃ z') : z' = z := by
  by_contra hzz'_ne
  have hza₀ : G.Adj z a₀ := by rw [← mem_neighborSet, hNz]; simp
  have hza₁ : G.Adj z a₁ := by rw [← mem_neighborSet, hNz]; simp
  have hza₃ : G.Adj z a₃ := by rw [← mem_neighborSet, hNz]; simp
  obtain ⟨b₂, hb₂, hNa₀⟩ := fiveCycleD_hub_left_nbr hc34 hfree hdeg hv_inj hv_adj
    hz ha₀ ha₁ ha₃ hNz
  obtain ⟨b₄, hb₄, hNa₁⟩ := fiveCycleD_hub_right_nbr hc34 hfree hdeg hv_inj hv_adj
    hz ha₀ ha₁ ha₃ hNz
  have ha₀b₂ : G.Adj a₀ b₂ := by rw [← mem_neighborSet, hNa₀]; simp
  have ha₁b₄ : G.Adj a₁ b₄ := by rw [← mem_neighborSet, hNa₁]; simp
  obtain ⟨k, c₀, c₁, c₃, hc₀, hc₁, hc₃, hNz'⟩ :=
    fiveCycleD_hub_pattern hconn hc34 hfree hdeg hv_inj hv_adj hz'
  have ha₃_mem : a₃ ∈ ({c₀, c₁, c₃} : Set V) := hNz' ▸ ha₃z'.symm
  have hk_cases : k = 3 ∨ k = 2 ∨ k = 0 := by
    rcases ha₃_mem with rfl | rfl | rfl
    · exact Or.inl (fiveCycleA_disj hc34 hv_inj hv_adj hc₀ ha₃)
    · have h := fiveCycleA_disj hc34 hv_inj hv_adj hc₁ ha₃
      exact Or.inr (Or.inl ((by decide : ∀ m : Fin 5, m + 1 = 3 → m = 2) k h))
    · have h := fiveCycleA_disj hc34 hv_inj hv_adj hc₃ ha₃
      exact Or.inr (Or.inr ((by decide : ∀ m : Fin 5, m + 3 = 3 → m = 0) k h))
  have hkill_A1 : ∀ {u₇' : V}, u₇' ∈ fiveCycleA G v 1 → G.Adj z' u₇' →
      ¬ G.Adj z' b₄ → False := by
    intro u₇' hu₇' hz'u₇' hnz'b₄
    have hu₇'_ne : u₇' ≠ a₁ := fun h ↦ by
      have hm : z' ∈ ({v 1, z, b₄} : Set V) := hNa₁ ▸ (h ▸ hz'u₇'.symm)
      rcases hm with rfl | rfl | rfl
      · exact fiveCycleD_ne_v hz' 1 rfl
      · exact hzz'_ne rfl
      · exact fiveCycleD_ne_A hz' hb₄ rfl
    have hnb₄u₇' : ¬ G.Adj b₄ u₇' := fun hb₄u₇' ↦
      hu₇'_ne (fiveCycleA_inter_subsingleton hc34
        (not_mem_fiveCycleC_of_mem_fiveCycleA hb₄) 1 ⟨hb₄u₇', hu₇'⟩ ⟨ha₁b₄.symm, ha₁⟩)
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := v 0) (v₁ := v 4) (v₂ := b₄) (v₃ := a₁)
      (v₄ := z) (v₅ := a₃) (v₆ := z') (v₇ := u₇')
      ((hv_adj 0 4).mpr (Or.inr rfl)) (adj_of_mem_fiveCycleA hb₄)
      ha₁b₄.symm hza₁.symm hza₃ ha₃z' hz'u₇'
      (mem_fiveCycleA_nonC hb₄ 0).symm (mem_fiveCycleA_nonC ha₁ 4).symm
      (fiveCycleD_ne_A hz hb₄).symm
      (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj ha₁ (h ▸ ha₃); simp at this)
      (Ne.symm hzz'_ne)
      (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj ha₃ (h ▸ hu₇'); simp at this)
      (fun h ↦ fiveCycleD_not_adj_v hz 0 h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₃ (by decide) h.symm)
      (fun h ↦ hnz'b₄ h.symm)
      (fiveCycleA_indep hc34 ha₁ hu₇')
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₃ (by decide) h.symm)
      (fun h ↦ fiveCycleD_not_adj_v hz' 4 h.symm)
      hnb₄u₇'
      (fun h ↦ fiveCycleD_not_adj_v hz' 0 h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇' (by decide) h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇' (by decide) h.symm))
  rcases hk_cases with rfl | rfl | rfl
  · have hc₀_eq : c₀ = a₃ := fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz') 3
      ⟨by rw [hNz']; simp, hc₀⟩ ⟨ha₃z'.symm, ha₃⟩
    rw [hc₀_eq] at hNz'
    have hz'c₃ : G.Adj z' c₃ := by rw [← mem_neighborSet, hNz']; simp
    by_cases hzb₄ : G.Adj z' b₄
    · have hc₁_eq : c₁ = b₄ := fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz') 4
        ⟨by rw [hNz']; simp, hc₁⟩ ⟨hzb₄, hb₄⟩
      rw [hc₁_eq] at hNz'
      let v' : Fin 5 → V := fun m ↦ v (3 + m)
      have hz'_v' : z' ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
      obtain ⟨d, hd, hNc₁⟩ := fiveCycleD_hub_right_nbr hc34 hfree hdeg
        (fiveCycle_shift_inj hv_inj 3) (fiveCycle_shift_adj hv_adj 3) hz'_v'
        (mem_fiveCycleA_shift_of_eq (by decide) ha₃)
        (mem_fiveCycleA_shift_of_eq (by decide) hb₄)
        (mem_fiveCycleA_shift_of_eq (by decide) hc₃) hNz'
      have hd2 : d ∈ fiveCycleA G v 2 := by
        change d ∈ fiveCycleA G (fun m ↦ v (3 + m)) 4 at hd
        rwa [fiveCycleA_shift] at hd
      have ha₁_in : a₁ ∈ ({v' 1, z', d} : Set V) := hNc₁ ▸ ha₁b₄.symm
      rcases ha₁_in with h | h | h
      · exact mem_fiveCycleA_nonC ha₁ 4 h
      · exact fiveCycleD_ne_A hz' ha₁ h.symm
      · have := fiveCycleA_disj hc34 hv_inj hv_adj ha₁ (h ▸ hd2); simp at this
    · exact hkill_A1 hc₃ hz'c₃ hzb₄
  · have hc₁_eq : c₁ = a₃ := fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz') 3
      ⟨by rw [hNz']; simp, hc₁⟩ ⟨ha₃z'.symm, ha₃⟩
    rw [hc₁_eq] at hNz'
    have hz'c₃ : G.Adj z' c₃ := by rw [← mem_neighborSet, hNz']; simp
    by_cases hzb₂ : G.Adj z' b₂
    · have hc₀_eq : c₀ = b₂ := fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz') 2
        ⟨by rw [hNz']; simp, hc₀⟩ ⟨hzb₂, hb₂⟩
      rw [hc₀_eq] at hNz'
      let v' : Fin 5 → V := fun m ↦ v (2 + m)
      have hz'_v' : z' ∈ fiveCycleD G v' := by rwa [fiveCycleD_shift]
      obtain ⟨d, hd, hNc₀⟩ := fiveCycleD_hub_left_nbr hc34 hfree hdeg
        (fiveCycle_shift_inj hv_inj 2) (fiveCycle_shift_adj hv_adj 2) hz'_v'
        (mem_fiveCycleA_shift_of_eq (by decide) hb₂)
        (mem_fiveCycleA_shift_of_eq (by decide) ha₃)
        (mem_fiveCycleA_shift_of_eq (by decide) hc₃) hNz'
      have hd4 : d ∈ fiveCycleA G v 4 := by
        change d ∈ fiveCycleA G (fun m ↦ v (2 + m)) 2 at hd
        rwa [fiveCycleA_shift] at hd
      have ha₀_in : a₀ ∈ ({v' 0, z', d} : Set V) := hNc₀ ▸ ha₀b₂.symm
      rcases ha₀_in with h | h | h
      · exact mem_fiveCycleA_nonC ha₀ 2 h
      · exact fiveCycleD_ne_A hz' ha₀ h.symm
      · have := fiveCycleA_disj hc34 hv_inj hv_adj ha₀ (h ▸ hd4); simp at this
    · have hc₃_ne : c₃ ≠ a₀ := fun h ↦ by
        have hm : z' ∈ ({v 0, z, b₂} : Set V) := hNa₀ ▸ (h ▸ hz'c₃.symm)
        rcases hm with rfl | rfl | rfl
        · exact fiveCycleD_ne_v hz' 0 rfl
        · exact hzz'_ne rfl
        · exact fiveCycleD_ne_A hz' hb₂ rfl
      have hnb₂c₃ : ¬ G.Adj b₂ c₃ := fun hb₂c₃ ↦
        hc₃_ne (fiveCycleA_inter_subsingleton hc34
          (not_mem_fiveCycleC_of_mem_fiveCycleA hb₂) 0 ⟨hb₂c₃, hc₃⟩ ⟨ha₀b₂.symm, ha₀⟩)
      exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v 1) (v₁ := v 2) (v₂ := b₂) (v₃ := a₀)
        (v₄ := z) (v₅ := a₃) (v₆ := z') (v₇ := c₃)
        ((hv_adj 1 2).mpr (Or.inl rfl)) (adj_of_mem_fiveCycleA hb₂)
        ha₀b₂.symm hza₀.symm hza₃ ha₃z' hz'c₃
        (mem_fiveCycleA_nonC hb₂ 1).symm (mem_fiveCycleA_nonC ha₀ 2).symm
        (fiveCycleD_ne_A hz hb₂).symm
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj ha₀ (h ▸ ha₃); simp at this)
        (Ne.symm hzz'_ne)
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj ha₃ (h ▸ hc₃); simp at this)
        (fun h ↦ fiveCycleD_not_adj_v hz 1 h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₃ (by decide) h.symm)
        (fun h ↦ hzb₂ h.symm)
        (fiveCycleA_indep hc34 ha₀ hc₃)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj ha₃ (by decide) h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz' 2 h.symm)
        hnb₂c₃
        (fun h ↦ fiveCycleD_not_adj_v hz' 1 h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hc₃ (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hc₃ (by decide) h.symm))
  · have hz'c₁ : G.Adj z' c₁ := by rw [← mem_neighborSet, hNz']; simp
    have hnz'b₄ : ¬ G.Adj z' b₄ := by
      intro hzb₄
      have hm : b₄ ∈ ({c₀, c₁, c₃} : Set V) := hNz' ▸ hzb₄
      rcases hm with rfl | rfl | rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hb₄ hc₀; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hb₄ hc₁; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hb₄ hc₃; simp at this
    exact hkill_A1 hc₁ hz'c₁ hnz'b₄

private lemma nonempty_iso_heawoodContracted_of_oriented_hub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {z₁ u₅ u₆ u₇ u₉ : V} (hz₁ : z₁ ∈ fiveCycleD G v)
    (hu₅ : u₅ ∈ fiveCycleA G v 0) (hu₆ : u₆ ∈ fiveCycleA G v 0)
    (hu₇ : u₇ ∈ fiveCycleA G v 1) (hu₉ : u₉ ∈ fiveCycleA G v 3)
    (hNz₁ : G.neighborSet z₁ = {u₅, u₇, u₉}) (hu₉u₆ : G.Adj u₉ u₆) :
    Nonempty (G ≃g heawoodContracted) := by
  have hz₁u₅ : G.Adj z₁ u₅ := by rw [← mem_neighborSet, hNz₁]; simp
  have hz₁u₇ : G.Adj z₁ u₇ := by rw [← mem_neighborSet, hNz₁]; simp
  have hz₁u₉ : G.Adj z₁ u₉ := by rw [← mem_neighborSet, hNz₁]; simp
  have hu₅₆_ne : u₅ ≠ u₆ := fun h ↦ hc34.not_adj_of_adj_adj hz₁u₉ hu₉u₆ (h ▸ hz₁u₅)
  obtain ⟨u₈, hu₈, hNu₅⟩ := fiveCycleD_hub_left_nbr hc34 hfree hdeg hv_inj hv_adj
    hz₁ hu₅ hu₇ hu₉ hNz₁
  obtain ⟨u₁₀, hu₁₀, hNu₇⟩ := fiveCycleD_hub_right_nbr hc34 hfree hdeg hv_inj hv_adj
    hz₁ hu₅ hu₇ hu₉ hNz₁
  have hz₁_uniq_u₉ : ∀ z' ∈ fiveCycleD G v, G.Adj u₉ z' → z' = z₁ := fun z' hz' h ↦
    fiveCycleD_hub_isolated_uniq hconn hc34 hfree hdeg hv_inj hv_adj hz₁ hu₅ hu₇ hu₉ hNz₁ hz' h
  have hu₅u₈ : G.Adj u₅ u₈ := by rw [← mem_neighborSet, hNu₅]; simp
  have hu₇u₁₀ : G.Adj u₇ u₁₀ := by rw [← mem_neighborSet, hNu₇]; simp
  have hnu₆u₈ : ¬ G.Adj u₆ u₈ := fun h ↦
    hu₅₆_ne.symm (fiveCycleA_inter_subsingleton hc34
      (not_mem_fiveCycleC_of_mem_fiveCycleA hu₈) 0 ⟨h.symm, hu₆⟩ ⟨hu₅u₈.symm, hu₅⟩)
  have hnu₉u₇ : ¬ G.Adj u₉ u₇ := hc34.not_adj_of_adj_adj hz₁u₉.symm hz₁u₇
  have hn_u₈_A4 : ∀ {x₄ : V}, x₄ ∈ fiveCycleA G v 4 → ¬ G.Adj u₈ x₄ := by
    intro x₄ hx₄ hu₈x₄
    by_cases hx₄_eq : x₄ = u₁₀
    · rw [hx₄_eq] at hu₈x₄
      exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v 0) (v₁ := u₆) (v₂ := u₉) (v₃ := v 3)
        (v₄ := v 2) (v₅ := u₈) (v₆ := u₁₀) (v₇ := u₇)
        (adj_of_mem_fiveCycleA hu₆) hu₉u₆.symm (adj_of_mem_fiveCycleA hu₉).symm
        ((hv_adj 3 2).mpr (Or.inr rfl)) (adj_of_mem_fiveCycleA hu₈) hu₈x₄ hu₇u₁₀.symm
        (mem_fiveCycleA_nonC hu₉ 0).symm (mem_fiveCycleA_nonC hu₆ 3)
        (mem_fiveCycleA_nonC hu₉ 2) (mem_fiveCycleA_nonC hu₈ 3).symm
        (mem_fiveCycleA_nonC hu₁₀ 2).symm
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₈ (h ▸ hu₇); simp at this)
        ((hv_adj 0 2).not.mpr (by decide)) hnu₆u₈
        (fiveCycleA_not_adj_succ hc34 hv_adj hu₉ hu₁₀)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₈ (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hu₁₀ hu₆ h.symm) hnu₉u₇
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₁₀ (by decide) h.symm)
        (fiveCycleA_not_adj_succ hc34 hv_adj hu₆ hu₇)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide) h.symm))
    · have hnu₇x₄ : ¬ G.Adj u₇ x₄ := by
        intro h
        rcases (hNu₇ ▸ h : x₄ ∈ ({v 1, z₁, u₁₀} : Set V)) with rfl | rfl | rfl
        · exact mem_fiveCycleA_nonC hx₄ 1 rfl
        · exact fiveCycleD_ne_A hz₁ hx₄ rfl
        · exact hx₄_eq rfl
      exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v 1) (v₁ := u₇) (v₂ := z₁) (v₃ := u₅)
        (v₄ := u₈) (v₅ := x₄) (v₆ := v 4) (v₇ := v 3)
        (adj_of_mem_fiveCycleA hu₇) hz₁u₇.symm hz₁u₅ hu₅u₈ hu₈x₄
        (adj_of_mem_fiveCycleA hx₄).symm ((hv_adj 4 3).mpr (Or.inr rfl))
        (fiveCycleD_ne_v hz₁ 1).symm
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₇ (h ▸ hu₅); simp at this)
        (fiveCycleD_ne_A hz₁ hu₈)
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₅ (h ▸ hx₄); simp at this)
        (mem_fiveCycleA_nonC hu₈ 4) (mem_fiveCycleA_nonC hx₄ 3)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₈ (by decide) h.symm)
        hnu₇x₄ (fiveCycleD_not_adj_v hz₁ 4)
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₅ (by decide))
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₄ (by decide) h.symm)
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide))
        (fiveCycleD_not_adj_v hz₁ 3) ((hv_adj 1 4).not.mpr (by decide))
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide))
        ((hv_adj 1 3).not.mpr (by decide)))
  obtain ⟨z₂, hu₈z₂, hz₂_ne_2, hz₂_ne_5⟩ :=
    exists_adj_ne_ne_of_three_le_minDegree hdeg u₈ (v 2) u₅
  have hz₂ : z₂ ∈ fiveCycleD G v := by
    rcases fiveCycle_mem_U_or_D hc34 hv_inj hv_adj hu₈ hu₈z₂ hz₂_ne_2 with ⟨j, hzj⟩ | hzD
    · rcases fiveCycleA_adj_offset hc34 hv_adj hu₈ hzj hu₈z₂ with rfl | rfl
      · exact False.elim (hn_u₈_A4 hzj hu₈z₂)
      · exact False.elim (hz₂_ne_5 (fiveCycleA_inter_subsingleton hc34
          (not_mem_fiveCycleC_of_mem_fiveCycleA hu₈) 0
          ⟨hu₈z₂, hzj⟩ ⟨hu₅u₈.symm, hu₅⟩))
    · exact hzD
  have hz₁₂_ne : z₁ ≠ z₂ := fun h ↦ by
    rcases (hNz₁ ▸ (h ▸ hu₈z₂.symm) : u₈ ∈ ({u₅, u₇, u₉} : Set V)) with rfl | rfl | rfl
    · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₈ hu₅; simp at this
    · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₈ hu₇; simp at this
    · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₈ hu₉; simp at this
  have hnu₉z₂ : ¬ G.Adj u₉ z₂ := fun h ↦ hz₁₂_ne.symm (hz₁_uniq_u₉ z₂ hz₂ h)
  have hno_z₂_A4_if_not_u₆ : ∀ {w₄ : V}, w₄ ∈ fiveCycleA G v 4 →
      G.Adj z₂ w₄ → ¬ G.Adj z₂ u₆ → False := fun {w₄} hw₄ hz₂w₄ hnz₂u₆ ↦
    hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := v 0) (v₁ := u₆) (v₂ := u₉) (v₃ := v 3)
      (v₄ := v 2) (v₅ := u₈) (v₆ := z₂) (v₇ := w₄)
      (adj_of_mem_fiveCycleA hu₆) hu₉u₆.symm (adj_of_mem_fiveCycleA hu₉).symm
      ((hv_adj 3 2).mpr (Or.inr rfl)) (adj_of_mem_fiveCycleA hu₈) hu₈z₂ hz₂w₄
      (mem_fiveCycleA_nonC hu₉ 0).symm (mem_fiveCycleA_nonC hu₆ 3)
      (mem_fiveCycleA_nonC hu₉ 2) (mem_fiveCycleA_nonC hu₈ 3).symm
      (fiveCycleD_ne_v hz₂ 2).symm
      (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₈ (h ▸ hw₄); simp at this)
      ((hv_adj 0 2).not.mpr (by decide)) hnu₆u₈ hnu₉z₂
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hw₄ (by decide) h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₈ (by decide) h.symm)
      (fun h ↦ hnz₂u₆ h.symm)
      (fiveCycleA_not_adj_succ hc34 hv_adj hu₉ hw₄)
      (fun h ↦ fiveCycleD_not_adj_v hz₂ 0 h.symm)
      (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hw₄ hu₆ h.symm)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hw₄ (by decide) h.symm))
  obtain ⟨k, w₀, w₁, w₃, hw₀, hw₁, hw₃, hNz₂_raw⟩ :=
    fiveCycleD_hub_pattern hconn hc34 hfree hdeg hv_inj hv_adj hz₂
  have hu₈_in : u₈ ∈ ({w₀, w₁, w₃} : Set V) := hNz₂_raw ▸ hu₈z₂.symm
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 4 := by
    rcases hu₈_in with rfl | rfl | rfl
    · exact Or.inr (Or.inl (fiveCycleA_disj hc34 hv_inj hv_adj hw₀ hu₈))
    · have h := fiveCycleA_disj hc34 hv_inj hv_adj hw₁ hu₈
      exact Or.inl ((by decide : ∀ m : Fin 5, m + 1 = 2 → m = 1) k h)
    · have h := fiveCycleA_disj hc34 hv_inj hv_adj hw₃ hu₈
      exact Or.inr (Or.inr ((by decide : ∀ m : Fin 5, m + 3 = 2 → m = 4) k h))
  have hNz₂ : G.neighborSet z₂ = {u₁₀, u₆, u₈} := by
    rcases hk_cases with rfl | rfl | rfl
    · have hz₂w₃ : G.Adj z₂ w₃ := by rw [← mem_neighborSet, hNz₂_raw]; simp
      have hnz₂u₆ : ¬ G.Adj z₂ u₆ := by
        intro h
        rcases (hNz₂_raw ▸ h : u₆ ∈ ({w₀, w₁, w₃} : Set V)) with rfl | rfl | rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₆ hw₀; simp at this
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₆ hw₁; simp at this
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₆ hw₃; simp at this
      exact False.elim (hno_z₂_A4_if_not_u₆ hw₃ hz₂w₃ hnz₂u₆)
    · have hz₂w₁ : G.Adj z₂ w₁ := by rw [← mem_neighborSet, hNz₂_raw]; simp
      have hw₁_ne : u₉ ≠ w₁ := fun h ↦ hnu₉z₂ (h ▸ hz₂w₁.symm)
      have hnu₇w₁ : ¬ G.Adj u₇ w₁ := by
        intro h
        rcases (hNu₇ ▸ h : w₁ ∈ ({v 1, z₁, u₁₀} : Set V)) with rfl | rfl | rfl
        · exact mem_fiveCycleA_nonC hw₁ 1 rfl
        · exact fiveCycleD_ne_A hz₁ hw₁ rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hw₁ hu₁₀; simp at this
      have hnu₇z₂ : ¬ G.Adj u₇ z₂ := by
        intro h
        rcases (hNu₇ ▸ h : z₂ ∈ ({v 1, z₁, u₁₀} : Set V)) with rfl | rfl | rfl
        · exact fiveCycleD_ne_v hz₂ 1 rfl
        · exact hz₁₂_ne.symm rfl
        · exact fiveCycleD_ne_A hz₂ hu₁₀ rfl
      exact False.elim (hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v 0) (v₁ := v 1) (v₂ := u₇) (v₃ := z₁)
        (v₄ := u₉) (v₅ := v 3) (v₆ := w₁) (v₇ := z₂)
        ((hv_adj 0 1).mpr (Or.inl rfl)) (adj_of_mem_fiveCycleA hu₇)
        hz₁u₇.symm hz₁u₉ (adj_of_mem_fiveCycleA hu₉).symm
        (adj_of_mem_fiveCycleA hw₁) hz₂w₁.symm
        (mem_fiveCycleA_nonC hu₇ 0).symm (fiveCycleD_ne_v hz₁ 1).symm
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₇ (h ▸ hu₉); simp at this)
        (fiveCycleD_ne_v hz₁ 3) hw₁_ne (fiveCycleD_ne_v hz₂ 3).symm
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₉ (by decide) h.symm)
        ((hv_adj 1 3).not.mpr (by decide)) hnu₇w₁
        (fiveCycleD_indep hconn hc34 hfree hdeg hv_inj hv_adj hz₁ hz₂)
        ((hv_adj 0 3).not.mpr (by decide))
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hw₁ (by decide) h.symm)
        hnu₇z₂
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hw₁ (by decide) h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂ 1 h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂ 0 h.symm)))
    · have hw₃_eq : w₃ = u₈ := fiveCycleA_inter_subsingleton hc34 (fiveCycleD_not_C hz₂) 2
        ⟨by rw [hNz₂_raw]; simp, hw₃⟩ ⟨hu₈z₂.symm, hu₈⟩
      rw [hw₃_eq] at hNz₂_raw
      have hz₂w₀ : G.Adj z₂ w₀ := by rw [← mem_neighborSet, hNz₂_raw]; simp
      have hz₂w₁ : G.Adj z₂ w₁ := by rw [← mem_neighborSet, hNz₂_raw]; simp
      have hw₁_eq : w₁ = u₆ := by
        by_contra hne
        have hnz₂u₆ : ¬ G.Adj z₂ u₆ := by
          intro h
          rcases (hNz₂_raw ▸ h : u₆ ∈ ({w₀, w₁, u₈} : Set V)) with rfl | rfl | rfl
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₆ hw₀; simp at this
          · exact hne rfl
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₆ hu₈; simp at this
        exact hno_z₂_A4_if_not_u₆ hw₀ hz₂w₀ hnz₂u₆
      rw [hw₁_eq] at hNz₂_raw hz₂w₁
      have hw₀_eq : w₀ = u₁₀ := by
        by_contra hne
        have hnz₂u₁₀ : ¬ G.Adj z₂ u₁₀ := by
          intro h
          rcases (hNz₂_raw ▸ h : u₁₀ ∈ ({w₀, u₆, u₈} : Set V)) with rfl | rfl | rfl
          · exact hne rfl
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₁₀ hu₆; simp at this
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₁₀ hu₈; simp at this
        have hnu₇z₂ : ¬ G.Adj u₇ z₂ := by
          intro h
          rcases (hNz₂_raw ▸ h.symm : u₇ ∈ ({w₀, u₆, u₈} : Set V)) with rfl | rfl | rfl
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₇ hw₀; simp at this
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₇ hu₆; simp at this
          · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₇ hu₈; simp at this
        exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
          (v₀ := v 1) (v₁ := u₇) (v₂ := u₁₀) (v₃ := v 4)
          (v₄ := v 3) (v₅ := u₉) (v₆ := u₆) (v₇ := z₂)
          (adj_of_mem_fiveCycleA hu₇) hu₇u₁₀ (adj_of_mem_fiveCycleA hu₁₀).symm
          ((hv_adj 4 3).mpr (Or.inr rfl)) (adj_of_mem_fiveCycleA hu₉) hu₉u₆ hz₂w₁.symm
          (mem_fiveCycleA_nonC hu₁₀ 1).symm (mem_fiveCycleA_nonC hu₇ 4)
          (mem_fiveCycleA_nonC hu₁₀ 3) (mem_fiveCycleA_nonC hu₉ 4).symm
          (mem_fiveCycleA_nonC hu₆ 3).symm (fiveCycleD_ne_A hz₂ hu₉).symm
          ((hv_adj 1 3).not.mpr (by decide)) (fun h ↦ hnu₉u₇ h.symm)
          (fiveCycleA_not_adj_succ hc34 hv_adj hu₁₀ hu₆)
          (fun h ↦ fiveCycleD_not_adj_v hz₂ 4 h.symm)
          (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₉ (by decide) h.symm)
          (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hu₆ hu₇ h.symm)
          (fun h ↦ hnz₂u₁₀ h.symm)
          (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₆ (by decide) h.symm)
          hnu₇z₂
          (fun h ↦ fiveCycleD_not_adj_v hz₂ 1 h.symm))
      rw [hw₀_eq] at hNz₂_raw
      exact hNz₂_raw
  have hz₂u₁₀ : G.Adj z₂ u₁₀ := by rw [← mem_neighborSet, hNz₂]; simp
  have hz₂u₆ : G.Adj z₂ u₆ := by rw [← mem_neighborSet, hNz₂]; simp
  have hz₂u₈ : G.Adj z₂ u₈ := by rw [← mem_neighborSet, hNz₂]; simp
  let v₄ : Fin 5 → V := fun m ↦ v (4 + m)
  have hz₂_v₄ : z₂ ∈ fiveCycleD G v₄ := by rwa [fiveCycleD_shift]
  obtain ⟨b₁, _, hNu₁₀_raw⟩ := fiveCycleD_hub_left_nbr hc34 hfree hdeg
    (fiveCycle_shift_inj hv_inj 4) (fiveCycle_shift_adj hv_adj 4) hz₂_v₄
    (mem_fiveCycleA_shift_of_eq (by decide) hu₁₀)
    (mem_fiveCycleA_shift_of_eq (by decide) hu₆)
    (mem_fiveCycleA_shift_of_eq (by decide) hu₈) hNz₂
  obtain ⟨b₃, _, hNu₆_raw⟩ := fiveCycleD_hub_right_nbr hc34 hfree hdeg
    (fiveCycle_shift_inj hv_inj 4) (fiveCycle_shift_adj hv_adj 4) hz₂_v₄
    (mem_fiveCycleA_shift_of_eq (by decide) hu₁₀)
    (mem_fiveCycleA_shift_of_eq (by decide) hu₆)
    (mem_fiveCycleA_shift_of_eq (by decide) hu₈) hNz₂
  have hz₂_uniq_u₈ : ∀ z' ∈ fiveCycleD G v, G.Adj u₈ z' → z' = z₂ := fun z' hz' h ↦
    fiveCycleD_hub_isolated_uniq hconn hc34 hfree hdeg
      (fiveCycle_shift_inj hv_inj 4) (fiveCycle_shift_adj hv_adj 4) hz₂_v₄
      (mem_fiveCycleA_shift_of_eq (by decide) hu₁₀)
      (mem_fiveCycleA_shift_of_eq (by decide) hu₆)
      (mem_fiveCycleA_shift_of_eq (by decide) hu₈) hNz₂
      (by rwa [fiveCycleD_shift]) h
  have hb₁_eq : b₁ = u₇ := by
    rcases (hNu₁₀_raw ▸ hu₇u₁₀.symm : u₇ ∈ ({v 4, z₂, b₁} : Set V)) with h | h | h
    · exact False.elim (mem_fiveCycleA_nonC hu₇ 4 h)
    · exact False.elim (fiveCycleD_ne_A hz₂ hu₇ h.symm)
    · exact h.symm
  rw [hb₁_eq] at hNu₁₀_raw
  have hb₃_eq : b₃ = u₉ := by
    rcases (hNu₆_raw ▸ hu₉u₆.symm : u₉ ∈ ({v 0, z₂, b₃} : Set V)) with h | h | h
    · exact False.elim (mem_fiveCycleA_nonC hu₉ 0 h)
    · exact False.elim (fiveCycleD_ne_A hz₂ hu₉ h.symm)
    · exact h.symm
  rw [hb₃_eq] at hNu₆_raw
  have hNu₁₀ : G.neighborSet u₁₀ = {v 4, u₇, z₂} := by
    change G.neighborSet u₁₀ = {v 4, z₂, u₇} at hNu₁₀_raw
    rw [hNu₁₀_raw]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hNu₆ : G.neighborSet u₆ = {v 0, u₉, z₂} := by
    change G.neighborSet u₆ = {v 0, z₂, u₉} at hNu₆_raw
    rw [hNu₆_raw]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hNu₈ : G.neighborSet u₈ = {v 2, u₅, z₂} := by
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hw2 : w = v 2
      · exact Or.inl hw2
      rcases fiveCycle_mem_U_or_D hc34 hv_inj hv_adj hu₈ hw hw2 with ⟨j, hwj⟩ | hwD
      · rcases fiveCycleA_adj_offset hc34 hv_adj hu₈ hwj hw with rfl | rfl
        · exact False.elim (hn_u₈_A4 hwj hw)
        · exact Or.inr (Or.inl (fiveCycleA_inter_subsingleton hc34
            (not_mem_fiveCycleC_of_mem_fiveCycleA hu₈) 0
            ⟨hw, hwj⟩ ⟨hu₅u₈.symm, hu₅⟩))
      · exact Or.inr (Or.inr (hz₂_uniq_u₈ w hwD hw))
    · rcases hw with rfl | rfl | rfl
      · exact (adj_of_mem_fiveCycleA hu₈).symm
      · exact hu₅u₈.symm
      · exact hz₂u₈.symm
  have hA1 : ∀ {x₁ : V}, x₁ ∈ fiveCycleA G v 1 → x₁ = u₇ := by
    intro x₁ hx₁
    by_contra hx₁_ne
    have hnu₁₀x₁ : ¬ G.Adj u₁₀ x₁ := by
      intro h
      rcases (hNu₁₀ ▸ h : x₁ ∈ ({v 4, u₇, z₂} : Set V)) with rfl | rfl | rfl
      · exact mem_fiveCycleA_nonC hx₁ 4 rfl
      · exact hx₁_ne rfl
      · exact fiveCycleD_ne_A hz₂ hx₁ rfl
    have hnz₂x₁ : ¬ G.Adj z₂ x₁ := by
      intro h
      rcases (hNz₂ ▸ h : x₁ ∈ ({u₁₀, u₆, u₈} : Set V)) with rfl | rfl | rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₁ hu₁₀; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₁ hu₆; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₁ hu₈; simp at this
    by_cases hu₉x₁ : G.Adj u₉ x₁
    · exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v 1) (v₁ := x₁) (v₂ := u₉) (v₃ := v 3)
        (v₄ := v 4) (v₅ := u₁₀) (v₆ := z₂) (v₇ := u₈)
        (adj_of_mem_fiveCycleA hx₁) hu₉x₁.symm (adj_of_mem_fiveCycleA hu₉).symm
        ((hv_adj 3 4).mpr (Or.inl rfl)) (adj_of_mem_fiveCycleA hu₁₀) hz₂u₁₀.symm hz₂u₈
        (mem_fiveCycleA_nonC hu₉ 1).symm (mem_fiveCycleA_nonC hx₁ 3)
        (mem_fiveCycleA_nonC hu₉ 4) (mem_fiveCycleA_nonC hu₁₀ 3).symm
        (fiveCycleD_ne_v hz₂ 4).symm
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₁₀ (h ▸ hu₈); simp at this)
        ((hv_adj 1 4).not.mpr (by decide)) (fun h ↦ hnu₁₀x₁ h.symm)
        hnu₉z₂
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₈ (by decide) h.symm)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₁₀ (by decide) h.symm)
        (fun h ↦ hnz₂x₁ h.symm)
        (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hu₈ hu₉ h.symm)
        (fun h ↦ fiveCycleD_not_adj_v hz₂ 1 h.symm)
        (fiveCycleA_not_adj_succ hc34 hv_adj hx₁ hu₈)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₈ (by decide) h.symm))
    · exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
        (v₀ := v 3) (v₁ := u₉) (v₂ := u₆) (v₃ := z₂)
        (v₄ := u₁₀) (v₅ := u₇) (v₆ := v 1) (v₇ := x₁)
        (adj_of_mem_fiveCycleA hu₉) hu₉u₆ hz₂u₆.symm hz₂u₁₀ hu₇u₁₀.symm
        (adj_of_mem_fiveCycleA hu₇).symm (adj_of_mem_fiveCycleA hx₁)
        (mem_fiveCycleA_nonC hu₆ 3).symm (fiveCycleD_ne_A hz₂ hu₉).symm
        (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₆ (h ▸ hu₁₀); simp at this)
        (fiveCycleD_ne_A hz₂ hu₇) (mem_fiveCycleA_nonC hu₁₀ 1) (Ne.symm hx₁_ne)
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₁₀ (by decide) h.symm)
        hnu₉u₇ (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₆ (by decide)) hnz₂x₁
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide) h.symm)
        (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₉ (by decide))
        (fiveCycleA_not_adj_succ hc34 hv_adj hu₆ hx₁)
        ((hv_adj 3 1).not.mpr (by decide)) hu₉x₁
        (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₁ (by decide) h.symm))
  have hNu₉ : G.neighborSet u₉ = {v 3, z₁, u₆} := by
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hw3 : w = v 3
      · exact Or.inl hw3
      rcases fiveCycle_mem_U_or_D hc34 hv_inj hv_adj hu₉ hw hw3 with ⟨j, hwj⟩ | hwD
      · rcases fiveCycleA_adj_offset hc34 hv_adj hu₉ hwj hw with rfl | rfl
        · exact Or.inr (Or.inr (fiveCycleA_inter_subsingleton hc34
            (not_mem_fiveCycleC_of_mem_fiveCycleA hu₉) 0
            ⟨hw, hwj⟩ ⟨hu₉u₆, hu₆⟩))
        · exact False.elim (hnu₉u₇ (hA1 hwj ▸ hw))
      · exact Or.inr (Or.inl (hz₁_uniq_u₉ w hwD hw))
    · rcases hw with rfl | rfl | rfl
      · exact (adj_of_mem_fiveCycleA hu₉).symm
      · exact hz₁u₉.symm
      · exact hu₉u₆
  have hA2 : ∀ {x₂ : V}, x₂ ∈ fiveCycleA G v 2 → x₂ = u₈ := by
    intro x₂ hx₂
    by_contra hx₂_ne
    have hnu₁₀u₈ : ¬ G.Adj u₁₀ u₈ := by
      intro h
      rcases (hNu₁₀ ▸ h : u₈ ∈ ({v 4, u₇, z₂} : Set V)) with rfl | rfl | rfl
      · exact mem_fiveCycleA_nonC hu₈ 4 rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hu₈ hu₇; simp at this
      · exact fiveCycleD_ne_A hz₂ hu₈ rfl
    have hnz₁x₂ : ¬ G.Adj z₁ x₂ := by
      intro h
      rcases (hNz₁ ▸ h : x₂ ∈ ({u₅, u₇, u₉} : Set V)) with rfl | rfl | rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₂ hu₅; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₂ hu₇; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₂ hu₉; simp at this
    have hnu₁₀x₂ : ¬ G.Adj u₁₀ x₂ := by
      intro h
      rcases (hNu₁₀ ▸ h : x₂ ∈ ({v 4, u₇, z₂} : Set V)) with rfl | rfl | rfl
      · exact mem_fiveCycleA_nonC hx₂ 4 rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₂ hu₇; simp at this
      · exact fiveCycleD_ne_A hz₂ hx₂ rfl
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := v 4) (v₁ := u₁₀) (v₂ := u₇) (v₃ := z₁)
      (v₄ := u₅) (v₅ := u₈) (v₆ := v 2) (v₇ := x₂)
      (adj_of_mem_fiveCycleA hu₁₀) hu₇u₁₀.symm hz₁u₇.symm hz₁u₅ hu₅u₈
      (adj_of_mem_fiveCycleA hu₈).symm (adj_of_mem_fiveCycleA hx₂)
      (mem_fiveCycleA_nonC hu₇ 4).symm (fiveCycleD_ne_A hz₁ hu₁₀).symm
      (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₇ (h ▸ hu₅); simp at this)
      (fiveCycleD_ne_A hz₁ hu₈) (mem_fiveCycleA_nonC hu₅ 2) (Ne.symm hx₂_ne)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₅ (by decide) h.symm)
      hnu₁₀u₈ (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide)) hnz₁x₂
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₈ (by decide) h.symm)
      (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₁₀ (by decide))
      (fiveCycleA_not_adj_succ hc34 hv_adj hu₇ hx₂)
      ((hv_adj 4 2).not.mpr (by decide)) hnu₁₀x₂
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₂ (by decide) h.symm))
  have hA3 : ∀ {x₃ : V}, x₃ ∈ fiveCycleA G v 3 → x₃ = u₉ := by
    intro x₃ hx₃
    by_contra hx₃_ne
    have hnz₂x₃ : ¬ G.Adj z₂ x₃ := by
      intro h
      rcases (hNz₂ ▸ h : x₃ ∈ ({u₁₀, u₆, u₈} : Set V)) with rfl | rfl | rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ hu₁₀; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ hu₆; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ hu₈; simp at this
    have hnu₇x₃ : ¬ G.Adj u₇ x₃ := by
      intro h
      rcases (hNu₇ ▸ h : x₃ ∈ ({v 1, z₁, u₁₀} : Set V)) with rfl | rfl | rfl
      · exact mem_fiveCycleA_nonC hx₃ 1 rfl
      · exact fiveCycleD_ne_A hz₁ hx₃ rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₃ hu₁₀; simp at this
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := v 1) (v₁ := u₇) (v₂ := u₁₀) (v₃ := z₂)
      (v₄ := u₆) (v₅ := u₉) (v₆ := v 3) (v₇ := x₃)
      (adj_of_mem_fiveCycleA hu₇) hu₇u₁₀ hz₂u₁₀.symm hz₂u₆ hu₉u₆.symm
      (adj_of_mem_fiveCycleA hu₉).symm (adj_of_mem_fiveCycleA hx₃)
      (mem_fiveCycleA_nonC hu₁₀ 1).symm (fiveCycleD_ne_A hz₂ hu₇).symm
      (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₁₀ (h ▸ hu₆); simp at this)
      (fiveCycleD_ne_A hz₂ hu₉) (mem_fiveCycleA_nonC hu₆ 3) (Ne.symm hx₃_ne)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₆ (by decide) h.symm)
      (fun h ↦ hnu₉u₇ h.symm)
      (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₁₀ (by decide)) hnz₂x₃
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₉ (by decide) h.symm)
      (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide))
      (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hx₃ hu₁₀ h.symm)
      ((hv_adj 1 3).not.mpr (by decide)) hnu₇x₃
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₃ (by decide) h.symm))
  have hA4 : ∀ {x₄ : V}, x₄ ∈ fiveCycleA G v 4 → x₄ = u₁₀ := by
    intro x₄ hx₄
    by_contra hx₄_ne
    have hnz₁x₄ : ¬ G.Adj z₁ x₄ := by
      intro h
      rcases (hNz₁ ▸ h : x₄ ∈ ({u₅, u₇, u₉} : Set V)) with rfl | rfl | rfl
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₄ hu₅; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₄ hu₇; simp at this
      · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₄ hu₉; simp at this
    exact hfree (hc34.pathGraph_eight_isIndContained_of_chain
      (v₀ := v 2) (v₁ := u₈) (v₂ := u₅) (v₃ := z₁)
      (v₄ := u₇) (v₅ := u₁₀) (v₆ := v 4) (v₇ := x₄)
      (adj_of_mem_fiveCycleA hu₈) hu₅u₈.symm hz₁u₅.symm hz₁u₇ hu₇u₁₀
      (adj_of_mem_fiveCycleA hu₁₀).symm (adj_of_mem_fiveCycleA hx₄)
      (mem_fiveCycleA_nonC hu₅ 2).symm (fiveCycleD_ne_A hz₁ hu₈).symm
      (fun h ↦ by have := fiveCycleA_disj hc34 hv_inj hv_adj hu₅ (h ▸ hu₇); simp at this)
      (fiveCycleD_ne_A hz₁ hu₁₀) (mem_fiveCycleA_nonC hu₇ 4) (Ne.symm hx₄_ne)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₇ (by decide) h.symm)
      (hn_u₈_A4 hu₁₀) (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₅ (by decide)) hnz₁x₄
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₁₀ (by decide) h.symm)
      (fiveCycleA_not_adj_v hc34 hv_inj hv_adj hu₈ (by decide))
      (fun h ↦ fiveCycleA_not_adj_succ hc34 hv_adj hx₄ hu₅ h.symm)
      ((hv_adj 2 4).not.mpr (by decide)) (hn_u₈_A4 hx₄)
      (fun h ↦ fiveCycleA_not_adj_v hc34 hv_inj hv_adj hx₄ (by decide) h.symm))
  have hA0 : ∀ {x₀ : V}, x₀ ∈ fiveCycleA G v 0 → x₀ = u₅ ∨ x₀ = u₆ := by
    intro x₀ hx₀
    by_contra hnot
    push Not at hnot
    obtain ⟨hx₀₅, hx₀₆⟩ := hnot
    obtain ⟨w, hx₀w, hw0⟩ :=
      exists_adj_ne_of_two_le_minDegree (Nat.le_of_succ_le hdeg) x₀ (v 0)
    rcases fiveCycle_mem_U_or_D hc34 hv_inj hv_adj hx₀ hx₀w hw0 with ⟨j, hwj⟩ | hwD
    · rcases fiveCycleA_adj_offset hc34 hv_adj hx₀ hwj hx₀w with rfl | rfl
      · rcases (hNu₈ ▸ (hA2 hwj ▸ hx₀w.symm) : x₀ ∈ ({v 2, u₅, z₂} : Set V)) with
          rfl | rfl | rfl
        · exact mem_fiveCycleA_nonC hx₀ 2 rfl
        · exact hx₀₅ rfl
        · exact fiveCycleD_ne_A hz₂ hx₀ rfl
      · rcases (hNu₉ ▸ (hA3 hwj ▸ hx₀w.symm) : x₀ ∈ ({v 3, z₁, u₆} : Set V)) with
          rfl | rfl | rfl
        · exact mem_fiveCycleA_nonC hx₀ 3 rfl
        · exact fiveCycleD_ne_A hz₁ hx₀ rfl
        · exact hx₀₆ rfl
    · obtain ⟨m, _, c₁, c₃, _, hc₁, hc₃, hNw⟩ :=
        fiveCycleD_hub_pattern hconn hc34 hfree hdeg hv_inj hv_adj hwD
      have hwc₁ : G.Adj w c₁ := by rw [← mem_neighborSet, hNw]; simp
      have hwc₃ : G.Adj w c₃ := by rw [← mem_neighborSet, hNw]; simp
      fin_cases m
      · have hw_eq : w = z₁ := by
          rcases (hNu₇ ▸ (hA1 hc₁ ▸ hwc₁.symm) : w ∈ ({v 1, z₁, u₁₀} : Set V)) with
            rfl | rfl | rfl
          · exact False.elim (fiveCycleD_ne_v hwD 1 rfl)
          · rfl
          · exact False.elim (fiveCycleD_ne_A hwD hu₁₀ rfl)
        rcases (hNz₁ ▸ (hw_eq ▸ hx₀w.symm) : x₀ ∈ ({u₅, u₇, u₉} : Set V)) with rfl | rfl | rfl
        · exact hx₀₅ rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₇; simp at this
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₉; simp at this
      · have hw_eq : w = z₂ := by
          rcases (hNu₈ ▸ (hA2 hc₁ ▸ hwc₁.symm) : w ∈ ({v 2, u₅, z₂} : Set V)) with
            rfl | rfl | rfl
          · exact False.elim (fiveCycleD_ne_v hwD 2 rfl)
          · exact False.elim (fiveCycleD_ne_A hwD hu₅ rfl)
          · rfl
        rcases (hNz₂ ▸ (hw_eq ▸ hx₀w.symm) : x₀ ∈ ({u₁₀, u₆, u₈} : Set V)) with rfl | rfl | rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₁₀; simp at this
        · exact hx₀₆ rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₈; simp at this
      · have hw_eq : w = z₁ := by
          rcases (hNu₉ ▸ (hA3 hc₁ ▸ hwc₁.symm) : w ∈ ({v 3, z₁, u₆} : Set V)) with
            rfl | rfl | rfl
          · exact False.elim (fiveCycleD_ne_v hwD 3 rfl)
          · rfl
          · exact False.elim (fiveCycleD_ne_A hwD hu₆ rfl)
        rcases (hNz₁ ▸ (hw_eq ▸ hx₀w.symm) : x₀ ∈ ({u₅, u₇, u₉} : Set V)) with rfl | rfl | rfl
        · exact hx₀₅ rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₇; simp at this
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₉; simp at this
      · have hw_eq : w = z₂ := by
          rcases (hNu₁₀ ▸ (hA4 hc₁ ▸ hwc₁.symm) : w ∈ ({v 4, u₇, z₂} : Set V)) with
            rfl | rfl | rfl
          · exact False.elim (fiveCycleD_ne_v hwD 4 rfl)
          · exact False.elim (fiveCycleD_ne_A hwD hu₇ rfl)
          · rfl
        rcases (hNz₂ ▸ (hw_eq ▸ hx₀w.symm) : x₀ ∈ ({u₁₀, u₆, u₈} : Set V)) with rfl | rfl | rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₁₀; simp at this
        · exact hx₀₆ rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₈; simp at this
      · have hw_eq : w = z₂ := by
          rcases (hNu₈ ▸ (hA2 hc₃ ▸ hwc₃.symm) : w ∈ ({v 2, u₅, z₂} : Set V)) with
            rfl | rfl | rfl
          · exact False.elim (fiveCycleD_ne_v hwD 2 rfl)
          · exact False.elim (fiveCycleD_ne_A hwD hu₅ rfl)
          · rfl
        rcases (hNz₂ ▸ (hw_eq ▸ hx₀w.symm) : x₀ ∈ ({u₁₀, u₆, u₈} : Set V)) with rfl | rfl | rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₁₀; simp at this
        · exact hx₀₆ rfl
        · have := fiveCycleA_disj hc34 hv_inj hv_adj hx₀ hu₈; simp at this
  let u : Fin 13 → V := ![v 0, v 1, v 2, v 3, v 4, u₅, u₆, u₇, u₈, u₉, u₁₀, z₁, z₂]
  have hu_C : ∀ k : Fin 13, u k ∈ fiveCycleC v ↔ k.1 < 5 := by
    intro k; fin_cases k <;> dsimp [u]
    · exact ⟨fun _ ↦ by decide, fun _ ↦ mem_fiveCycleC.mpr ⟨0, rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ mem_fiveCycleC.mpr ⟨1, rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ mem_fiveCycleC.mpr ⟨2, rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ mem_fiveCycleC.mpr ⟨3, rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ mem_fiveCycleC.mpr ⟨4, rfl⟩⟩
    · exact ⟨fun h ↦ (not_mem_fiveCycleC_of_mem_fiveCycleA hu₅ h).elim,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (not_mem_fiveCycleC_of_mem_fiveCycleA hu₆ h).elim,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (not_mem_fiveCycleC_of_mem_fiveCycleA hu₇ h).elim,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (not_mem_fiveCycleC_of_mem_fiveCycleA hu₈ h).elim,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (not_mem_fiveCycleC_of_mem_fiveCycleA hu₉ h).elim,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (not_mem_fiveCycleC_of_mem_fiveCycleA hu₁₀ h).elim,
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_C hz₁ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_C hz₂ h).elim, fun h ↦ absurd h (by decide)⟩
  have hu_D : ∀ k : Fin 13, u k ∈ fiveCycleD G v ↔ 11 ≤ k.1 := by
    intro k; fin_cases k <;> dsimp [u]
    · exact ⟨fun h ↦ (fiveCycleD_ne_v h 0 rfl).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_ne_v h 1 rfl).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_ne_v h 2 rfl).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_ne_v h 3 rfl).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_ne_v h 4 rfl).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_A h 0 hu₅).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_A h 0 hu₆).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_A h 1 hu₇).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_A h 2 hu₈).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_A h 3 hu₉).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (fiveCycleD_not_A h 4 hu₁₀).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hz₁⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hz₂⟩
  have hu_inj : Function.Injective u := by
    intro a b hab
    by_cases haC : a.1 < 5
    · have hbC : b.1 < 5 := (hu_C b).mp (hab ▸ (hu_C a).mpr haC)
      have huv : ∀ k : Fin 13, (hk : k.1 < 5) → u k = v ⟨k.1, hk⟩ := by
        intro k; fin_cases k <;> intro hk <;> first | rfl | exact absurd hk (by decide)
      have heq := hv_inj ((huv a haC).symm.trans (hab.trans (huv b hbC)))
      exact Fin.ext (Fin.mk.inj heq)
    by_cases haD : 11 ≤ a.1
    · have hbD : 11 ≤ b.1 := (hu_D b).mp (hab ▸ (hu_D a).mpr haD)
      have hab_D : ∀ x y : Fin 13, 11 ≤ x.1 → 11 ≤ y.1 →
          x = y ∨ x = 11 ∧ y = 12 ∨ x = 12 ∧ y = 11 := by decide
      rcases hab_D a b haD hbD with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hz₁₂_ne hab)
      · exact False.elim (hz₁₂_ne hab.symm)
    · have hbC : ¬ b.1 < 5 := fun h ↦ haC ((hu_C a).mp (hab.symm ▸ (hu_C b).mpr h))
      have hbD : ¬ 11 ≤ b.1 := fun h ↦ haD ((hu_D a).mp (hab.symm ▸ (hu_D b).mpr h))
      let midLayer : Fin 13 → Fin 5 := ![0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0]
      have hmid : ∀ k : Fin 13, ¬ k.1 < 5 → ¬ 11 ≤ k.1 →
          u k ∈ fiveCycleA G v (midLayer k) := by
        intro k; fin_cases k <;> intro hk1 hk2 <;>
          first
          | exact False.elim (hk1 (by decide))
          | exact False.elim (hk2 (by decide))
          | exact hu₅ | exact hu₆ | exact hu₇ | exact hu₈ | exact hu₉ | exact hu₁₀
      have hidx : midLayer a = midLayer b :=
        fiveCycleA_disj hc34 hv_inj hv_adj (hmid a haC haD) (hab ▸ hmid b hbC hbD)
      have hab_mid : ∀ x y : Fin 13, ¬ x.1 < 5 → ¬ 11 ≤ x.1 → ¬ y.1 < 5 → ¬ 11 ≤ y.1 →
          (![0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0] : Fin 13 → Fin 5) x =
            (![0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 0] : Fin 13 → Fin 5) y →
          x = y ∨ x = 5 ∧ y = 6 ∨ x = 6 ∧ y = 5 := by decide
      rcases hab_mid a b haC haD hbC hbD hidx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hu₅₆_ne hab)
      · exact False.elim (hu₅₆_ne hab.symm)
  have hNv_single : ∀ (i : Fin 5) {y : V}, y ∈ fiveCycleA G v i →
      (∀ x ∈ fiveCycleA G v i, x = y) →
      G.neighborSet (v i) = {v (i - 1), v (i + 1), y} := by
    intro i y hy huniq
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ fiveCycleC v
      · obtain ⟨k, rfl⟩ := mem_fiveCycleC.mp hwC
        rcases (hv_adj i k).mp hw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr (huniq w (mem_fiveCycleA.mpr ⟨hw, hwC⟩)))
    · rcases hw with rfl | rfl | rfl
      · exact (hv_adj i (i - 1)).mpr (Or.inr rfl)
      · exact (hv_adj i (i + 1)).mpr (Or.inl rfl)
      · exact adj_of_mem_fiveCycleA hy
  have hNv0 : G.neighborSet (v 0) = {v 4, v 1, u₅, u₆} := by
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · by_cases hwC : w ∈ fiveCycleC v
      · obtain ⟨k, rfl⟩ := mem_fiveCycleC.mp hwC
        rcases (hv_adj 0 k).mp hw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rcases hA0 (mem_fiveCycleA.mpr ⟨hw, hwC⟩) with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hw with rfl | rfl | rfl | rfl
      · exact (hv_adj 0 4).mpr (Or.inr rfl)
      · exact (hv_adj 0 1).mpr (Or.inl rfl)
      · exact adj_of_mem_fiveCycleA hu₅
      · exact adj_of_mem_fiveCycleA hu₆
  refine nonempty_iso_heawoodContracted_of_fiveCycle hconn u hu_inj fun i ↦ ?_
  fin_cases i
  · exact hNv0
  · exact hNv_single 1 hu₇ fun _ h ↦ hA1 h
  · exact hNv_single 2 hu₈ fun _ h ↦ hA2 h
  · exact hNv_single 3 hu₉ fun _ h ↦ hA3 h
  · exact hNv_single 4 hu₁₀ fun _ h ↦ hA4 h
  · exact hNu₅
  · exact hNu₆
  · exact hNu₇
  · exact hNu₈
  · exact hNu₉
  · exact hNu₁₀
  · exact hNz₁
  · exact hNz₂

/-- If `fiveCycleD G v` contains at least one vertex `z` around an induced $5$-cycle `v` in a
finite connected $\{C_3, C_4, P_8\}$-free simple graph `G` with `3 ≤ G.minDegree`, then `G` is
isomorphic to `heawoodContracted`. -/
theorem nonempty_iso_heawoodContracted_of_nonemptyD {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1)
    {z : V} (hz : z ∈ fiveCycleD G v) :
    Nonempty (G ≃g heawoodContracted) := by
  obtain ⟨i₀, a₀, a₁, a₃, ha₀, ha₁, ha₃, hNz⟩ :=
    fiveCycleD_hub_pattern hconn hc34 hfree hdeg hv_inj hv_adj hz
  let v₁ : Fin 5 → V := fun k ↦ v (i₀ + k)
  have hv₁_inj := fiveCycle_shift_inj hv_inj i₀
  have hv₁_adj := fiveCycle_shift_adj hv_adj i₀
  have hz₁ : z ∈ fiveCycleD G v₁ := by rwa [fiveCycleD_shift]
  have ha₀' : a₀ ∈ fiveCycleA G v₁ 0 := mem_fiveCycleA_shift_of_eq (add_zero i₀) ha₀
  have ha₁' : a₁ ∈ fiveCycleA G v₁ 1 := mem_fiveCycleA_shift_of_eq rfl ha₁
  have ha₃' : a₃ ∈ fiveCycleA G v₁ 3 := mem_fiveCycleA_shift_of_eq rfl ha₃
  obtain ⟨w, ha₃w, hw_ne_3, hw_ne_z⟩ :=
    exists_adj_ne_ne_of_three_le_minDegree hdeg a₃ (v₁ 3) z
  rcases fiveCycle_mem_U_or_D hc34 hv₁_inj hv₁_adj ha₃' ha₃w hw_ne_3 with ⟨j, hwj⟩ | hwD
  · rcases fiveCycleA_adj_offset hc34 hv₁_adj ha₃' hwj ha₃w with rfl | rfl
    · exact nonempty_iso_heawoodContracted_of_oriented_hub hconn hc34 hfree hdeg
        hv₁_inj hv₁_adj hz₁ ha₀' hwj ha₁' ha₃' hNz ha₃w
    · let v₂ : Fin 5 → V := fun k ↦ v₁ (1 - k)
      have hz₂ : z ∈ fiveCycleD G v₂ := by rwa [fiveCycleD_reflect]
      have hNz₂ : G.neighborSet z = {a₁, a₀, a₃} := by
        rw [hNz]; ext x; simp [or_left_comm]
      exact nonempty_iso_heawoodContracted_of_oriented_hub hconn hc34 hfree hdeg
        (fiveCycle_reflect_inj hv₁_inj 1) (fiveCycle_reflect_adj hv₁_adj 1) hz₂
        (mem_fiveCycleA_reflect_of_eq (by decide) ha₁')
        (mem_fiveCycleA_reflect_of_eq (by decide) hwj)
        (mem_fiveCycleA_reflect_of_eq (by decide) ha₀')
        (mem_fiveCycleA_reflect_of_eq (by decide) ha₃') hNz₂ ha₃w
  · exact False.elim (hw_ne_z (fiveCycleD_hub_isolated_uniq hconn hc34 hfree hdeg
      hv₁_inj hv₁_adj hz₁ ha₀' ha₁' ha₃' hNz hwD ha₃w))

end NonemptyDClassification

/-! ### Main girth-$5$ classification theorem -/

/-- Every finite connected $\{C_3, C_4, P_8\}$-free simple graph `G` with `3 ≤ G.minDegree`
containing an induced $5$-cycle is isomorphic either to `petersenGraph` or to `heawoodContracted`.
-/
theorem nonempty_iso_petersen_or_heawoodContracted_of_fiveCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hc34 : IsC3C4Free G)
    (hfree : ¬ (pathGraph 8 ⊴ G)) (hdeg : 3 ≤ G.minDegree)
    (v : Fin 5 → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ j = i - 1) :
    Nonempty (G ≃g petersenGraph) ∨ Nonempty (G ≃g heawoodContracted) := by
  by_cases hD : ∃ z : V, z ∈ fiveCycleD G v
  · obtain ⟨z, hz⟩ := hD
    exact Or.inr (nonempty_iso_heawoodContracted_of_nonemptyD hconn hc34 hfree hdeg
      hv_inj hv_adj hz)
  · push Not at hD
    exact Or.inl (nonempty_iso_petersenGraph_of_emptyD hconn hc34 hfree hdeg
      hv_inj hv_adj hD)

end Papers.arxiv_2404_10996
