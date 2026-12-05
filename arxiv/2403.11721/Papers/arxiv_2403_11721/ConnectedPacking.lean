module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Grzelec, Tomáš Madaras, Alfréd
   Onderko, "On uniqueness of packing of three copies of 2-factors", arXiv:2403.11721,
   https://arxiv.org/abs/2403.11721v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11721.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Connected Three-Packings and Unique Small Cases

This module establishes the component-merging vertex-swap lemma showing that every disconnected
three-copy packing of a nonempty `2`-regular graph can be converted into a connected one (yielding
two distinct three-packings), together with the six unique three-packing cases (`C_7`, `C_8`,
`C_3 \cup C_4`, `C_4 \cup C_4`, `C_3 \cup C_5`, and `3C_3`).

## Main declarations

- `Papers.arxiv_2403_11721.exists_threePacking_lt_card_connectedComponent`: swapping two
  suitably chosen vertices in the third factor strictly decreases the number of connected
  components.
- `Papers.arxiv_2403_11721.exists_connected_of_disconnected_threePacking`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_of_disconnected` (`Lemma l1`):
  any disconnected three-packing yields a connected three-packing and hence two distinct
  three-packings.
- `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_sum_of_hasThreePacking`:
  disjoint unions of packable `2`-factors admit at least two distinct three-packings.
- `Papers.arxiv_2403_11721.hasThreePacking_C7`,
  `Papers.arxiv_2403_11721.hasUniqueThreePacking_C7`,
  `Papers.arxiv_2403_11721.hasThreePacking_C8`,
  `Papers.arxiv_2403_11721.hasUniqueThreePacking_C8`,
  `Papers.arxiv_2403_11721.hasThreePacking_C3_C4`,
  `Papers.arxiv_2403_11721.hasUniqueThreePacking_C3_C4`,
  `Papers.arxiv_2403_11721.hasThreePacking_C4_C4`,
  `Papers.arxiv_2403_11721.hasUniqueThreePacking_C4_C4`,
  `Papers.arxiv_2403_11721.hasThreePacking_C3_C5`,
  `Papers.arxiv_2403_11721.hasUniqueThreePacking_C3_C5`:
  existence and uniqueness of three-packings for the five small `2`-factors of order `7` or `8`.
- `Papers.arxiv_2403_11721.compl_iso_twoFactor_three_C3`,
  `Papers.arxiv_2403_11721.hasThreePacking_three_C3`,
  `Papers.arxiv_2403_11721.hasUniqueThreePacking_three_C3`:
  every three-packing of `3C_3` has complement isomorphic to `3C_3`, hence `3C_3` has a unique
  three-packing.

## Source correspondence

- `main.tex:139-151` (`Lemma l1`): `exists_connected_of_disconnected_threePacking`,
  `hasTwoDistinctThreePackings_of_disconnected`, and
  `hasTwoDistinctThreePackings_sum_of_hasThreePacking`.
- `main.tex:127, 159`: `hasThreePacking_C7`, `hasUniqueThreePacking_C7`,
  `hasThreePacking_C8`, `hasUniqueThreePacking_C8`.
- `main.tex:127, 201`: `hasThreePacking_C3_C4`, `hasUniqueThreePacking_C3_C4`,
  `hasThreePacking_C4_C4`, `hasUniqueThreePacking_C4_C4`,
  `hasThreePacking_C3_C5`, `hasUniqueThreePacking_C3_C5`.
- `main.tex:127, 381`: `compl_iso_twoFactor_three_C3`, `hasThreePacking_three_C3`,
  `hasUniqueThreePacking_three_C3`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph Finset

section ConnectedSwap

private lemma isThreePacking_factor_degree {W V : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2) {H : Fin 3 → SimpleGraph V}
    (hH : IsThreePacking G H) (i : Fin 3) (v : V) [Fintype ((H i).neighborSet v)] :
    (H i).degree v = 2 := by
  classical
  obtain ⟨e⟩ := hH.iso i
  rw [← e.symm.degree_eq v, hreg (e.symm v)]

private lemma walk_transfer_avoiding {V : Type*} {P P' : SimpleGraph V} {x₁ x₂ : V}
    (hedge : ∀ u v : V, u ≠ x₁ → u ≠ x₂ → v ≠ x₁ → v ≠ x₂ → P.Adj u v → P'.Adj u v)
    {a b : V} (p : P.Walk a b) (hx₁ : x₁ ∉ p.support) (hx₂ : x₂ ∉ p.support) :
    P'.Reachable a b := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons u v w hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hx₁ hx₂
    have hq₁ : x₁ ∉ q.support := hx₁.2
    have hq₂ : x₂ ∉ q.support := hx₂.2
    have hu1 : u ≠ x₁ := fun h ↦ hx₁.1 h.symm
    have hu2 : u ≠ x₂ := fun h ↦ hx₂.1 h.symm
    have hv1 : v ≠ x₁ := fun h ↦ hq₁ (h ▸ q.start_mem_support)
    have hv2 : v ≠ x₂ := fun h ↦ hq₂ (h ▸ q.start_mem_support)
    exact (hedge u v hu1 hu2 hv1 hv2 hadj).reachable.trans (ih hq₁ hq₂)

private lemma reachable_avoiding_of_max_dist {V : Type*} {P P' : SimpleGraph V}
    {r x₁ x₂ : V} (hnot : ¬ P.Reachable r x₂)
    (hmax : ∀ y : V, P.Reachable r y → P.dist r y ≤ P.dist r x₁)
    (hedge : ∀ u v : V, u ≠ x₁ → u ≠ x₂ → v ≠ x₁ → v ≠ x₂ → P.Adj u v → P'.Adj u v)
    {y : V} (hy : P.Reachable r y) (hyx : y ≠ x₁) : P'.Reachable r y := by
  classical
  obtain ⟨p, hp⟩ := hy.exists_walk_length_eq_dist
  have hx₂ : x₂ ∉ p.support := fun hx₂_mem ↦
    hnot (Walk.reachable_of_mem_support p.start_mem_support hx₂_mem)
  have hx₁ : x₁ ∉ p.support := by
    intro hx₁_mem
    let q := p.takeUntil x₁ hx₁_mem
    have hq_lt : q.length < p.length := Walk.length_takeUntil_lt_length hx₁_mem hyx.symm
    have hdist_le : P.dist r x₁ ≤ q.length := SimpleGraph.dist_le q
    have hmax_y : P.dist r y ≤ P.dist r x₁ := hmax y hy
    omega
  exact walk_transfer_avoiding hedge p hx₁ hx₂

public section

/-- Given a disconnected three-packing `H` of a nonempty `2`-regular graph `G`, swapping a
suitably chosen vertex in each of two components in the third copy produces a three-packing with
strictly fewer connected components. -/
theorem exists_threePacking_lt_card_connectedComponent {W V : Type*} [Finite W] [Nonempty W]
    {G : SimpleGraph W} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2)
    {H : Fin 3 → SimpleGraph V} (hH : IsThreePacking G H)
    (hdisc : ¬ (packingGraph H).Connected) :
    ∃ H' : Fin 3 → SimpleGraph V,
      IsThreePacking G H' ∧
        Nat.card (packingGraph H').ConnectedComponent <
          Nat.card (packingGraph H).ConnectedComponent := by
  have : Finite V := let ⟨e₀⟩ := hH.iso 0; Finite.of_equiv _ e₀.toEquiv
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  classical
  let P := packingGraph H
  have : Nonempty V := let ⟨e₀⟩ := hH.iso 0; ‹Nonempty W›.map e₀
  have hnot_pre : ¬ P.Preconnected := fun hpre ↦ hdisc ⟨hpre⟩
  rw [Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨r₁, r₂, hnr⟩ := hnot_pre
  let C₁ : Finset V := Finset.univ.filter (fun x ↦ P.Reachable r₁ x)
  let C₂ : Finset V := Finset.univ.filter (fun x ↦ P.Reachable r₂ x)
  have hr₁ : r₁ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩
  have hr₂ : r₂ ∈ C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
    Finset.exists_max_image C₁ (fun x ↦ P.dist r₁ x) ⟨r₁, hr₁⟩
  obtain ⟨x₂, hx₂_mem, hx₂_max⟩ :=
    Finset.exists_max_image C₂ (fun x ↦ P.dist r₂ x) ⟨r₂, hr₂⟩
  have hr₁x₁ : P.Reachable r₁ x₁ := (Finset.mem_filter.mp hx₁_mem).2
  have hr₂x₂ : P.Reachable r₂ x₂ := (Finset.mem_filter.mp hx₂_mem).2
  have hmax₁ : ∀ y : V, P.Reachable r₁ y → P.dist r₁ y ≤ P.dist r₁ x₁ := fun y hy ↦
    hx₁_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hmax₂ : ∀ y : V, P.Reachable r₂ y → P.dist r₂ y ≤ P.dist r₂ x₂ := fun y hy ↦
    hx₂_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hnx₁x₂ : ¬ P.Reachable x₁ x₂ := fun h ↦ hnr ((hr₁x₁.trans h).trans hr₂x₂.symm)
  have hnr₁x₂ : ¬ P.Reachable r₁ x₂ := fun h ↦ hnr (h.trans hr₂x₂.symm)
  have hnr₂x₁ : ¬ P.Reachable r₂ x₁ := fun h ↦ hnr (hr₁x₁.trans h.symm)
  let e : Equiv.Perm V := Equiv.swap x₁ x₂
  let H' : Fin 3 → SimpleGraph V := fun i ↦ if i = 2 then (H 2).map e.toEmbedding else H i
  have hH' : IsThreePacking G H' := by
    rw [isThreePacking_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i = 2
      · subst hi; obtain ⟨e₂⟩ := hH.iso 2; exact ⟨e₂.trans (isoMapEquiv (H 2) e)⟩
      · simp only [H', hi, ↓reduceIte]; exact hH.iso i
    · have hnot_swap : ∀ {a b p q : V}, ¬ P.Reachable a b → P.Reachable p q →
          P.Reachable (Equiv.swap a b p) (Equiv.swap a b q) → p ≠ q → p ≠ a := by
        rintro a b p q hnab hpq hpq_e hne rfl
        have hqb : q ≠ b := fun h ↦ hnab (h ▸ hpq)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.symm hqb] at hpq_e
        exact hnab (hpq.trans hpq_e.symm)
      have hswap_disj : ∀ (k : Fin 3), k ≠ 2 → Disjoint (H k) ((H 2).map e.toEmbedding) := by
        intro k hk
        rw [SimpleGraph.disjoint_left]
        intro u v hk_adj h2_adj
        obtain ⟨a, b, h2_ab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp h2_adj
        have hea : a = e u := ha ▸ (Equiv.swap_apply_self x₁ x₂ a).symm
        have heb : b = e v := hb ▸ (Equiv.swap_apply_self x₁ x₂ b).symm
        rw [hea, heb] at h2_ab
        have hP_uv : P.Reachable u v := (packingGraph_adj.mpr ⟨k, hk_adj⟩).reachable
        have hP_e : P.Reachable (e u) (e v) := (packingGraph_adj.mpr ⟨2, h2_ab⟩).reachable
        have hu1 : u ≠ x₁ := hnot_swap hnx₁x₂ hP_uv hP_e hk_adj.ne
        have hu2 : u ≠ x₂ := hnot_swap (fun h ↦ hnx₁x₂ h.symm) hP_uv
          (by simpa [e, Equiv.swap_comm] using hP_e) hk_adj.ne
        have hv1 : v ≠ x₁ := hnot_swap hnx₁x₂ hP_uv.symm hP_e.symm hk_adj.ne'
        have hv2 : v ≠ x₂ := hnot_swap (fun h ↦ hnx₁x₂ h.symm) hP_uv.symm
          (by simpa [e, Equiv.swap_comm] using hP_e.symm) hk_adj.ne'
        rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2, Equiv.swap_apply_of_ne_of_ne hv1 hv2] at h2_ab
        exact SimpleGraph.disjoint_left.mp (hH.disjoint hk) _ _ hk_adj h2_ab
      by_cases hi : i = 2 <;> by_cases hj : j = 2
      · exact (hij (hi.trans hj.symm)).elim
      · simp only [H', hi, hj, ↓reduceIte]; exact (hswap_disj j hj).symm
      · simp only [H', hi, hj, ↓reduceIte]; exact hswap_disj i hi
      · simp only [H', hi, hj, ↓reduceIte]; exact hH.disjoint hij
  let P' := packingGraph H'
  have hedge : ∀ u v : V, u ≠ x₁ → u ≠ x₂ → v ≠ x₁ → v ≠ x₂ → P.Adj u v → P'.Adj u v := by
    intro u v hu1 hu2 hv1 hv2 huv
    rw [packingGraph_adj] at huv ⊢
    obtain ⟨i, hi⟩ := huv
    refine ⟨i, ?_⟩
    by_cases hi2 : i = 2
    · subst hi2
      change ((H 2).map e.toEmbedding).Adj u v
      rw [SimpleGraph.map_adj]
      exact ⟨u, v, hi, Equiv.swap_apply_of_ne_of_ne hu1 hu2,
        Equiv.swap_apply_of_ne_of_ne hv1 hv2⟩
    · simpa [H', hi2] using hi
  have hP'_comp : ∀ {r x₁' x₂' : V}, P.Reachable r x₁' → ¬ P.Reachable r x₂' →
      (∀ y : V, P.Reachable r y → P.dist r y ≤ P.dist r x₁') →
      (∀ u v : V, u ≠ x₁' → u ≠ x₂' → v ≠ x₁' → v ≠ x₂' → P.Adj u v → P'.Adj u v) →
      ∀ y : V, P.Reachable r y → P'.Reachable r y := by
    intro r x₁' x₂' hrx hnot hmax' hedge' y hy
    by_cases hyx : y = x₁'
    · subst y
      have hdeg0 : 0 < (H 0).degree x₁' := by
        rw [isThreePacking_factor_degree hreg hH 0 x₁']; decide
      obtain ⟨z, hz⟩ := ((H 0).degree_pos_iff_exists_adj x₁').mp hdeg0
      have hz_reach : P.Reachable r z := hrx.trans (packingGraph_adj.mpr ⟨0, hz⟩).reachable
      have hP'_z : P'.Reachable r z :=
        reachable_avoiding_of_max_dist hnot hmax' hedge' hz_reach hz.ne'
      exact hP'_z.trans (packingGraph_adj.mpr ⟨0, by simpa [H'] using hz.symm⟩).reachable
    · exact reachable_avoiding_of_max_dist hnot hmax' hedge' hy hyx
  have hP'_r₁ : ∀ y : V, P.Reachable r₁ y → P'.Reachable r₁ y :=
    hP'_comp hr₁x₁ hnr₁x₂ hmax₁ hedge
  have hP'_r₂ : ∀ y : V, P.Reachable r₂ y → P'.Reachable r₂ y :=
    hP'_comp hr₂x₂ hnr₂x₁ hmax₂ fun u v h1 h2 h3 h4 ↦ hedge u v h2 h1 h4 h3
  have hreach_mono : ∀ u v : V, P.Reachable u v → P'.Reachable u v := by
    intro u v huv
    by_cases hu1 : P.Reachable r₁ u
    · exact (hP'_r₁ u hu1).symm.trans (hP'_r₁ v (hu1.trans huv))
    · by_cases hu2 : P.Reachable r₂ u
      · exact (hP'_r₂ u hu2).symm.trans (hP'_r₂ v (hu2.trans huv))
      · obtain ⟨p⟩ := huv
        have hx₁_p : x₁ ∉ p.support := fun hx ↦
          hu1 (hr₁x₁.trans (Walk.reachable_of_mem_support hx p.start_mem_support))
        have hx₂_p : x₂ ∉ p.support := fun hx ↦
          hu2 (hr₂x₂.trans (Walk.reachable_of_mem_support hx p.start_mem_support))
        exact walk_transfer_avoiding hedge p hx₁_p hx₂_p
  let f : P.ConnectedComponent → P'.ConnectedComponent := Quot.map id hreach_mono
  have hf_surj : Function.Surjective f := fun c' ↦ by
    obtain ⟨v, rfl⟩ := Quot.mk_surjective c'
    exact ⟨P.connectedComponentMk v, rfl⟩
  have hP'_r₁r₂ : P'.Reachable r₁ r₂ := by
    have hdeg2 : 0 < (H 2).degree x₂ := by
      rw [isThreePacking_factor_degree hreg hH 2 x₂]; decide
    obtain ⟨y₂, hy₂⟩ := ((H 2).degree_pos_iff_exists_adj x₂).mp hdeg2
    have hy₂_reach : P.Reachable r₂ y₂ :=
      hr₂x₂.trans (packingGraph_adj.mpr ⟨2, hy₂⟩).reachable
    have hy₂_ne_x₁ : y₂ ≠ x₁ := fun h ↦ hnr₂x₁ (h ▸ hy₂_reach)
    have hP'_x₁y₂ : P'.Adj x₁ y₂ := by
      rw [packingGraph_adj]
      refine ⟨2, ?_⟩
      change ((H 2).map e.toEmbedding).Adj x₁ y₂
      rw [SimpleGraph.map_adj]
      exact ⟨x₂, y₂, hy₂, Equiv.swap_apply_right x₁ x₂,
        Equiv.swap_apply_of_ne_of_ne hy₂_ne_x₁ hy₂.ne'⟩
    exact ((hP'_r₁ x₁ hr₁x₁).trans hP'_x₁y₂.reachable).trans (hP'_r₂ y₂ hy₂_reach).symm
  have hf_not_inj : ¬ Function.Injective f := fun hinj ↦
    hnr (ConnectedComponent.eq.mp (hinj (ConnectedComponent.eq.mpr hP'_r₁r₂)))
  refine ⟨H', hH', ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective f hf_surj hf_not_inj

/-- Any disconnected three-packing of a nonempty `2`-regular graph `G` can be transformed into a
connected three-packing of `G` on the same vertex type. -/
theorem exists_connected_of_disconnected_threePacking {W V : Type*} [Finite W] [Nonempty W]
    {G : SimpleGraph W} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2)
    {H : Fin 3 → SimpleGraph V} (hH : IsThreePacking G H)
    (hdisc : ¬ (packingGraph H).Connected) :
    ∃ H' : Fin 3 → SimpleGraph V, IsThreePacking G H' ∧ (packingGraph H').Connected := by
  have aux : ∀ (k : ℕ) (H₀ : Fin 3 → SimpleGraph V),
      IsThreePacking G H₀ → ¬ (packingGraph H₀).Connected →
      Nat.card (packingGraph H₀).ConnectedComponent = k →
      ∃ H' : Fin 3 → SimpleGraph V, IsThreePacking G H' ∧ (packingGraph H').Connected := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H₀ hH₀ hdisc₀ hk
      obtain ⟨H₁, hH₁, hlt⟩ := exists_threePacking_lt_card_connectedComponent hreg hH₀ hdisc₀
      by_cases hconn₁ : (packingGraph H₁).Connected
      · exact ⟨H₁, hH₁, hconn₁⟩
      · exact ih _ (hk ▸ hlt) H₁ hH₁ hconn₁ rfl
  exact aux _ H hH hdisc rfl

/-- If a nonempty `2`-regular graph `G` admits a disconnected three-packing, then `G` admits at
least two distinct (non-isomorphic) three-packings. -/
theorem hasTwoDistinctThreePackings_of_disconnected {W V : Type*} [Finite W] [Nonempty W]
    {G : SimpleGraph W} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 2)
    {H : Fin 3 → SimpleGraph V} (hH : IsThreePacking G H)
    (hdisc : ¬ (packingGraph H).Connected) : HasTwoDistinctThreePackings G := by
  obtain ⟨H', hH', hconn'⟩ := exists_connected_of_disconnected_threePacking hreg hH hdisc
  refine HasTwoDistinctThreePackings.of_packings hH hH' ⟨fun e ↦ ?_⟩
  exact hdisc (e.connected_iff.mpr hconn')

/-- If `twoFactor L₁` and `twoFactor L₂` are nonempty `2`-factors that each admit a three-packing,
then their disjoint union `twoFactor (L₁ ++ L₂)` admits at least two distinct three-packings. -/
theorem hasTwoDistinctThreePackings_sum_of_hasThreePacking {L₁ L₂ : List ℕ}
    (hL₁ : L₁ ≠ []) (hL₂ : L₂ ≠ [])
    (hm₁ : ∀ m ∈ L₁, 3 ≤ m) (hm₂ : ∀ m ∈ L₂, 3 ≤ m)
    (hp₁ : HasThreePacking (twoFactor L₁)) (hp₂ : HasThreePacking (twoFactor L₂)) :
    HasTwoDistinctThreePackings (twoFactor (L₁ ++ L₂)) := by
  obtain ⟨H₁, hH₁⟩ := hasThreePacking_iff.mp hp₁
  obtain ⟨H₂, hH₂⟩ := hasThreePacking_iff.mp hp₂
  have hm_app : ∀ m ∈ L₁ ++ L₂, 3 ≤ m := fun m hm ↦
    (List.mem_append.mp hm).elim (hm₁ m) (hm₂ m)
  have : Nonempty (TwoFactorVertex L₁) :=
    nonempty_twoFactorVertex hL₁ fun m hm ↦ lt_of_lt_of_le (by decide) (hm₁ m hm)
  have : Nonempty (TwoFactorVertex L₂) :=
    nonempty_twoFactorVertex hL₂ fun m hm ↦ lt_of_lt_of_le (by decide) (hm₂ m hm)
  have : Nonempty (TwoFactorVertex (L₁ ++ L₂)) :=
    nonempty_twoFactorVertex (List.append_ne_nil_of_left_ne_nil hL₁ L₂) fun m hm ↦
      lt_of_lt_of_le (by decide) (hm_app m hm)
  have hreg : (twoFactor (L₁ ++ L₂)).IsRegularOfDegree 2 :=
    twoFactor_isRegularOfDegree_two hm_app
  have hsum : IsThreePacking (twoFactor (L₁ ++ L₂)) (fun i ↦ H₁ i ⊕g H₂ i) :=
    (hH₁.sum hH₂).congr_left (twoFactorAppendIso L₁ L₂)
  have hdisc : ¬ (packingGraph (fun i ↦ H₁ i ⊕g H₂ i)).Connected := by
    rw [packingGraph_sum]
    exact SimpleGraph.not_connected_sum
  exact hasTwoDistinctThreePackings_of_disconnected hreg hsum hdisc

end

end ConnectedSwap

section SmallUnique

private def nextGraph {n : ℕ} (next : Fin n → Fin n) (hneq : ∀ x, next x ≠ x) :
    SimpleGraph (Fin n) where
  Adj u v := next u = v ∨ next v = u
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := h.elim (hneq u) (hneq u)

private instance instDecidableRelNextGraphAdj {n : ℕ} (next : Fin n → Fin n)
    (hneq : ∀ x, next x ≠ x) : DecidableRel (nextGraph next hneq).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (next u = v ∨ next v = u))

private lemma disjoint_nextGraph_of_forall {n : ℕ}
    {next₁ next₂ : Fin n → Fin n} {h₁ : ∀ x, next₁ x ≠ x} {h₂ : ∀ x, next₂ x ≠ x}
    (h : ∀ u v : Fin n, ¬ ((next₁ u = v ∨ next₁ v = u) ∧ (next₂ u = v ∨ next₂ v = u))) :
    Disjoint (nextGraph next₁ h₁) (nextGraph next₂ h₂) := by
  rw [SimpleGraph.disjoint_left]
  intro u v h1 h2
  exact h u v ⟨h1, h2⟩

private lemma hasThreePacking_nextGraph {W : Type*} {G : SimpleGraph W} (n : ℕ)
    (next₀ next₁ next₂ : Fin n → Fin n)
    (h₀ : ∀ x, next₀ x ≠ x) (h₁ : ∀ x, next₁ x ≠ x) (h₂ : ∀ x, next₂ x ≠ x)
    (i₀ : G ≃g nextGraph next₀ h₀) (i₁ : G ≃g nextGraph next₁ h₁)
    (i₂ : G ≃g nextGraph next₂ h₂)
    (d01 : ∀ u v : Fin n, ¬ ((next₀ u = v ∨ next₀ v = u) ∧ (next₁ u = v ∨ next₁ v = u)))
    (d02 : ∀ u v : Fin n, ¬ ((next₀ u = v ∨ next₀ v = u) ∧ (next₂ u = v ∨ next₂ v = u)))
    (d12 : ∀ u v : Fin n, ¬ ((next₁ u = v ∨ next₁ v = u) ∧ (next₂ u = v ∨ next₂ v = u))) :
    HasThreePacking G := by
  let H : Fin 3 → SimpleGraph (Fin n)
    | 0 => nextGraph next₀ h₀
    | 1 => nextGraph next₁ h₁
    | 2 => nextGraph next₂ h₂
  refine HasThreePacking.of_isThreePacking (H := H) (isThreePacking_iff.mpr ⟨fun i ↦ ?_, ?_⟩)
  · fin_cases i
    · exact ⟨i₀⟩
    · exact ⟨i₁⟩
    · exact ⟨i₂⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_nextGraph_of_forall d01
    · exact disjoint_nextGraph_of_forall d02
    · exact (disjoint_nextGraph_of_forall d01).symm
    · exact (hij rfl).elim
    · exact disjoint_nextGraph_of_forall d12
    · exact (disjoint_nextGraph_of_forall d02).symm
    · exact (disjoint_nextGraph_of_forall d12).symm
    · exact (hij rfl).elim

private def isoOfEquivNextGraph {W : Type*} {G : SimpleGraph W} {n : ℕ}
    {next : Fin n → Fin n} {hneq : ∀ x, next x ≠ x}
    (toFun : W → Fin n) (invFun : Fin n → W)
    (hl : ∀ x, invFun (toFun x) = x) (hr : ∀ y, toFun (invFun y) = y)
    (hadj : ∀ u v : W, G.Adj u v ↔ next (toFun u) = toFun v ∨ next (toFun v) = toFun u) :
    G ≃g nextGraph next hneq where
  toFun := toFun
  invFun := invFun
  left_inv := hl
  right_inv := hr
  map_rel_iff' := fun {u v} ↦ (hadj u v).symm

private lemma hasUniqueThreePacking_twoFactor_seven_or_eight {L : List ℕ}
    (hm : ∀ m ∈ L, 3 ≤ m) (hcard : L.sum = 7 ∨ L.sum = 8)
    (hp : HasThreePacking (twoFactor L)) : HasUniqueThreePacking (twoFactor L) :=
  hasUniqueThreePacking_of_card_seven_or_eight
    (twoFactor_isRegularOfDegree_two hm) (by simpa using hcard) hp

public section

/-- `C_7` admits a packing of three copies. -/
theorem hasThreePacking_C7 : HasThreePacking (twoFactor [7]) :=
  hasThreePacking_nextGraph 7
    ![1, 2, 3, 4, 5, 6, 0] ![2, 3, 4, 5, 6, 0, 1] ![3, 4, 5, 6, 0, 1, 2]
    (by decide) (by decide) (by decide)
    ((twoFactorSingleIso 7).trans (isoOfEquivNextGraph (W := Fin 7)
      ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide) (by decide)))
    ((twoFactorSingleIso 7).trans (isoOfEquivNextGraph (W := Fin 7)
      ![0, 2, 4, 6, 1, 3, 5] ![0, 4, 1, 5, 2, 6, 3] (by decide) (by decide) (by decide)))
    ((twoFactorSingleIso 7).trans (isoOfEquivNextGraph (W := Fin 7)
      ![0, 3, 6, 2, 5, 1, 4] ![0, 5, 3, 1, 6, 4, 2] (by decide) (by decide) (by decide)))
    (by decide) (by decide) (by decide)

/-- `C_7` has a unique packing of three copies. -/
theorem hasUniqueThreePacking_C7 : HasUniqueThreePacking (twoFactor [7]) :=
  hasUniqueThreePacking_twoFactor_seven_or_eight
    (fun _ hm ↦ by simp only [List.mem_singleton] at hm; omega)
    (Or.inl rfl) hasThreePacking_C7

/-- `C_8` admits a packing of three copies. -/
theorem hasThreePacking_C8 : HasThreePacking (twoFactor [8]) :=
  hasThreePacking_nextGraph 8
    ![1, 6, 5, 4, 7, 3, 2, 0] ![3, 2, 0, 6, 5, 7, 4, 1] ![5, 4, 3, 1, 0, 6, 7, 2]
    (by decide) (by decide) (by decide)
    ((twoFactorSingleIso 8).trans (isoOfEquivNextGraph (W := Fin 8)
      ![7, 0, 1, 6, 2, 5, 3, 4] ![1, 2, 4, 6, 7, 5, 3, 0] (by decide) (by decide) (by decide)))
    ((twoFactorSingleIso 8).trans (isoOfEquivNextGraph (W := Fin 8)
      ![7, 1, 2, 0, 3, 6, 4, 5] ![3, 1, 2, 4, 6, 7, 5, 0] (by decide) (by decide) (by decide)))
    ((twoFactorSingleIso 8).trans (isoOfEquivNextGraph (W := Fin 8)
      ![7, 2, 3, 1, 4, 0, 5, 6] ![5, 3, 1, 2, 4, 6, 7, 0] (by decide) (by decide) (by decide)))
    (by decide) (by decide) (by decide)

/-- `C_8` has a unique packing of three copies. -/
theorem hasUniqueThreePacking_C8 : HasUniqueThreePacking (twoFactor [8]) :=
  hasUniqueThreePacking_twoFactor_seven_or_eight
    (fun _ hm ↦ by simp only [List.mem_singleton] at hm; omega)
    (Or.inr rfl) hasThreePacking_C8

/-- `C_3 ∪ C_4` admits a packing of three copies. -/
theorem hasThreePacking_C3_C4 : HasThreePacking (twoFactor [3, 4]) :=
  hasThreePacking_nextGraph 7
    ![1, 2, 0, 4, 5, 6, 3] ![3, 4, 6, 5, 2, 0, 1] ![4, 3, 5, 2, 6, 1, 0]
    (by decide) (by decide) (by decide)
    ((twoFactorPairIso 3 4).trans (isoOfEquivNextGraph (W := Fin 3 ⊕ Fin 4)
      (Sum.elim ![0, 1, 2] ![3, 4, 5, 6])
      ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3]
      (by decide) (by decide) (by decide)))
    ((twoFactorPairIso 3 4).trans (isoOfEquivNextGraph (W := Fin 3 ⊕ Fin 4)
      (Sum.elim ![0, 3, 5] ![1, 4, 2, 6])
      ![.inl 0, .inr 0, .inr 2, .inl 1, .inr 1, .inl 2, .inr 3]
      (by decide) (by decide) (by decide)))
    ((twoFactorPairIso 3 4).trans (isoOfEquivNextGraph (W := Fin 3 ⊕ Fin 4)
      (Sum.elim ![0, 4, 6] ![1, 3, 2, 5])
      ![.inl 0, .inr 0, .inr 2, .inr 1, .inl 1, .inr 3, .inl 2]
      (by decide) (by decide) (by decide)))
    (by decide) (by decide) (by decide)

/-- `C_3 ∪ C_4` has a unique packing of three copies. -/
theorem hasUniqueThreePacking_C3_C4 : HasUniqueThreePacking (twoFactor [3, 4]) :=
  hasUniqueThreePacking_twoFactor_seven_or_eight
    (fun _ hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> omega)
    (Or.inl rfl) hasThreePacking_C3_C4

/-- `C_4 ∪ C_4` admits a packing of three copies. -/
theorem hasThreePacking_C4_C4 : HasThreePacking (twoFactor [4, 4]) :=
  hasThreePacking_nextGraph 8
    ![1, 2, 3, 0, 5, 6, 7, 4] ![2, 3, 6, 7, 0, 1, 4, 5] ![6, 7, 4, 5, 3, 2, 1, 0]
    (by decide) (by decide) (by decide)
    ((twoFactorPairIso 4 4).trans (isoOfEquivNextGraph (W := Fin 4 ⊕ Fin 4)
      (Sum.elim ![0, 1, 2, 3] ![4, 5, 6, 7])
      ![.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]
      (by decide) (by decide) (by decide)))
    ((twoFactorPairIso 4 4).trans (isoOfEquivNextGraph (W := Fin 4 ⊕ Fin 4)
      (Sum.elim ![0, 2, 6, 4] ![1, 3, 7, 5])
      ![.inl 0, .inr 0, .inl 1, .inr 1, .inl 3, .inr 3, .inl 2, .inr 2]
      (by decide) (by decide) (by decide)))
    ((twoFactorPairIso 4 4).trans (isoOfEquivNextGraph (W := Fin 4 ⊕ Fin 4)
      (Sum.elim ![0, 6, 1, 7] ![2, 4, 3, 5])
      ![.inl 0, .inl 2, .inr 0, .inr 2, .inr 1, .inr 3, .inl 1, .inl 3]
      (by decide) (by decide) (by decide)))
    (by decide) (by decide) (by decide)

/-- `C_4 ∪ C_4` has a unique packing of three copies. -/
theorem hasUniqueThreePacking_C4_C4 : HasUniqueThreePacking (twoFactor [4, 4]) :=
  hasUniqueThreePacking_twoFactor_seven_or_eight
    (fun _ hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> omega)
    (Or.inr rfl) hasThreePacking_C4_C4

/-- `C_3 ∪ C_5` admits a packing of three copies. -/
theorem hasThreePacking_C3_C5 : HasThreePacking (twoFactor [3, 5]) :=
  hasThreePacking_nextGraph 8
    ![1, 2, 0, 4, 5, 6, 7, 3] ![3, 4, 7, 5, 6, 0, 2, 1] ![7, 3, 4, 6, 0, 2, 1, 5]
    (by decide) (by decide) (by decide)
    ((twoFactorPairIso 3 5).trans (isoOfEquivNextGraph (W := Fin 3 ⊕ Fin 5)
      (Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7])
      ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]
      (by decide) (by decide) (by decide)))
    ((twoFactorPairIso 3 5).trans (isoOfEquivNextGraph (W := Fin 3 ⊕ Fin 5)
      (Sum.elim ![0, 3, 5] ![1, 4, 6, 2, 7])
      ![.inl 0, .inr 0, .inr 3, .inl 1, .inr 1, .inl 2, .inr 2, .inr 4]
      (by decide) (by decide) (by decide)))
    ((twoFactorPairIso 3 5).trans (isoOfEquivNextGraph (W := Fin 3 ⊕ Fin 5)
      (Sum.elim ![1, 3, 6] ![0, 7, 5, 2, 4])
      ![.inr 0, .inl 0, .inr 3, .inl 1, .inr 4, .inr 2, .inl 2, .inr 1]
      (by decide) (by decide) (by decide)))
    (by decide) (by decide) (by decide)

/-- `C_3 ∪ C_5` has a unique packing of three copies. -/
theorem hasUniqueThreePacking_C3_C5 : HasUniqueThreePacking (twoFactor [3, 5]) :=
  hasUniqueThreePacking_twoFactor_seven_or_eight
    (fun _ hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> omega)
    (Or.inr rfl) hasThreePacking_C3_C5

end

end SmallUnique

section ThreeC3Unique

private def twoFactorThreeC3Iso :
    twoFactor [3, 3, 3] ≃g cycleGraph 3 ⊕g (cycleGraph 3 ⊕g cycleGraph 3) :=
  Iso.sumCongr Iso.refl (twoFactorPairIso 3 3)

private lemma threeC3_tri {a b c : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)}
    (hab : (cycleGraph 3 ⊕g (cycleGraph 3 ⊕g cycleGraph 3)).Adj a b)
    (hac : (cycleGraph 3 ⊕g (cycleGraph 3 ⊕g cycleGraph 3)).Adj a c) (hbc : b ≠ c) :
    (cycleGraph 3 ⊕g (cycleGraph 3 ⊕g cycleGraph 3)).Adj b c := by
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
    simp_all [cycleGraph_three_eq_top]

private lemma twoFactor_three_C3_tri {a b c : TwoFactorVertex [3, 3, 3]}
    (hab : (twoFactor [3, 3, 3]).Adj a b) (hac : (twoFactor [3, 3, 3]).Adj a c) (hbc : b ≠ c) :
    (twoFactor [3, 3, 3]).Adj b c := by
  rw [← twoFactorThreeC3Iso.map_adj_iff]
  exact threeC3_tri (twoFactorThreeC3Iso.map_adj_iff.mpr hab)
    (twoFactorThreeC3Iso.map_adj_iff.mpr hac) (fun h ↦ hbc (twoFactorThreeC3Iso.injective h))

private lemma isTriangleClosed_of_iso_three_C3 {V : Type*} {F : SimpleGraph V}
    (e : twoFactor [3, 3, 3] ≃g F) {a b c : V}
    (hab : F.Adj a b) (hac : F.Adj a c) (hbc : b ≠ c) : F.Adj b c := by
  rw [← e.apply_symm_apply b, ← e.apply_symm_apply c, e.map_adj_iff]
  refine twoFactor_three_C3_tri (a := e.symm a) ?_ ?_ (fun h ↦ hbc (by simpa using congrArg e h))
  · simpa using e.symm.map_adj_iff.mpr hab
  · simpa using e.symm.map_adj_iff.mpr hac

private lemma adj_mem_pair_of_deg_two {V : Type*} [Fintype V]
    {Q : SimpleGraph V} [DecidableRel Q.Adj] (hreg : Q.IsRegularOfDegree 2)
    {x y z : V} (hyz : y ≠ z) (hxy : Q.Adj x y) (hxz : Q.Adj x z)
    {w : V} (hxw : Q.Adj x w) : w = y ∨ w = z := by
  classical
  have hsub : ({y, z} : Finset V) ⊆ Q.neighborFinset x := by
    intro t ht
    rw [mem_neighborFinset]
    rcases mem_insert.mp ht with rfl | ht
    · exact hxy
    · exact (mem_singleton.mp ht) ▸ hxz
  have heq : ({y, z} : Finset V) = Q.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg x, card_pair hyz])
  have hw : w ∈ ({y, z} : Finset V) := heq ▸ (mem_neighborFinset _ _ _).mpr hxw
  simpa [mem_insert, mem_singleton] using hw

private lemma nonempty_isoSumTopThreeInduce {V : Type*} (Q : SimpleGraph V)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hadj_ab : Q.Adj a b) (hadj_ac : Q.Adj a c) (hadj_bc : Q.Adj b c)
    (hnb_a : ∀ y, Q.Adj a y → y = b ∨ y = c)
    (hnb_b : ∀ y, Q.Adj b y → y = a ∨ y = c)
    (hnb_c : ∀ y, Q.Adj c y → y = a ∨ y = b) :
    Nonempty ((⊤ : SimpleGraph (Fin 3)) ⊕g Q.induce {x : V | x ≠ a ∧ x ≠ b ∧ x ≠ c} ≃g Q) := by
  classical
  let S : Set V := {x | x ≠ a ∧ x ≠ b ∧ x ≠ c}
  let g : Fin 3 → V
    | 0 => a
    | 1 => b
    | 2 => c
  let f : Fin 3 ⊕ S → V
    | .inl i => g i
    | .inr x => x.1
  let inv : V → Fin 3 ⊕ S := fun x ↦
    if h0 : x = a then .inl 0
    else if h1 : x = b then .inl 1
    else if h2 : x = c then .inl 2
    else .inr ⟨x, h0, h1, h2⟩
  have hno_cross : ∀ (i : Fin 3) {y : V}, y ≠ a → y ≠ b → y ≠ c → ¬ Q.Adj (g i) y := by
    intro i y hya hyb hyc hy
    fin_cases i
    · exact (hnb_a y hy).elim hyb hyc
    · exact (hnb_b y hy).elim hya hyc
    · exact (hnb_c y hy).elim hya hyb
  refine ⟨⟨⟨f, inv, ?_, ?_⟩, fun {u v} ↦ ?_⟩⟩
  · rintro (i | ⟨x, hx⟩)
    · fin_cases i
      · simp [f, g, inv]
      · simp [f, g, inv, hab.symm]
      · simp [f, g, inv, hac.symm, hbc.symm]
    · simp [f, inv, hx.1, hx.2.1, hx.2.2]
  · intro x
    rcases eq_or_ne x a with rfl | h0
    · simp [inv, f, g]
    rcases eq_or_ne x b with rfl | h1
    · simp [inv, f, g, h0]
    rcases eq_or_ne x c with rfl | h2
    · simp [inv, f, g, h0, h1]
    simp [inv, f, h0, h1, h2]
  · rcases u with i | ⟨x, hx⟩ <;> rcases v with j | ⟨y, hy⟩
    · fin_cases i <;> fin_cases j <;>
        simp [f, g, hadj_ab, hadj_ac, hadj_bc, hadj_ab.symm, hadj_ac.symm, hadj_bc.symm]
    · exact ⟨fun h ↦ (hno_cross i hy.1 hy.2.1 hy.2.2 h).elim, by simp⟩
    · exact ⟨fun h ↦ (hno_cross j hx.1 hx.2.1 hx.2.2 h.symm).elim, by simp⟩
    · simp [f]

private lemma extract_triangle_iso {V : Type*} [Fintype V] [Nonempty V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (hreg : Q.IsRegularOfDegree 2)
    (htri : ∀ {a b c : V}, Q.Adj a b → Q.Adj a c → b ≠ c → Q.Adj b c) :
    ∃ (S : Set V) (_ : Fintype S),
      Fintype.card S = Fintype.card V - 3 ∧
      (∀ [LocallyFinite (Q.induce S)], (Q.induce S).IsRegularOfDegree 2) ∧
      Nonempty ((⊤ : SimpleGraph (Fin 3)) ⊕g Q.induce S ≃g Q) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty V›
  have ha_deg : (Q.neighborFinset a).card = 2 := by
    rw [card_neighborFinset_eq_degree, hreg a]
  obtain ⟨b, c, hbc, hnb_a⟩ := Finset.card_eq_two.mp ha_deg
  have hadj_ab : Q.Adj a b := (mem_neighborFinset _ _ _).mp (hnb_a ▸ mem_insert_self _ _)
  have hadj_ac : Q.Adj a c :=
    (mem_neighborFinset _ _ _).mp (hnb_a ▸ mem_insert_of_mem (mem_singleton_self _))
  have hadj_bc : Q.Adj b c := htri hadj_ab hadj_ac hbc
  have hab : a ≠ b := hadj_ab.ne
  have hac : a ≠ c := hadj_ac.ne
  have hn_a : ∀ y, Q.Adj a y → y = b ∨ y = c :=
    fun _ ↦ adj_mem_pair_of_deg_two hreg hbc hadj_ab hadj_ac
  have hn_b : ∀ y, Q.Adj b y → y = a ∨ y = c :=
    fun _ ↦ adj_mem_pair_of_deg_two hreg hac hadj_ab.symm hadj_bc
  have hn_c : ∀ y, Q.Adj c y → y = a ∨ y = b :=
    fun _ ↦ adj_mem_pair_of_deg_two hreg hab hadj_ac.symm hadj_bc.symm
  let S : Set V := {x | x ≠ a ∧ x ≠ b ∧ x ≠ c}
  have hT_card : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have hS_card : Fintype.card S = Fintype.card V - 3 := by
    rw [Fintype.card_of_subtype (Finset.univ \ {a, b, c}) (by simp [S]),
      card_sdiff_of_subset (subset_univ _), card_univ, hT_card]
  have hS_sub : ∀ x ∈ S, Q.neighborSet x ⊆ S := by
    intro x hx y hy
    rw [mem_neighborSet] at hy
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact (hn_a x hy.symm).elim hx.2.1 hx.2.2
    · rintro rfl; exact (hn_b x hy.symm).elim hx.1 hx.2.2
    · rintro rfl; exact (hn_c x hy.symm).elim hx.1 hx.2.1
  refine ⟨S, inferInstance, hS_card, ?_,
    nonempty_isoSumTopThreeInduce Q hab hac hbc hadj_ab hadj_ac hadj_bc hn_a hn_b hn_c⟩
  intro _ v
  convert (degree_induce_of_neighborSet_subset (hS_sub v.1 v.2)).trans (hreg v.1)

private lemma isRegularOfDegree_two_tri_iso :
    ∀ (n : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      {Q₁ : SimpleGraph V₁} {Q₂ : SimpleGraph V₂} [DecidableRel Q₁.Adj] [DecidableRel Q₂.Adj],
      Fintype.card V₁ = n → Fintype.card V₂ = n →
      Q₁.IsRegularOfDegree 2 → Q₂.IsRegularOfDegree 2 →
      (∀ {a b c : V₁}, Q₁.Adj a b → Q₁.Adj a c → b ≠ c → Q₁.Adj b c) →
      (∀ {a b c : V₂}, Q₂.Adj a b → Q₂.Adj a c → b ≠ c → Q₂.Adj b c) →
      Nonempty (Q₁ ≃g Q₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₁ V₂ _ _ Q₁ Q₂ _ _ hc₁ hc₂ hreg₁ hreg₂ htri₁ htri₂
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp hc₁
      have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp hc₂
      exact ⟨⟨Equiv.equivOfIsEmpty V₁ V₂, fun {a} ↦ isEmptyElim a⟩⟩
    · have : Nonempty V₁ := Fintype.card_pos_iff.mp (hc₁.symm ▸ hn)
      have : Nonempty V₂ := Fintype.card_pos_iff.mp (hc₂.symm ▸ hn)
      have hn3 : 3 ≤ n := by
        obtain ⟨a₁⟩ := ‹Nonempty V₁›
        have hlt := Q₁.degree_lt_card_verts a₁
        rw [hreg₁ a₁, hc₁] at hlt
        omega
      obtain ⟨S₁, _, hS₁_fc, hreg₁', ⟨iso₁⟩⟩ := extract_triangle_iso Q₁ hreg₁ htri₁
      obtain ⟨S₂, _, hS₂_fc, hreg₂', ⟨iso₂⟩⟩ := extract_triangle_iso Q₂ hreg₂ htri₂
      obtain ⟨eS⟩ := ih (n - 3) (by omega) (hS₁_fc.trans (by rw [hc₁]))
        (hS₂_fc.trans (by rw [hc₂])) hreg₁' hreg₂'
        (fun hab hac hbc ↦ htri₁ hab hac (fun h ↦ hbc (Subtype.ext h)))
        (fun hab hac hbc ↦ htri₂ hab hac (fun h ↦ hbc (Subtype.ext h)))
      exact ⟨iso₁.symm.trans ((Iso.sumCongr Iso.refl eS).trans iso₂)⟩

private def isoOfComplIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ᶜ ≃g G₂ᶜ) : G₁ ≃g G₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    by_cases huv : u = v
    · subst huv; simp
    · have hne : e u ≠ e v := fun h ↦ huv (e.injective h)
      have hiff : G₂ᶜ.Adj (e u) (e v) ↔ G₁ᶜ.Adj u v := e.map_rel_iff (a := u) (b := v)
      simp only [compl_adj] at hiff
      exact ⟨fun h ↦ by by_contra h1; exact (hiff.mpr ⟨huv, h1⟩).2 h,
        fun h ↦ by by_contra h2; exact (hiff.mp ⟨hne, h2⟩).2 h⟩

public section

/-- Every three-packing of `3C_3` has complement isomorphic to `3C_3`. -/
theorem compl_iso_twoFactor_three_C3 {V : Type*}
    {H : Fin 3 → SimpleGraph V} (hH : IsThreePacking (twoFactor [3, 3, 3]) H) :
    Nonempty ((packingGraph H)ᶜ ≃g twoFactor [3, 3, 3]) := by
  classical
  have : Finite V := let ⟨e₀⟩ := hH.iso 0; Finite.of_equiv _ e₀.toEquiv
  have := Fintype.ofFinite V
  have hcardV : Fintype.card V = 9 := by
    obtain ⟨e₀⟩ := hH.iso 0
    simpa using Fintype.card_congr e₀.toEquiv.symm
  have hreg_base : (twoFactor [3, 3, 3]).IsRegularOfDegree 2 :=
    twoFactor_isRegularOfDegree_two fun _ hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> omega
  let P := packingGraph H
  have hP_reg : P.IsRegularOfDegree 6 := hH.isRegularOfDegree hreg_base
  have hQ_reg : Pᶜ.IsRegularOfDegree 2 := by simpa [hcardV] using hP_reg.compl
  have hH_deg : ∀ (i : Fin 3) (v : V), (H i).degree v = 2 :=
    fun i v ↦ isThreePacking_factor_degree hreg_base hH i v
  have hH_tri : ∀ (i : Fin 3) {a b c : V},
      (H i).Adj a b → (H i).Adj a c → b ≠ c → (H i).Adj b c := fun i {_ _ _} hab hac hbc ↦ by
    obtain ⟨ei⟩ := hH.iso i
    exact isTriangleClosed_of_iso_three_C3 ei hab hac hbc
  have hQ_tri : ∀ {u v w : V}, Pᶜ.Adj u v → Pᶜ.Adj u w → v ≠ w → Pᶜ.Adj v w := by
    intro u v w huv huw hvw
    rw [compl_adj] at huv huw ⊢
    refine ⟨hvw, fun hP_vw ↦ ?_⟩
    rw [packingGraph_adj] at hP_vw
    obtain ⟨i, hi_vw⟩ := hP_vw
    have hv_deg : ((H i).neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree, hH_deg i v]
    have hw_mem : w ∈ (H i).neighborFinset v := (mem_neighborFinset _ _ _).mpr hi_vw
    have hsub_ne : ((H i).neighborFinset v \ {w}).Nonempty := by
      rw [← Finset.card_pos, card_sdiff_of_subset (singleton_subset_iff.mpr hw_mem), hv_deg,
        card_singleton]
      decide
    obtain ⟨x, hx_mem⟩ := hsub_ne
    rw [mem_sdiff, mem_neighborFinset, mem_singleton] at hx_mem
    obtain ⟨hi_vx, hxw⟩ := hx_mem
    have hi_wx : (H i).Adj w x := hH_tri i hi_vw hi_vx (Ne.symm hxw)
    have hxu : x ≠ u := fun h ↦ huv.2 (packingGraph_adj.mpr ⟨i, h ▸ hi_vx.symm⟩)
    have hxv : x ≠ v := hi_vx.ne'
    let trio : Finset V := {u, v, w}
    have htrio_card : trio.card = 3 := by
      rw [card_insert_of_notMem (by simp [huv.1, huw.1]), card_pair hvw]
    have hP_ux : P.Adj u x := by
      have hdisj_nb : Disjoint (P.neighborFinset u) trio := by
        rw [Finset.disjoint_left]
        intro t ht_nb ht_trio
        rw [mem_neighborFinset] at ht_nb
        simp only [trio, mem_insert, mem_singleton] at ht_trio
        rcases ht_trio with rfl | rfl | rfl
        · exact P.loopless.irrefl _ ht_nb
        · exact huv.2 ht_nb
        · exact huw.2 ht_nb
      have hunion_eq : P.neighborFinset u ∪ trio = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [card_union_of_disjoint hdisj_nb, card_neighborFinset_eq_degree, hP_reg u,
          htrio_card, hcardV]
      have hx_in : x ∈ P.neighborFinset u ∪ trio := hunion_eq ▸ Finset.mem_univ x
      rcases mem_union.mp hx_in with hx_nb | hx_trio
      · exact (mem_neighborFinset _ _ _).mp hx_nb
      · simp only [trio, mem_insert, mem_singleton] at hx_trio
        rcases hx_trio with rfl | rfl | rfl
        · exact (hxu rfl).elim
        · exact (hxv rfl).elim
        · exact (hxw rfl).elim
    rw [packingGraph_adj] at hP_ux
    obtain ⟨j, hj_ux⟩ := hP_ux
    have hji : j ≠ i := fun h ↦
      huv.2 (packingGraph_adj.mpr ⟨j, hH_tri j hj_ux.symm (h ▸ hi_vx.symm) huv.1⟩)
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    let Tu := (H k).neighborFinset u
    let Tv := (H k).neighborFinset v
    let Tw := (H k).neighborFinset w
    have hTu_disj : Disjoint Tu trio := by
      rw [Finset.disjoint_left]
      intro t ht_nb ht_trio
      rw [mem_neighborFinset] at ht_nb
      simp only [trio, mem_insert, mem_singleton] at ht_trio
      rcases ht_trio with rfl | rfl | rfl
      · exact (H k).loopless.irrefl _ ht_nb
      · exact huv.2 (packingGraph_adj.mpr ⟨k, ht_nb⟩)
      · exact huw.2 (packingGraph_adj.mpr ⟨k, ht_nb⟩)
    let R : Finset V := Finset.univ \ (trio ∪ Tu)
    have hR_card : R.card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardV,
        card_union_of_disjoint hTu_disj.symm, htrio_card, card_neighborFinset_eq_degree,
        hH_deg k u]
    have hT_sub : ∀ {y z : V}, u ≠ y → ¬ P.Adj u y →
        (∀ t ∈ trio, t = u ∨ t = y ∨ t = z) →
        (H i).Adj y z → (H k).neighborFinset y ⊆ R := by
      intro y z huy hP_uy htrio hi_yz t ht
      rw [mem_neighborFinset] at ht
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦ ?_⟩
      rcases mem_union.mp hmem with h_trio | h_Tu
      · rcases htrio t h_trio with rfl | rfl | rfl
        · exact hP_uy (packingGraph_adj.mpr ⟨k, ht.symm⟩)
        · exact (H k).loopless.irrefl _ ht
        · exact SimpleGraph.disjoint_left.mp (hH.disjoint hki) _ _ ht hi_yz
      · rw [mem_neighborFinset] at h_Tu
        exact hP_uy (packingGraph_adj.mpr ⟨k, hH_tri k h_Tu.symm ht.symm huy⟩)
    have hTv_sub : Tv ⊆ R := hT_sub huv.1 huv.2
      (fun _ h ↦ by simp only [trio, mem_insert, mem_singleton] at h; exact h) hi_vw
    have hTw_sub : Tw ⊆ R := hT_sub huw.1 huw.2
      (fun _ h ↦ by simp only [trio, mem_insert, mem_singleton] at h; tauto) hi_vw.symm
    have hTvw_disj : Disjoint Tv Tw := by
      rw [Finset.disjoint_left]
      intro t htv htw
      rw [mem_neighborFinset] at htv htw
      exact SimpleGraph.disjoint_left.mp (hH.disjoint hki) _ _
        (hH_tri k htv.symm htw.symm hvw) hi_vw
    have hTvw_eq : Tv ∪ Tw = R := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset hTv_sub hTw_sub) ?_
      rw [card_union_of_disjoint hTvw_disj, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hH_deg k v, hH_deg k w, hR_card]
    have hx_R : x ∈ R := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦ ?_⟩
      rcases mem_union.mp hmem with h_trio | h_Tu
      · simp only [trio, mem_insert, mem_singleton] at h_trio
        rcases h_trio with rfl | rfl | rfl
        · exact hxu rfl
        · exact hxv rfl
        · exact hxw rfl
      · rw [mem_neighborFinset] at h_Tu
        exact SimpleGraph.disjoint_left.mp (hH.disjoint hkj) _ _ h_Tu hj_ux
    rw [← hTvw_eq, mem_union] at hx_R
    rcases hx_R with hx_v | hx_w
    · exact SimpleGraph.disjoint_left.mp (hH.disjoint hki) _ _
        ((mem_neighborFinset _ _ _).mp hx_v) hi_vx
    · exact SimpleGraph.disjoint_left.mp (hH.disjoint hki) _ _
        ((mem_neighborFinset _ _ _).mp hx_w) hi_wx
  exact isRegularOfDegree_two_tri_iso 9 hcardV (by simp) hQ_reg hreg_base
    (fun hab hac hbc ↦ hQ_tri hab hac hbc)
    (fun hab hac hbc ↦ twoFactor_three_C3_tri hab hac hbc)

/-- `3C_3` admits a packing of three copies. -/
theorem hasThreePacking_three_C3 : HasThreePacking (twoFactor [3, 3, 3]) :=
  hasThreePacking_nextGraph 9
    ![1, 2, 0, 4, 5, 3, 7, 8, 6] ![3, 4, 5, 6, 7, 8, 0, 1, 2] ![4, 5, 3, 7, 8, 6, 1, 2, 0]
    (by decide) (by decide) (by decide)
    (twoFactorThreeC3Iso.trans (isoOfEquivNextGraph (W := Fin 3 ⊕ (Fin 3 ⊕ Fin 3))
      (Sum.elim ![0, 1, 2] (Sum.elim ![3, 4, 5] ![6, 7, 8]))
      ![.inl 0, .inl 1, .inl 2, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2),
        .inr (.inr 0), .inr (.inr 1), .inr (.inr 2)]
      (by decide) (by decide) (by decide)))
    (twoFactorThreeC3Iso.trans (isoOfEquivNextGraph (W := Fin 3 ⊕ (Fin 3 ⊕ Fin 3))
      (Sum.elim ![0, 3, 6] (Sum.elim ![1, 4, 7] ![2, 5, 8]))
      ![.inl 0, .inr (.inl 0), .inr (.inr 0), .inl 1, .inr (.inl 1), .inr (.inr 1),
        .inl 2, .inr (.inl 2), .inr (.inr 2)]
      (by decide) (by decide) (by decide)))
    (twoFactorThreeC3Iso.trans (isoOfEquivNextGraph (W := Fin 3 ⊕ (Fin 3 ⊕ Fin 3))
      (Sum.elim ![0, 4, 8] (Sum.elim ![1, 5, 6] ![2, 3, 7]))
      ![.inl 0, .inr (.inl 0), .inr (.inr 0), .inr (.inr 1), .inl 1, .inr (.inl 1),
        .inr (.inl 2), .inr (.inr 2), .inl 2]
      (by decide) (by decide) (by decide)))
    (by decide) (by decide) (by decide)

/-- `3C_3` has a unique packing of three copies. -/
theorem hasUniqueThreePacking_three_C3 : HasUniqueThreePacking (twoFactor [3, 3, 3]) := by
  rw [hasUniqueThreePacking_iff]
  refine ⟨hasThreePacking_three_C3, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨e₁⟩ := compl_iso_twoFactor_three_C3 h₁
  obtain ⟨e₂⟩ := compl_iso_twoFactor_three_C3 h₂
  exact ⟨isoOfComplIso (e₁.trans e₂.symm)⟩

end

end ThreeC3Unique

end Papers.arxiv_2403_11721
