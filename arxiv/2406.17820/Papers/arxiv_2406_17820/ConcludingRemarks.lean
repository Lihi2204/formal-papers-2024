module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ExtremalGraphs
public import Papers.arxiv_2406_17820.HnSpectrum
public import Papers.arxiv_2406_17820.MinDegreeBounds
public import Papers.arxiv_2406_17820.NeighborhoodPartition
public import Papers.arxiv_2406_17820.Preliminaries

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 5: Concluding Remarks and Spectral Condition for `(K₁ ∨ P₄)`-Free Graphs

This module formalizes Theorem 5.1 of Xu and Zhou (`arXiv:2406.17820`,
Section 5, lines 1379–1406) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with joint non-vacuity witnesses across all four congruence classes
modulo `4` (`n ∈ {6, 7, 8, 9}`).

## Main declarations

* `isP4FreeOn_neighborFinset_of_fanFourGraph_free`: every open neighborhood in a
  `(K₁ ∨ P₄)`-free graph is `P₄`-free.
* `adjSpectralRadius_le_fanFourSpectralBound_of_fanFourGraph_free`: **Theorem 5.1**, showing
  `G.adjSpectralRadius ≤ fanFourSpectralBound (Fintype.card V)`
  for every `(K₁ ∨ P₄)`-free graph `G` on `n ≥ 6` vertices, with equality if and only if
  `Nonempty (G ≃g graphHn (Fintype.card V))`.
* `exists_fanFourGraph_free_eq_fanFourSpectralBound_mod_four`: joint non-vacuity witnesses for
  `n ∈ {6, 7, 8, 9}` covering all four residue classes modulo `4`.

## Source correspondence

* Section 5, Theorem 5.1 (`\label{double1}`, lines 1387–1406), citing `[ZP]` for Theorem 5.1
  and `[ZHL]` for `(graphHn n).adjSpectralRadius = fanFourSpectralBound n`
  (`adjSpectralRadius_graphHn`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. `(K₁ ∨ P₄)`-Free Neighborhood Links, Connectedness Reduction & Degree Caps -/

private lemma not_fanFourGraph_of_five {V : Type*} {G : SimpleGraph V}
    (hG : fanFourGraph.Free G) {u a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (eua : G.Adj u a) (eub : G.Adj u b) (euc : G.Adj u c) (eud : G.Adj u d)
    (eab : G.Adj a b) (ebc : G.Adj b c) (ecd : G.Adj c d) : False := by
  let f : Unit ⊕ Fin 4 → V
    | .inl () => u | .inr 0 => a | .inr 1 => b | .inr 2 => c | .inr 3 => d
  have hinj : Function.Injective f := by
    rintro (⟨⟩ | i) (⟨⟩ | j) h
    · rfl
    · fin_cases j <;>
        first | exact absurd h eua.ne | exact absurd h eub.ne |
          exact absurd h euc.ne | exact absurd h eud.ne
    · fin_cases i <;>
        first | exact absurd h eua.ne.symm | exact absurd h eub.ne.symm |
          exact absurd h euc.ne.symm | exact absurd h eud.ne.symm
    · fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h eab.ne | exact absurd h hac | exact absurd h had |
          exact absurd h eab.ne.symm | exact absurd h ebc.ne | exact absurd h hbd |
          exact absurd h hac.symm | exact absurd h ebc.ne.symm | exact absurd h ecd.ne |
          exact absurd h had.symm | exact absurd h hbd.symm | exact absurd h ecd.ne.symm
  have hmap : ∀ ⦃x y : Unit ⊕ Fin 4⦄, fanFourGraph.Adj x y → G.Adj (f x) (f y) := by
    rintro (⟨⟩ | i) (⟨⟩ | j) hxy
    · exact absurd hxy (fanFourGraph_adj_inl_inl () ())
    · fin_cases j; exacts [eua, eub, euc, eud]
    · fin_cases i; exacts [eua.symm, eub.symm, euc.symm, eud.symm]
    · rw [fanFourGraph_adj_inr_inr, pathGraph_adj] at hxy
      fin_cases i <;> fin_cases j <;> (try exact absurd hxy (by decide))
      exacts [eab, eab.symm, ebc, ebc.symm, ecd, ecd.symm]
  exact hG ⟨⟨⟨f, fun h ↦ hmap h⟩, hinj⟩⟩

/-- Every open neighborhood `G.neighborFinset u` in a `(K₁ ∨ P₄)`-free graph is `P₄`-free. -/
theorem isP4FreeOn_neighborFinset_of_fanFourGraph_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G) (u : V) :
    IsP4FreeOn G (G.neighborFinset u) := by
  rw [isP4FreeOn_iff]
  rintro a ha b hb c hc d hd hpw ⟨hab, hbc, hcd⟩
  rw [mem_neighborFinset] at ha hb hc hd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  exact not_fanFourGraph_of_five hG hpw.1.2.1 hpw.1.2.2 hpw.2.1.2 ha hb hc hd hab hbc hcd

private def fanFourCycleWalk : fanFourGraph.Walk (Sum.inl ()) (Sum.inl ()) :=
  .cons (fanFourGraph_adj_inl_inr () 0) <|
    .cons ((fanFourGraph_adj_inr_inr 0 1).mpr (by simp [pathGraph_adj])) <|
    .cons ((fanFourGraph_adj_inr_inr 1 2).mpr (by simp [pathGraph_adj])) <|
    .cons ((fanFourGraph_adj_inr_inr 2 3).mpr (by simp [pathGraph_adj])) <|
    .cons (fanFourGraph_adj_inr_inl 3 ()) .nil

private lemma fanFourCycleWalk_isCycle : fanFourCycleWalk.IsCycle := by
  refine ⟨⟨?_, by rintro ⟨⟩⟩, ?_⟩
  · rw [Walk.isTrail_def]
    change ([s(Sum.inl (), Sum.inr 0), s(Sum.inr 0, Sum.inr 1), s(Sum.inr 1, Sum.inr 2),
      s(Sum.inr 2, Sum.inr 3), s(Sum.inr 3, Sum.inl ())] : List (Sym2 (Unit ⊕ Fin 4))).Nodup
    decide
  · change [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inl ()].Nodup; decide

private lemma mem_fanFourCycleWalk_support (v : Unit ⊕ Fin 4) : v ∈ fanFourCycleWalk.support := by
  rcases v with ⟨⟩ | k; · exact List.mem_cons_self
  · fin_cases k <;> simp [fanFourCycleWalk]

private lemma connected_of_max_fanFourGraph_free {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      fanFourGraph.Free H → @adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius) :
    G.Connected := by
  classical
  by_contra hnot
  let r : V := Classical.arbitrary V
  let c₀ := G.connectedComponentMk r
  let rep : G.ConnectedComponent → V := fun c ↦ (Quot.exists_rep c).choose
  have hrep : ∀ c, G.connectedComponentMk (rep c) = c := fun c ↦ (Quot.exists_rep c).choose_spec
  let bridges : SimpleGraph V :=
    { Adj := fun x y ↦ (x = r ∧ ∃ c ≠ c₀, y = rep c) ∨ (y = r ∧ ∃ c ≠ c₀, x = rep c)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, c, hc, hrc⟩ | ⟨rfl, c, hc, hrc⟩ <;>
          exact hc ((hrep c).symm.trans (congrArg G.connectedComponentMk hrc.symm))⟩ }
  let G' : SimpleGraph V := G ⊔ bridges
  have hG_lt : G < G' := lt_of_le_of_ne le_sup_left fun heq ↦ by
    obtain ⟨z, hz⟩ : ∃ z : V, ¬ G.Reachable r z := by
      by_contra! hall; exact hnot (G.connected_iff_exists_forall_reachable.mpr ⟨r, hall⟩)
    have hcz : G.connectedComponentMk z ≠ c₀ := fun h ↦ hz (ConnectedComponent.eq.mp h.symm)
    have hadj_b : G'.Adj r (rep (G.connectedComponentMk z)) := Or.inr (Or.inl ⟨rfl, _, hcz, rfl⟩)
    rw [← heq] at hadj_b
    exact hcz
      ((hrep _).symm.trans (ConnectedComponent.connectedComponentMk_eq_of_adj hadj_b).symm)
  have hG'_conn : G'.Connected := G'.connected_iff_exists_forall_reachable.mpr ⟨r, fun x ↦ by
    by_cases hcx : G.connectedComponentMk x = c₀
    · exact (ConnectedComponent.eq.mp hcx.symm).mono le_sup_left
    · exact (Adj.reachable (G := G') (Or.inr (Or.inl ⟨rfl, _, hcx, rfl⟩))).trans
        ((ConnectedComponent.eq.mp (hrep _)).mono le_sup_left)⟩
  have hG'_free : fanFourGraph.Free G' := fun ⟨f⟩ ↦ by
    let p := fanFourCycleWalk.map f.toHom
    have hp : p.IsCycle := fanFourCycleWalk_isCycle.map f.injective
    have hno_b : ∀ x ∈ p.support, ∀ y ∈ p.support, ¬ bridges.Adj x y := fun x hx y hy hbr ↦ by
      have hsplit : ∀ c ≠ c₀, (∀ z ∈ p.support, G.connectedComponentMk z ≠ c) ∨
          (∀ z ∈ p.support, G.connectedComponentMk z = c) := fun c hc ↦
        cycle_support_subset_of_at_most_one_bridge
          (A := {z : V | G.connectedComponentMk z ≠ c})
          (B := {z : V | G.connectedComponentMk z = c})
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2) (fun z ↦ ne_or_eq _ c) r (rep c)
          (fun {a b} hadj ↦ by
            rcases hadj with ha | hb
            · have heq := ConnectedComponent.connectedComponentMk_eq_of_adj ha
              exact if hac : G.connectedComponentMk a = c then
                Or.inr (Or.inl ⟨hac, heq.symm.trans hac⟩)
              else Or.inl ⟨hac, fun h ↦ hac (heq.trans h)⟩
            · rcases hb with ⟨rfl, c', _, rfl⟩ | ⟨rfl, c', _, rfl⟩
              · exact if hc' : c' = c then Or.inr (Or.inr (hc' ▸ rfl))
                  else Or.inl ⟨hc.symm, fun h ↦ hc' ((hrep c').symm.trans h)⟩
              · exact if hc' : c' = c then Or.inr (Or.inr (hc' ▸ Sym2.eq_swap))
                  else Or.inl ⟨fun h ↦ hc' ((hrep c').symm.trans h), hc.symm⟩) hp
      rcases hbr with ⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩
      · exact (hsplit c hc).elim (fun hA ↦ hA (rep c) hy (hrep c)) (fun hB ↦ hc.symm (hB r hx))
      · exact (hsplit c hc).elim (fun hA ↦ hA (rep c) hx (hrep c)) (fun hB ↦ hc.symm (hB r hy))
    have hmapG : ∀ ⦃u v : Unit ⊕ Fin 4⦄, fanFourGraph.Adj u v → G.Adj (f u) (f v) := fun u v huv ↦
      (f.toHom.map_adj huv).resolve_right (hno_b (f u)
        (Walk.support_map _ _ ▸ List.mem_map_of_mem (mem_fanFourCycleWalk_support u))
        (f v) (Walk.support_map _ _ ▸ List.mem_map_of_mem (mem_fanFourCycleWalk_support v)))
    exact hG ⟨⟨⟨f, fun h ↦ hmapG h⟩, f.injective⟩⟩
  exact absurd (hmax G' inferInstance hG'_free)
    (not_le_of_gt (hG'_conn.adjSpectralRadius_lt_of_lt_right hG_lt))

private lemma not_adj_both_of_triangle_in_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u : V}
    {v₁ v₂ v₃ w : V} (hv₁ : v₁ ∈ G.neighborFinset u) (hv₂ : v₂ ∈ G.neighborFinset u)
    (hv₃ : v₃ ∈ G.neighborFinset u) (hw : w ∈ univ \ insert u (G.neighborFinset u))
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h13 : G.Adj v₁ v₃) :
    ¬ (G.Adj w v₁ ∧ G.Adj w v₂) := by
  rintro ⟨hw1, hw2⟩
  have hu1 := (G.mem_neighborFinset u v₁).mp hv₁; have hu2 := (G.mem_neighborFinset u v₂).mp hv₂
  have hu3 := (G.mem_neighborFinset u v₃).mp hv₃
  have hwu : u ≠ w := fun h ↦ (mem_sdiff.mp hw).2 (h ▸ mem_insert_self u _)
  have hw3 : v₃ ≠ w := fun h ↦ (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hv₃))
  exact not_fanFourGraph_of_five hG hu2.ne hwu hw3 hu1.symm h13 h12 hw1.symm hu3 h23.symm hw2.symm

private lemma not_adj_center_and_leaf_of_partX2Center {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u c l w : V}
    (hc : c ∈ partX2Center G (G.neighborFinset u)) (hl : l ∈ G.neighborFinset u)
    (hcl : G.Adj c l) (hw : w ∈ univ \ insert u (G.neighborFinset u)) :
    ¬ (G.Adj w c ∧ G.Adj w l) := by
  rintro ⟨hwc, hwl⟩
  set X := G.neighborFinset u
  have hcX : c ∈ X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hc).1).1
  have hdeg : 2 ≤ degIn G X c := (mem_partX2Center_iff.mp hc).2
  obtain ⟨l', hl'⟩ := card_pos.mp (show 0 < ((X.filter (G.Adj c)).erase l).card by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hl, hcl⟩), ← degIn_apply]; omega)
  obtain ⟨hl'l, hmem'⟩ := mem_erase.mp hl'; obtain ⟨hl'X, hcl'⟩ := mem_filter.mp hmem'
  have hwu : w ≠ u := fun h ↦ (mem_sdiff.mp hw).2 (h.symm ▸ mem_insert_self u _)
  have hwl' : w ≠ l' := fun h ↦ (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hl'X))
  exact not_fanFourGraph_of_five hG hwu hwl' hl'l.symm hwc.symm hcl
    ((G.mem_neighborFinset u c).mp hcX).symm hcl' hwl ((G.mem_neighborFinset u l).mp hl).symm
    ((G.mem_neighborFinset u l').mp hl'X)

private lemma crossEdgeCount_partX3_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u : V} (S : Finset V)
    (hSY : S ⊆ univ \ insert u (G.neighborFinset u)) :
    crossEdgeCount G (partX3 G (G.neighborFinset u)) S ≤
      ((partX3 G (G.neighborFinset u)).card / 3) * S.card := by
  set X := G.neighborFinset u
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_fanFourGraph_free hG u
  let tri : V → Finset V := fun v ↦ insert v (X.filter (G.Adj v))
  have htri_eq : ∀ v ∈ partX3 G X, ∀ w ∈ tri v, tri w = tri v ∧ w ∈ partX3 G X := by
    intro v hv w hw
    obtain ⟨a, ha3, b, hb3, _, _, hfv, hfa, hfb⟩ := exists_triangle_of_mem_partX3 hP4 hv
    simp only [tri, hfv, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨rfl, hv⟩
    · exact ⟨by ext z; simp [tri, hfv, hfa]; tauto, ha3⟩
    · exact ⟨by ext z; simp [tri, hfv, hfb]; tauto, hb3⟩
  let Ts := (partX3 G X).image tri
  have hbiU : Ts.biUnion id = partX3 G X := by
    ext w; simp only [Ts, mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hw⟩ ↦ (htri_eq v hv w hw).2,
      fun hw ↦ ⟨tri w, ⟨w, hw, rfl⟩, mem_insert_self _ _⟩⟩
  have hdisj : Set.PairwiseDisjoint (Ts : Set (Finset V)) id := fun T₁ h₁ T₂ h₂ hne ↦
    disjoint_left.mpr fun w hw1 hw2 ↦ hne <| by
      obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp h₁
      obtain ⟨v₂, hv₂, rfl⟩ := mem_image.mp h₂
      exact (htri_eq v₁ hv₁ w hw1).1.symm.trans (htri_eq v₂ hv₂ w hw2).1
  have hTscard : 3 * Ts.card = (partX3 G X).card := by
    conv_rhs => rw [← hbiU, card_biUnion hdisj]
    have hcard3 : ∀ T ∈ Ts, T.card = 3 := fun T hT ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hT
      rw [card_insert_of_notMem (by simp), ← degIn_apply, (mem_partX3_iff.mp hv).2.1]
    simp only [id_eq]
    rw [sum_congr rfl fun T hT ↦ hcard3 T hT, sum_const, smul_eq_mul, mul_comm]
  have hdiv : (partX3 G X).card / 3 = Ts.card := by omega
  rw [hdiv, crossEdgeCount_eq_sum_degIn_right, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun w hwS ↦ ?_
  have hwY := hSY hwS
  have hfilt_biU : (Ts.biUnion id).filter (G.Adj w) = Ts.biUnion fun T ↦ T.filter (G.Adj w) := by
    ext z; simp only [mem_filter, mem_biUnion, id_eq]; tauto
  have hdisj_f : Set.PairwiseDisjoint (Ts : Set (Finset V)) fun T ↦ T.filter (G.Adj w) :=
    fun T₁ h₁ T₂ h₂ hne ↦ (hdisj h₁ h₂ hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [degIn_apply, ← hbiU, hfilt_biU, card_biUnion hdisj_f]
  refine (sum_le_sum fun T hT ↦ card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_).trans (by simp)
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hT
  obtain ⟨a, ha3, b, hb3, _, hfab, hfv, _, _⟩ := exists_triangle_of_mem_partX3 hP4 hv
  have hvX := (mem_partX3_iff.mp hv).1; have haX := (mem_partX3_iff.mp ha3).1
  have hbX := (mem_partX3_iff.mp hb3).1
  have hva : G.Adj v a := (mem_filter.mp (hfv ▸ mem_insert_self a {b})).2
  have hvb : G.Adj v b := (mem_filter.mp (hfv ▸ mem_insert_of_mem (mem_singleton_self b))).2
  obtain ⟨hx₁T, hwx₁⟩ := mem_filter.mp hx₁
  obtain ⟨hx₂T, hwx₂⟩ := mem_filter.mp hx₂
  by_contra hne
  have hp : ∀ x ∈ ({v, a, b} : Finset V), ∀ y ∈ ({v, a, b} : Finset V),
      x ≠ y → G.Adj w x → G.Adj w y → False := by
    have na : ∀ {p q r : V}, p ∈ X → q ∈ X → r ∈ X → G.Adj p q → G.Adj q r → G.Adj p r →
        G.Adj w p → G.Adj w q → False := fun hp hq hr hpq hqr hpr hwp hwq ↦
      not_adj_both_of_triangle_in_neighborFinset hG hp hq hr hwY hpq hqr hpr ⟨hwp, hwq⟩
    intro x hx y hy hxy hwx hwy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [hxy rfl, na hvX haX hbX hva hfab hvb hwx hwy,
      na hvX hbX haX hvb hfab.symm hva hwx hwy, na hvX haX hbX hva hfab hvb hwy hwx, hxy rfl,
      na haX hbX hvX hfab hvb.symm hva.symm hwx hwy, na hvX hbX haX hvb hfab.symm hva hwy hwx,
      na haX hbX hvX hfab hvb.symm hva.symm hwy hwx, hxy rfl]
  exact hp x₁ (by simpa only [tri, hfv] using hx₁T) x₂ (by simpa only [tri, hfv] using hx₂T)
    hne hwx₁ hwx₂

private lemma degIn_partX2_le_of_mem_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u w : V}
    (hw : w ∈ univ \ insert u (G.neighborFinset u)) :
    degIn G (partX2 G (G.neighborFinset u)) w ≤
      (partX2 G (G.neighborFinset u)).card - (partX2Center G (G.neighborFinset u)).card := by
  let X := G.neighborFinset u
  change degIn G (partX2 G X) w ≤ (partX2 G X).card - (partX2Center G X).card
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_fanFourGraph_free hG u
  have hex : ∀ c ∈ partX2Center G X, ∃ l ∈ X, G.Adj c l := fun c hc ↦ by
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < (X.filter (G.Adj c)).card by
      rw [← degIn_apply]; have := (mem_partX2Center_iff.mp hc).2; omega)
    exact ⟨l, mem_filter.mp hl⟩
  let f : V → V := fun c ↦
    if h : c ∈ partX2Center G X ∧ G.Adj w c then (hex c h.1).choose else c
  have hf_mem : ∀ c ∈ partX2Center G X, f c ∈ (partX2 G X).filter (fun z ↦ ¬ G.Adj w z) := by
    intro c hc; dsimp [f]; split_ifs with h
    · obtain ⟨hlX, hcl⟩ := (hex c hc).choose_spec
      exact mem_filter.mpr ⟨(mem_sdiff.mp
        (mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hc hlX hcl)).1,
        fun hwl ↦ not_adj_center_and_leaf_of_partX2Center hG hc hlX hcl hw ⟨h.2, hwl⟩⟩
    · exact mem_filter.mpr ⟨(mem_partX2Center_iff.mp hc).1, fun hwc ↦ h ⟨hc, hwc⟩⟩
  have hf_inj : Set.InjOn f (partX2Center G X : Set V) := by
    intro c₁ hc₁ c₂ hc₂ heq; dsimp [f] at heq; split_ifs at heq with h₁ h₂ h₂
    · obtain ⟨hl₁X, hcl₁⟩ := (hex c₁ hc₁).choose_spec
      obtain ⟨hl₂X, hcl₂⟩ := (hex c₂ hc₂).choose_spec
      have hsd := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hc₁ hl₁X hcl₁
      exact (degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hsd).2.unique
        ⟨hc₁, hcl₁.symm⟩ ⟨hc₂, heq ▸ hcl₂.symm⟩
    · obtain ⟨hl₁X, hcl₁⟩ := (hex c₁ hc₁).choose_spec
      exact absurd (heq ▸ hc₂)
        (mem_sdiff.mp (mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hc₁ hl₁X hcl₁)).2
    · obtain ⟨hl₂X, hcl₂⟩ := (hex c₂ hc₂).choose_spec
      exact absurd (heq.symm ▸ hc₁)
        (mem_sdiff.mp (mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hc₂ hl₂X hcl₂)).2
    · exact heq
  have hle := card_le_card_of_injOn f hf_mem hf_inj
  have hsplit := card_filter_add_card_filter_not (s := partX2 G X) (p := G.Adj w)
  rw [degIn_apply]; omega

private lemma degIn_X_le_of_mem_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u w : V}
    (hw : w ∈ univ \ insert u (G.neighborFinset u)) :
    degIn G (G.neighborFinset u) w ≤
      (G.neighborFinset u).card - (partX2Center G (G.neighborFinset u)).card -
        2 * ((partX3 G (G.neighborFinset u)).card / 3) := by
  let X := G.neighborFinset u
  change degIn G X w ≤ X.card - (partX2Center G X).card - 2 * ((partX3 G X).card / 3)
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_fanFourGraph_free hG u
  obtain ⟨_, d03, d13, d2⟩ := disjoint_partX G X
  have d01_2 : Disjoint (partX0 G X ∪ partX1 G X) (partX2 G X) := d2.mono_left subset_union_left
  have hdisj_3 : Disjoint (partX0 G X ∪ partX1 G X ∪ partX2 G X) (partX3 G X) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d03, d13⟩,
      d2.symm.mono_right subset_union_right⟩
  have hu : (partX0 G X ∪ partX1 G X ∪ partX2 G X) ∪ partX3 G X = X := partX_union_eq G X
  have hdeg_split : degIn G X w =
      degIn G (partX0 G X ∪ partX1 G X) w + degIn G (partX2 G X) w + degIn G (partX3 G X) w := by
    conv_lhs => rw [← hu]
    rw [degIn_union_disjoint G hdisj_3, degIn_union_disjoint G d01_2]
  have hcard_split : X.card =
      (partX0 G X ∪ partX1 G X).card + (partX2 G X).card + (partX3 G X).card := by
    conv_lhs => rw [← hu]
    rw [card_union_of_disjoint hdisj_3, card_union_of_disjoint d01_2]
  have h01 : degIn G (partX0 G X ∪ partX1 G X) w ≤ (partX0 G X ∪ partX1 G X).card := by
    rw [degIn_apply]; exact card_filter_le _ _
  have h2 : degIn G (partX2 G X) w ≤ (partX2 G X).card - (partX2Center G X).card :=
    degIn_partX2_le_of_mem_Y hG hw
  have h3 : degIn G (partX3 G X) w ≤ (partX3 G X).card / 3 := by
    have hce := crossEdgeCount_partX3_le hG {w} (singleton_subset_iff.mpr hw)
    rw [crossEdgeCount_eq_sum_degIn_right, sum_singleton, card_singleton, mul_one] at hce
    exact hce
  obtain ⟨t, ht⟩ := three_dvd_card_partX3 hP4
  have hdiv3 : (partX3 G X).card / 3 = t := by rw [ht]; omega
  have h2le := Finset.card_le_card (s := partX2Center G X) (t := partX2 G X)
    fun _ hx ↦ (mem_partX2Center_iff.mp hx).1
  omega

private lemma sum_degIn_X_le_of_partX3_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u : V}
    (hX3 : partX3 G (G.neighborFinset u) = ∅) {S : Finset V}
    (hS : S ⊆ univ \ insert u (G.neighborFinset u)) :
    S.sum (degIn G (G.neighborFinset u)) ≤
      ((G.neighborFinset u).card - (partX2Center G (G.neighborFinset u)).card) * S.card := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy ↦ ?_
  have hdeg := degIn_X_le_of_mem_Y hG (hS hy); rw [hX3, card_empty] at hdeg; omega

/-! ### 2. Neighborhood-Sum Bounds and Triangle Exclusion (`partX3 = ∅`) -/

private lemma card_u_X_Y_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) :
    Fintype.card V = 1 + (G.neighborFinset u).card +
      (univ \ insert u (G.neighborFinset u)).card := by
  have hcard : (insert u (G.neighborFinset u)).card = 1 + (G.neighborFinset u).card := by
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self u)]; omega
  have htot := card_sdiff_add_card_eq_card (subset_univ (insert u (G.neighborFinset u)))
  rw [card_univ, hcard] at htot; omega

private lemma four_mul_nat_mul_add_two_div_four_ge (n : ℕ) :
    (n : ℤ) ^ 2 + 2 * (n : ℤ) - 3 ≤ 4 * ((n * (n + 2) / 4 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (k + k + 2) = 4 * (k * (k + 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]; push_cast; linarith
  · have : (2 * k + 1) * (2 * k + 1 + 2) = 4 * (k * (k + 2)) + 3 := by ring
    rw [this, Nat.mul_add_div (by omega : 0 < 4)]; push_cast; linarith

private lemma neighborhood_sum_nonneg_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G) (u : V) :
    let X := G.neighborFinset u
    let Xnon := partX0 G X ∪ partX1 G X ∪ partX2 G X
    X.card + 2 * inducedEdgeCount G X =
      (Xnon.card + (partX1 G X).card + 2 * ((partX2 G X).card - (partX2Center G X).card)) +
        9 * ((partX3 G X).card / 3) ∧
      (1 ≤ Xnon.card →
        Xnon.card + (partX1 G X).card + 2 * ((partX2 G X).card - (partX2Center G X).card) ≤
          3 * Xnon.card - 2) := by
  intro X Xnon
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_fanFourGraph_free hG u
  obtain ⟨d01, _, _, d2⟩ := disjoint_partX G X
  have d01_2 : Disjoint (partX0 G X ∪ partX1 G X) (partX2 G X) := d2.mono_left subset_union_left
  have hXnon : Xnon.card = (partX0 G X).card + (partX1 G X).card + (partX2 G X).card := by
    dsimp [Xnon]; rw [card_union_of_disjoint d01_2, card_union_of_disjoint d01]
  have hsum := sum_degIn_eq_partX hP4; have hcardX := card_eq_sum_card_partX G X
  have h2e : 2 * inducedEdgeCount G X = ∑ v ∈ X, degIn G X v :=
    two_mul_inducedEdgeCount_eq_sum_degIn G X
  obtain ⟨t, ht⟩ := three_dvd_card_partX3 hP4
  have hdiv3 : (partX3 G X).card / 3 = t := by rw [ht]; omega
  refine ⟨by rw [h2e, hsum, hcardX, hXnon, hdiv3, ht]; omega, fun hne ↦ ?_⟩
  have h21 : 2 ∣ (partX1 G X).card := two_dvd_card_partX1 G X
  have h32 := three_mul_card_partX2Center_le_card_partX2 hP4
  rcases Nat.eq_zero_or_pos (partX2Center G X).card with h20 | h2pos
  · have h2e' : (partX2 G X).card = 0 := by
      by_contra hnz
      have h0 : partX2Center G X = ∅ := card_eq_zero.mp h20
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hnz)
      obtain ⟨_, c, ⟨hc, _⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
        (mem_sdiff.mpr ⟨hw, h0 ▸ notMem_empty w⟩)
      exact (h0 ▸ notMem_empty c) hc
    obtain ⟨m, hm⟩ := h21; omega
  · omega

private lemma ofNat_le_sub_mul_sub {m a b c₁ c₂ d f : ℕ}
    (h : m ≤ a - b + (c₁ - c₂) * (d - 1 - f))
    (hb : b ≤ a) (hc : c₂ ≤ c₁) (hf : f ≤ d - 1) (hd : 1 ≤ d) :
    (m : ℤ) ≤ (a : ℤ) - b + ((c₁ : ℤ) - c₂) * ((d : ℤ) - 1 - f) := by
  have hcast : ((a - b + (c₁ - c₂) * (d - 1 - f) : ℕ) : ℤ) =
      (a : ℤ) - b + ((c₁ : ℤ) - c₂) * ((d : ℤ) - 1 - f) := by zify [hb, hc, hf, hd]
  exact hcast ▸ Int.ofNat_le.mpr h

private lemma neighborhood_partX3_empty_facts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u : V}
    (hX3 : partX3 G (G.neighborFinset u) = ∅)
    (hm : Fintype.card V * (Fintype.card V + 2) / 4 ≤
      (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
        crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u))) :
    let X := G.neighborFinset u
    let Y := univ \ insert u X
    IsP4FreeOn G X ∧
      X.card + 2 * inducedEdgeCount G X + 2 * (partX0 G X).card + (partX1 G X).card +
        2 * (partX2Center G X).card = 3 * X.card ∧
      X.card = (partX0 G X).card + (partX1 G X).card + (partX2 G X).card + (partX3 G X).card ∧
      (partX3 G X).card = 0 ∧ Fintype.card V = 1 + X.card + Y.card ∧
      (Fintype.card V : ℤ) ^ 2 + 2 * (Fintype.card V : ℤ) - 3 ≤
        4 * ((X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y : ℕ) : ℤ) := by
  intro X Y
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_fanFourGraph_free hG u
  have h2e := two_mul_inducedEdgeCount_eq_sum_degIn G X
  have hsum := sum_degIn_eq_partX hP4; have hcard := card_eq_sum_card_partX G X
  have hX3c : (partX3 G X).card = 0 := by rw [hX3, card_empty]
  have h32 := three_mul_card_partX2Center_le_card_partX2 hP4
  have h_uXY : Fintype.card V = 1 + X.card + Y.card := card_u_X_Y_eq u
  refine ⟨hP4, by omega, hcard, hX3c, h_uXY, ?_⟩
  linarith [four_mul_nat_mul_add_two_div_four_ge (Fintype.card V),
    show ((Fintype.card V * (Fintype.card V + 2) / 4 : ℕ) : ℤ) ≤
      (X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y : ℕ) by exact_mod_cast hm]

private lemma neighborhood_bound_le_of_fanFourSpectralBound_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hspec : fanFourSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius)
    {x : V → ℝ} {u : V} (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hxu : 0 < x u) (hx_max : ∀ v, x v ≤ x u) :
    let n := Fintype.card V
    let X := G.neighborFinset u
    let Y := univ \ insert u X
    let m := X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y
    n * (n + 2) / 4 ≤ m ∧ (n = 8 → 21 ≤ m) ∧
      (n % 2 = 1 → ((n + 1) / 2) ^ 2 ≤ m) ∧
      (n % 4 = 0 → n * (n + 2) / 4 + 1 ≤ m) := by
  intro n X Y m
  have hmR : G.adjSpectralRadius ^ 2 ≤ (m : ℝ) := by
    have h := adjSpectralRadius_sq_le_neighborhood_bound hx_eig hxu hx_max
    simpa [m, X, Y, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  obtain ⟨hm1, hm8⟩ := nat_mul_add_two_div_four_le_of_fanFourSpectralBound_sq_le hn hspec hmR
  have hb_pos : 0 < fanFourSpectralBound n :=
    lt_trans (by positivity : (0 : ℝ) < (n : ℝ) / 2) (div_two_lt_fanFourSpectralBound hn)
  have hsq_le : (fanFourSpectralBound n) ^ 2 ≤ (m : ℝ) :=
    (pow_le_pow_left₀ hb_pos.le hspec 2).trans hmR
  have hm_odd : n % 2 = 1 → ((n + 1) / 2) ^ 2 ≤ m := by
    intro hodd
    have hfb := one_add_div_two_le_fanFourSpectralBound_of_not_mod_four_eq_two (n := n) (by omega)
    have hcast : ((((n + 1) / 2 : ℕ) : ℝ)) = ((n : ℝ) + 1) / 2 := by
      have h : (((n + 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) + 1 := by
        exact_mod_cast (by omega : (n + 1) / 2 * 2 = n + 1)
      linarith
    exact_mod_cast (pow_le_pow_left₀ (by positivity) (hcast ▸ hfb) 2).trans hsq_le
  have hm_mod0 : n % 4 = 0 → n * (n + 2) / 4 + 1 ≤ m := by
    intro h0
    have hfb : fanFourSpectralBound n = (1 + Real.sqrt ((n : ℝ) ^ 2 + 1)) / 2 := by
      rw [fanFourSpectralBound_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega)]
    rw [hfb] at hsq_le
    have hrt : (n : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 1) :=
      (Real.sqrt_sq (Nat.cast_nonneg n)).symm.trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
    have hsq65 : Real.sqrt ((n : ℝ) ^ 2 + 1) ^ 2 = (n : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have h4d : 4 * (n * (n + 2) / 4) = n * (n + 2) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _)
    have hlt_real : (n : ℝ) * (n + 2) + 2 < 4 * (m : ℝ) := by nlinarith only [hsq_le, hrt, hsq65]
    have hlt_nat : n * (n + 2) + 2 < 4 * m := by exact_mod_cast hlt_real
    omega
  exact ⟨hm1, hm8, hm_odd, hm_mod0⟩

private lemma injective_vecCons {V : Type*} {n : ℕ} {x : V} {f : Fin n → V}
    (hx : ∀ j : Fin n, x ≠ f j) (hf : Function.Injective f) :
    Function.Injective (Matrix.vecCons x f) := by
  intro i j hij; induction i using Fin.cases with
  | zero => induction j using Fin.cases with | zero => rfl | succ j => exact absurd hij (hx j)
  | succ i => induction j using Fin.cases with
    | zero => exact absurd hij.symm (hx i) | succ j => exact congrArg Fin.succ (hf hij)

private lemma vecCons_ne_forall {V : Type*} {n : ℕ} {x y : V} {f : Fin n → V} (hxy : x ≠ y)
    (hf : ∀ j : Fin n, x ≠ f j) : ∀ j : Fin (n + 1), x ≠ Matrix.vecCons y f j :=
  Fin.forall_fin_succ.mpr ⟨by simpa using hxy, by simpa using hf⟩

private lemma fin6_inj {V : Type*} {a₀ a₁ a₂ a₃ a₄ a₅ : V} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂)
    (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄) (h05 : a₀ ≠ a₅) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃)
    (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅)
    (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h45 : a₄ ≠ a₅) :
    Function.Injective ![a₀, a₁, a₂, a₃, a₄, a₅] :=
  injective_vecCons (vecCons_ne_forall h01 <| vecCons_ne_forall h02 <| vecCons_ne_forall h03 <|
    vecCons_ne_forall h04 <| vecCons_ne_forall h05 fun j ↦ j.elim0) <|
  injective_vecCons (vecCons_ne_forall h12 <| vecCons_ne_forall h13 <| vecCons_ne_forall h14 <|
    vecCons_ne_forall h15 fun j ↦ j.elim0) <|
  injective_vecCons (vecCons_ne_forall h23 <| vecCons_ne_forall h24 <|
    vecCons_ne_forall h25 fun j ↦ j.elim0) <|
  injective_vecCons (vecCons_ne_forall h34 <| vecCons_ne_forall h35 fun j ↦ j.elim0) <|
  injective_vecCons (vecCons_ne_forall h45 fun j ↦ j.elim0) (Function.injective_of_subsingleton _)

private lemma fin7_inj {V : Type*} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : V} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂)
    (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄) (h05 : a₀ ≠ a₅) (h06 : a₀ ≠ a₆) (h12 : a₁ ≠ a₂)
    (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅) (h16 : a₁ ≠ a₆) (h23 : a₂ ≠ a₃)
    (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅) (h26 : a₂ ≠ a₆) (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅)
    (h36 : a₃ ≠ a₆) (h45 : a₄ ≠ a₅) (h46 : a₄ ≠ a₆) (h56 : a₅ ≠ a₆) :
    Function.Injective ![a₀, a₁, a₂, a₃, a₄, a₅, a₆] :=
  injective_vecCons (vecCons_ne_forall h01 <| vecCons_ne_forall h02 <| vecCons_ne_forall h03 <|
    vecCons_ne_forall h04 <| vecCons_ne_forall h05 <| vecCons_ne_forall h06 fun j ↦ j.elim0) <|
  fin6_inj h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56

private lemma card_sdiff_triangle {V : Type*} [DecidableEq V] {X : Finset V} {a b c : V}
    (hsub : ({a, b, c} : Finset V) ⊆ X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (X \ {a, b, c}).card = X.card - 3 := by
  rw [card_sdiff, inter_eq_left.mpr hsub, card_insert_of_notMem (by simp [hab, hac]),
    card_pair hbc]

private lemma triangle_mem_sdiff_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {p q r x : V} (hfp : X.filter (G.Adj p) = {q, r})
    (hfq : X.filter (G.Adj q) = {p, r}) (hfr : X.filter (G.Adj r) = {p, q})
    (hxX : x ∈ X) (hxp : x ≠ p) (hxq : x ≠ q) (hxr : x ≠ r) :
    ¬ G.Adj x p ∧ ¬ G.Adj x q ∧ ¬ G.Adj x r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := hfp ▸ mem_filter.mpr ⟨hxX, h.symm⟩; simp [hxq, hxr] at this
  · have := hfq ▸ mem_filter.mpr ⟨hxX, h.symm⟩; simp [hxp, hxr] at this
  · have := hfr ▸ mem_filter.mpr ⟨hxX, h.symm⟩; simp [hxp, hxq] at this

private lemma exists_non_adj_triangle_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : fanFourGraph.Free G) {u a b c w : V}
    (ha : a ∈ G.neighborFinset u) (hb : b ∈ G.neighborFinset u) (hc : c ∈ G.neighborFinset u)
    (hfa : (G.neighborFinset u).filter (G.Adj a) = {b, c})
    (hfb : (G.neighborFinset u).filter (G.Adj b) = {a, c})
    (hfc : (G.neighborFinset u).filter (G.Adj c) = {a, b})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : w ∈ univ \ insert u (G.neighborFinset u)) :
    ∃ p q r : V, p ∈ G.neighborFinset u ∧ q ∈ G.neighborFinset u ∧ r ∈ G.neighborFinset u ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ({p, q, r} : Finset V) = {a, b, c} ∧
      (G.neighborFinset u).filter (G.Adj p) = {q, r} ∧
      (G.neighborFinset u).filter (G.Adj q) = {p, r} ∧
      (G.neighborFinset u).filter (G.Adj r) = {p, q} ∧
      ¬ G.Adj w q ∧ ¬ G.Adj w r := by
  have hab_adj : G.Adj a b := (mem_filter.mp (hfa ▸ mem_insert_self b {c})).2
  have hac_adj : G.Adj a c := (mem_filter.mp (hfa ▸ mem_insert_of_mem (mem_singleton_self c))).2
  have hbc_adj : G.Adj b c := (mem_filter.mp (hfb ▸ mem_insert_of_mem (mem_singleton_self c))).2
  by_cases hwa : G.Adj w a
  · refine ⟨a, b, c, ha, hb, hc, hab, hac, hbc, rfl, hfa, hfb, hfc,
      fun hwb ↦ not_adj_both_of_triangle_in_neighborFinset hG ha hb hc hw
        hab_adj hbc_adj hac_adj ⟨hwa, hwb⟩,
      fun hwc ↦ not_adj_both_of_triangle_in_neighborFinset hG ha hc hb hw
        hac_adj hbc_adj.symm hab_adj ⟨hwa, hwc⟩⟩
  · by_cases hwb : G.Adj w b
    · refine ⟨b, a, c, hb, ha, hc, hab.symm, hbc, hac,
        by ext z; simp only [mem_insert, mem_singleton]; tauto,
        hfb, hfa, by rw [hfc, pair_comm], hwa,
        fun hwc ↦ not_adj_both_of_triangle_in_neighborFinset hG hb hc ha hw
          hbc_adj hac_adj.symm hab_adj.symm ⟨hwb, hwc⟩⟩
    · refine ⟨c, a, b, hc, ha, hb, hac.symm, hbc.symm, hab,
        by ext z; simp only [mem_insert, mem_singleton]; tauto,
        hfc, by rw [hfa, pair_comm], by rw [hfb, pair_comm], hwa, hwb⟩

private lemma lt_four_of_triangle_and_three_non {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    {u a b c v₀ v₁ v₂ : V}
    (ha : a ∈ G.neighborFinset u) (hb : b ∈ G.neighborFinset u) (hc : c ∈ G.neighborFinset u)
    (hfa : (G.neighborFinset u).filter (G.Adj a) = {b, c})
    (hfb : (G.neighborFinset u).filter (G.Adj b) = {a, c})
    (hfc : (G.neighborFinset u).filter (G.Adj c) = {a, b})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv₀ : v₀ ∈ G.neighborFinset u) (hv₁ : v₁ ∈ G.neighborFinset u)
    (hv₂ : v₂ ∈ G.neighborFinset u)
    (hv₀₁ : v₀ ≠ v₁) (hv₀₂ : v₀ ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (hv₀_not : v₀ ≠ a ∧ v₀ ≠ b ∧ v₀ ≠ c) (hv₁_not : v₁ ≠ a ∧ v₁ ≠ b ∧ v₁ ≠ c)
    (hv₂_not : v₂ ≠ a ∧ v₂ ≠ b ∧ v₂ ≠ c) (hnot_edge : ¬ G.Adj v₁ v₂) :
    G.adjSpectralRadius < 4 := by
  obtain ⟨hv₀a', hv₀b', hv₀c'⟩ :=
    triangle_mem_sdiff_not_adj hfa hfb hfc hv₀ hv₀_not.1 hv₀_not.2.1 hv₀_not.2.2
  obtain ⟨hv₁a', hv₁b', hv₁c'⟩ :=
    triangle_mem_sdiff_not_adj hfa hfb hfc hv₁ hv₁_not.1 hv₁_not.2.1 hv₁_not.2.2
  obtain ⟨hv₂a', hv₂b', hv₂c'⟩ :=
    triangle_mem_sdiff_not_adj hfa hfb hfc hv₂ hv₂_not.1 hv₂_not.2.1 hv₂_not.2.2
  exact adjSpectralRadius_lt_four_of_avoid_triangle_three hcard ![u, a, b, c, v₀, v₁, v₂]
    (fin7_inj ((G.mem_neighborFinset u a).mp ha).ne ((G.mem_neighborFinset u b).mp hb).ne
      ((G.mem_neighborFinset u c).mp hc).ne ((G.mem_neighborFinset u v₀).mp hv₀).ne
      ((G.mem_neighborFinset u v₁).mp hv₁).ne ((G.mem_neighborFinset u v₂).mp hv₂).ne
      hab hac hv₀_not.1.symm hv₁_not.1.symm hv₂_not.1.symm hbc hv₀_not.2.1.symm
      hv₁_not.2.1.symm hv₂_not.2.1.symm hv₀_not.2.2.symm hv₁_not.2.2.symm hv₂_not.2.2.symm
      hv₀₁ hv₀₂ hv₁₂)
    (fun h ↦ hv₀a' h.symm) (fun h ↦ hv₀b' h.symm) (fun h ↦ hv₀c' h.symm)
    (fun h ↦ hv₁a' h.symm) (fun h ↦ hv₁b' h.symm) (fun h ↦ hv₁c' h.symm)
    (fun h ↦ hv₂a' h.symm) (fun h ↦ hv₂b' h.symm) (fun h ↦ hv₂c' h.symm) hnot_edge

private lemma lt_four_of_all_triangles_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7) {u : V}
    (hP4 : IsP4FreeOn G (G.neighborFinset u))
    (hX_eq : G.neighborFinset u = partX3 G (G.neighborFinset u))
    (hcardX : (G.neighborFinset u).card = 6) : G.adjSpectralRadius < 4 := by
  set X := G.neighborFinset u
  obtain ⟨a₁, ha₁⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨b₁, hb₁3, c₁, hc₁3, hbc₁, _, hfa₁, hfb₁, hfc₁⟩ :=
    exists_triangle_of_mem_partX3 hP4 (hX_eq ▸ ha₁)
  have hb₁ := (mem_partX3_iff.mp hb₁3).1; have hc₁ := (mem_partX3_iff.mp hc₁3).1
  have hab₁ : a₁ ≠ b₁ := ((mem_filter.mp (hfa₁ ▸ mem_insert_self b₁ {c₁})).2).ne
  have hac₁ : a₁ ≠ c₁ := ((mem_filter.mp (hfa₁ ▸ mem_insert_of_mem (mem_singleton_self c₁))).2).ne
  have hsub₁ : ({a₁, b₁, c₁} : Finset V) ⊆ X := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hdiff3 : (X \ {a₁, b₁, c₁}).card = 3 := by
    rw [card_sdiff_triangle hsub₁ hab₁ hac₁ hbc₁]; omega
  obtain ⟨a₂, ha₂_sd⟩ := card_pos.mp (by omega : 0 < (X \ {a₁, b₁, c₁}).card)
  obtain ⟨ha₂, ha₂_not⟩ := mem_sdiff.mp ha₂_sd
  simp only [mem_insert, mem_singleton, not_or] at ha₂_not
  obtain ⟨b₂, hb₂3, c₂, hc₂3, hbc₂, _, hfa₂, hfb₂, hfc₂⟩ :=
    exists_triangle_of_mem_partX3 hP4 (hX_eq ▸ ha₂)
  have hb₂ := (mem_partX3_iff.mp hb₂3).1; have hc₂ := (mem_partX3_iff.mp hc₂3).1
  have hab₂ : a₂ ≠ b₂ := ((mem_filter.mp (hfa₂ ▸ mem_insert_self b₂ {c₂})).2).ne
  have hac₂ : a₂ ≠ c₂ := ((mem_filter.mp (hfa₂ ▸ mem_insert_of_mem (mem_singleton_self c₂))).2).ne
  obtain ⟨ha₂a₁, ha₂b₁, ha₂c₁⟩ :=
    triangle_mem_sdiff_not_adj hfa₁ hfb₁ hfc₁ ha₂ ha₂_not.1 ha₂_not.2.1 ha₂_not.2.2
  have hnot_in : ∀ x, G.Adj a₂ x → x ≠ a₁ ∧ x ≠ b₁ ∧ x ≠ c₁ := fun x hax ↦
    ⟨fun h ↦ ha₂a₁ (h ▸ hax), fun h ↦ ha₂b₁ (h ▸ hax), fun h ↦ ha₂c₁ (h ▸ hax)⟩
  obtain ⟨hb₂a₁, hb₂b₁, hb₂c₁⟩ := hnot_in b₂ (mem_filter.mp (hfa₂ ▸ mem_insert_self b₂ {c₂})).2
  obtain ⟨hc₂a₁, hc₂b₁, hc₂c₁⟩ :=
    hnot_in c₂ (mem_filter.mp (hfa₂ ▸ mem_insert_of_mem (mem_singleton_self c₂))).2
  obtain ⟨hb₂a₁', hb₂b₁', hb₂c₁'⟩ :=
    triangle_mem_sdiff_not_adj hfa₁ hfb₁ hfc₁ hb₂ hb₂a₁ hb₂b₁ hb₂c₁
  obtain ⟨hc₂a₁', hc₂b₁', hc₂c₁'⟩ :=
    triangle_mem_sdiff_not_adj hfa₁ hfb₁ hfc₁ hc₂ hc₂a₁ hc₂b₁ hc₂c₁
  refine adjSpectralRadius_lt_four_of_avoid_two_triangles hcard ![u, a₁, b₁, c₁, a₂, b₂, c₂]
    (fin7_inj ((G.mem_neighborFinset u a₁).mp ha₁).ne ((G.mem_neighborFinset u b₁).mp hb₁).ne
      ((G.mem_neighborFinset u c₁).mp hc₁).ne ((G.mem_neighborFinset u a₂).mp ha₂).ne
      ((G.mem_neighborFinset u b₂).mp hb₂).ne ((G.mem_neighborFinset u c₂).mp hc₂).ne
      hab₁ hac₁ (Ne.symm ha₂_not.1) hb₂a₁.symm hc₂a₁.symm
      hbc₁ (Ne.symm ha₂_not.2.1) hb₂b₁.symm hc₂b₁.symm
      (Ne.symm ha₂_not.2.2) hb₂c₁.symm hc₂c₁.symm hab₂ hac₂ hbc₂)
    (fun h ↦ ha₂a₁ h.symm) (fun h ↦ ha₂b₁ h.symm) (fun h ↦ ha₂c₁ h.symm)
    (fun h ↦ hb₂a₁' h.symm) (fun h ↦ hb₂b₁' h.symm) (fun h ↦ hb₂c₁' h.symm)
    (fun h ↦ hc₂a₁' h.symm) (fun h ↦ hc₂b₁' h.symm) (fun h ↦ hc₂c₁' h.symm)

private lemma extract_triangle_in_partX3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} (hP4 : IsP4FreeOn G X) (h3 : (partX3 G X).card = 3) :
    ∃ a b c : V, a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      X.filter (G.Adj a) = {b, c} ∧ X.filter (G.Adj b) = {a, c} ∧ X.filter (G.Adj c) = {a, b} ∧
      partX3 G X = {a, b, c} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (partX3 G X).card)
  obtain ⟨b, hb3, c, hc3, hbc, _, hfa, hfb, hfc⟩ := exists_triangle_of_mem_partX3 hP4 ha
  have hab : a ≠ b := ((mem_filter.mp (hfa ▸ mem_insert_self b {c})).2).ne
  have hac : a ≠ c := ((mem_filter.mp (hfa ▸ mem_insert_of_mem (mem_singleton_self c))).2).ne
  have hpart : partX3 G X = {a, b, c} := (eq_of_subset_of_card_le (fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
    (by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, h3])).symm
  exact ⟨a, b, c, (mem_partX3_iff.mp ha).1, (mem_partX3_iff.mp hb3).1,
    (mem_partX3_iff.mp hc3).1, hab, hac, hbc, hfa, hfb, hfc, hpart⟩

private lemma partX3_eq_empty_of_fanFourGraph_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hG : fanFourGraph.Free G)
    (hspec : fanFourSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {u : V}
    (hm : Fintype.card V * (Fintype.card V + 2) / 4 ≤
      (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
        crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hm8 : Fintype.card V = 8 →
      21 ≤ (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
        crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hm_odd : Fintype.card V % 2 = 1 →
      ((Fintype.card V + 1) / 2) ^ 2 ≤
        (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
          crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u))) :
    partX3 G (G.neighborFinset u) = ∅ := by
  set n := Fintype.card V; set X := G.neighborFinset u; set Y := univ \ insert u X
  set m := X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y
  change 6 ≤ n at hn; change n * (n + 2) / 4 ≤ m at hm
  change n = 8 → 21 ≤ m at hm8; change n % 2 = 1 → ((n + 1) / 2) ^ 2 ≤ m at hm_odd
  by_contra hne
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_fanFourGraph_free hG u
  obtain ⟨t, ht⟩ := three_dvd_card_partX3 hP4
  have ht_pos : 1 ≤ t := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); omega
  have hdiv3 : (partX3 G X).card / 3 = t := by rw [ht]; omega
  obtain ⟨_, d03, d13, d2⟩ := disjoint_partX G X
  set Xnon := partX0 G X ∪ partX1 G X ∪ partX2 G X
  have hdisj_3 : Disjoint Xnon (partX3 G X) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d03, d13⟩,
      d2.symm.mono_right subset_union_right⟩
  have hu : Xnon ∪ partX3 G X = X := partX_union_eq G X
  have hX_split : X.card = Xnon.card + (partX3 G X).card := by
    conv_lhs => rw [← hu]; exact card_union_of_disjoint hdisj_3
  have hcross_split : crossEdgeCount G X Y =
      crossEdgeCount G Xnon Y + crossEdgeCount G (partX3 G X) Y := by
    conv_lhs => rw [← hu]; exact crossEdgeCount_union_left G hdisj_3 Y
  have hcross_non : crossEdgeCount G Xnon Y ≤ Xnon.card * Y.card := by
    rw [crossEdgeCount_eq_sum_degIn_right, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ ↦ by rw [degIn_apply]; exact card_filter_le _ _
  have hcross_3 : crossEdgeCount G (partX3 G X) Y ≤ t * Y.card :=
    hdiv3 ▸ crossEdgeCount_partX3_le hG Y subset_rfl
  obtain ⟨hsum_part, hnon_le⟩ := neighborhood_sum_nonneg_part hG u
  change X.card + 2 * inducedEdgeCount G X =
    (Xnon.card + (partX1 G X).card + 2 * ((partX2 G X).card - (partX2Center G X).card)) +
      9 * ((partX3 G X).card / 3) at hsum_part
  change 1 ≤ Xnon.card →
    Xnon.card + (partX1 G X).card + 2 * ((partX2 G X).card - (partX2Center G X).card) ≤
      3 * Xnon.card - 2 at hnon_le
  have hcard_uXY : n = 1 + X.card + Y.card := card_u_X_Y_eq u
  have h4m_z : (n : ℤ) ^ 2 + 2 * n - 3 ≤ 4 * (m : ℤ) := by
    linarith [four_mul_nat_mul_add_two_div_four_ge n,
      show ((n * (n + 2) / 4 : ℕ) : ℤ) ≤ m by exact_mod_cast hm]
  by_cases hnon0 : Xnon.card = 0
  · have h0a : (partX1 G X).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_le_card (subset_union_right.trans subset_union_left)).trans_eq
        hnon0)
    have h0b : (partX2 G X).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_le_card subset_union_right).trans_eq hnon0)
    have hcn0 : crossEdgeCount G Xnon Y = 0 := by
      rw [card_eq_zero.mp hnon0, crossEdgeCount_eq_sum_degIn_left, sum_empty]
    have hm_le : m ≤ 9 * t + t * Y.card := by
      have h_ind : X.card + 2 * inducedEdgeCount G X = 9 * t := by
        rw [hsum_part, hnon0, h0a, h0b, hdiv3]; omega
      have h_cross : crossEdgeCount G X Y ≤ t * Y.card := by
        rw [hcross_split, hcn0, zero_add]; exact hcross_3
      change X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y ≤ _; omega
    have hX3_eq : X.card = 3 * t := by rw [hX_split, hnon0, zero_add, ht]
    have hY_eq : Y.card = n - 1 - 3 * t := by omega
    rw [hY_eq] at hm_le
    by_cases hn10 : 10 ≤ n
    · have h3t_le : 3 * t ≤ n - 1 := by
        rw [hcard_uXY, hX3_eq, Nat.add_assoc, Nat.add_sub_cancel_left]; exact Nat.le_add_right _ _
      have hm_le_z := ofNat_le_sub_mul_sub (b := 0) (c₂ := 0)
        (by simpa only [Nat.sub_zero] using hm_le) (Nat.zero_le _) (Nat.zero_le _)
        h3t_le (by omega)
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, sub_zero] at hm_le_z
      have hn10_z : (10 : ℤ) ≤ n := by exact_mod_cast hn10
      nlinarith only [hm_le_z, h4m_z, hn10_z, sq_nonneg (6 * (t : ℤ) - (n + 8))]
    · rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with hn6 | hn7 | hn8 | hn9
      · have h12 : 12 ≤ m := by rw [hn6] at hm; exact (by decide : 12 ≤ 6 * (6 + 2) / 4).trans hm
        rw [hn6] at hcard_uXY hm_le
        obtain rfl : t = 1 := by omega
        norm_num at hm_le; omega
      · have h16 := hm_odd (by rw [hn7])
        rw [hn7] at hcard_uXY hm_le h16; norm_num at h16
        rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
        · norm_num at hm_le; omega
        · have hX3_sub : partX3 G X = X := eq_of_subset_of_card_le
            (fun _ hv ↦ (mem_partX3_iff.mp hv).1) (by rw [ht, hX3_eq])
          have hlt := lt_four_of_all_triangles_seven hn7 hP4 hX3_sub.symm (by rw [hX3_eq])
          have hfb : fanFourSpectralBound 7 = 4 := by rw [fanFourSpectralBound_def]; norm_num
          rw [hn7] at hspec; linarith only [hspec, hfb, hlt]
      · have h21 := hm8 hn8; rw [hn8] at hcard_uXY hm_le
        rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num at hm_le <;> omega
      · have h25 := hm_odd (by rw [hn9])
        rw [hn9] at hcard_uXY hm_le h25; norm_num at h25
        rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num at hm_le <;> omega
  · have hnon1 : 1 ≤ Xnon.card := Nat.pos_of_ne_zero hnon0
    have hnon_bd := hnon_le hnon1
    set d := X.card
    have hXnon_eq : Xnon.card = d - 3 * t := by rw [hX_split, ht]; omega
    have hY_eq : Y.card = n - 1 - d := by omega
    have hm_le : m ≤ 3 * d - 2 + (d - 2 * t) * (n - 1 - d) := by
      have h_ind : X.card + 2 * inducedEdgeCount G X ≤ 3 * d - 2 := by
        rw [hsum_part, hdiv3]; omega
      have h_cross : crossEdgeCount G X Y ≤ (d - 2 * t) * (n - 1 - d) := by
        rw [hcross_split, ← hY_eq]
        have h_sum : Xnon.card + t = d - 2 * t := by omega
        nlinarith [hcross_non, hcross_3]
      change X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y ≤ _; omega
    have hd_ge4 : 4 ≤ d := by omega
    have hd_le : d ≤ n - 1 := by omega
    have hm_le2 : m ≤ 3 * d - 2 + (d - 2) * (n - 1 - d) := by
      have := Nat.mul_le_mul_right (n - 1 - d) (by omega : d - 2 * t ≤ d - 2); omega
    have hm_le_z := ofNat_le_sub_mul_sub hm_le2 (by omega) (by omega) hd_le (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hm_le_z
    by_cases hn10 : 10 ≤ n
    · have hn10_z : (10 : ℤ) ≤ n := by exact_mod_cast hn10
      nlinarith only [hm_le_z, h4m_z, hn10_z, sq_nonneg (2 * (d : ℤ) - (n + 4))]
    · rcases (by omega : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with hn6 | hn7 | hn8 | hn9
      · rw [hn6] at hcard_uXY hd_le hY_eq hspec
        have ht1 : t = 1 := by omega
        have h3c : (partX3 G X).card = 3 := by rw [ht, ht1]
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hfa, hfb, hfc, hpart⟩ :=
          extract_triangle_in_partX3 hP4 h3c
        have hfb6 : fanFourSpectralBound 6 = etaRoot 6 := by
          rw [fanFourSpectralBound_def]; norm_num
        have hsub3 : ({a, b, c} : Finset V) ⊆ X := hpart ▸ fun _ hx ↦ (mem_partX3_iff.mp hx).1
        rcases (by omega : d = 4 ∨ d = 5) with hd4 | hd5
        · have hdiff1 : (X \ {a, b, c}).card = 1 := by
            rw [card_sdiff_triangle hsub3 hab hac hbc]; omega
          obtain ⟨v₀, hv₀_eq⟩ := card_eq_one.mp hdiff1
          obtain ⟨hv₀, hv₀_not⟩ := mem_sdiff.mp (hv₀_eq ▸ mem_singleton_self v₀)
          simp only [mem_insert, mem_singleton, not_or] at hv₀_not
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by omega : Y.card = 1)
          have hw : w ∈ Y := hw_eq ▸ mem_singleton_self w
          obtain ⟨p, q, r, hpX, hqX, hrX, hpq, hpr, hqr, htri, hfp, hfq, hfr, hwq, hwr⟩ :=
            exists_non_adj_triangle_pair hG ha hb hc hfa hfb hfc hab hac hbc hw
          have hv₀_not' : v₀ ∉ ({p, q, r} : Finset V) := htri ▸ by simp [hv₀_not]
          simp only [mem_insert, mem_singleton, not_or] at hv₀_not'
          obtain ⟨hv₀p, hv₀q, hv₀r⟩ :=
            triangle_mem_sdiff_not_adj hfp hfq hfr hv₀ hv₀_not'.1 hv₀_not'.2.1 hv₀_not'.2.2
          have huw : u ≠ w := fun h ↦ (mem_sdiff.mp hw).2 (h ▸ mem_insert_self u _)
          have hXw : ∀ x ∈ X, x ≠ w := fun x hx h ↦
            (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hx))
          linarith only [hspec, hfb6,
            adjSpectralRadius_lt_etaRoot_six_of_avoid_triangle_one hn6 ![u, p, q, r, v₀, w]
              (fin6_inj ((G.mem_neighborFinset u p).mp hpX).ne
                ((G.mem_neighborFinset u q).mp hqX).ne ((G.mem_neighborFinset u r).mp hrX).ne
                ((G.mem_neighborFinset u v₀).mp hv₀).ne huw hpq hpr (Ne.symm hv₀_not'.1)
                (hXw p hpX) hqr (Ne.symm hv₀_not'.2.1) (hXw q hqX) (Ne.symm hv₀_not'.2.2)
                (hXw r hrX) (hXw v₀ hv₀))
              (fun h ↦ (mem_sdiff.mp hw).2 (mem_insert_of_mem ((G.mem_neighborFinset u w).mpr h)))
              (fun h ↦ hv₀p h.symm) (fun h ↦ hv₀q h.symm) (fun h ↦ hv₀r h.symm)
              (fun h ↦ hwq h.symm) (fun h ↦ hwr h.symm)]
        · have hdiff2 : (X \ {a, b, c}).card = 2 := by
            rw [card_sdiff_triangle hsub3 hab hac hbc]; omega
          obtain ⟨v₁, v₂, hv₁₂, hv_eq⟩ := card_eq_two.mp hdiff2
          obtain ⟨hv₁, hv₁_not⟩ := mem_sdiff.mp (hv_eq ▸ mem_insert_self v₁ {v₂})
          obtain ⟨hv₂, hv₂_not⟩ := mem_sdiff.mp
            (hv_eq ▸ mem_insert_of_mem (mem_singleton_self v₂))
          simp only [mem_insert, mem_singleton, not_or] at hv₁_not hv₂_not
          obtain ⟨hv₁a, hv₁b, hv₁c⟩ :=
            triangle_mem_sdiff_not_adj hfa hfb hfc hv₁ hv₁_not.1 hv₁_not.2.1 hv₁_not.2.2
          obtain ⟨hv₂a, hv₂b, hv₂c⟩ :=
            triangle_mem_sdiff_not_adj hfa hfb hfc hv₂ hv₂_not.1 hv₂_not.2.1 hv₂_not.2.2
          linarith only [hspec, hfb6,
            adjSpectralRadius_lt_etaRoot_six_of_avoid_triangle_two hn6 ![u, a, b, c, v₁, v₂]
              (fin6_inj ((G.mem_neighborFinset u a).mp ha).ne
                ((G.mem_neighborFinset u b).mp hb).ne ((G.mem_neighborFinset u c).mp hc).ne
                ((G.mem_neighborFinset u v₁).mp hv₁).ne ((G.mem_neighborFinset u v₂).mp hv₂).ne
                hab hac (Ne.symm hv₁_not.1) (Ne.symm hv₂_not.1) hbc
                (Ne.symm hv₁_not.2.1) (Ne.symm hv₂_not.2.1)
                (Ne.symm hv₁_not.2.2) (Ne.symm hv₂_not.2.2) hv₁₂)
              (fun h ↦ hv₁a h.symm) (fun h ↦ hv₁b h.symm) (fun h ↦ hv₁c h.symm)
              (fun h ↦ hv₂a h.symm) (fun h ↦ hv₂b h.symm) (fun h ↦ hv₂c h.symm)]
      · have h16 := hm_odd (by rw [hn7])
        rw [hn7] at hcard_uXY hd_le hY_eq hm_le2 hspec h16; norm_num at h16
        have hd56 : d = 5 ∨ d = 6 := by
          by_cases hd4 : d = 4 <;> [rw [hd4] at hm_le2; skip] <;> omega
        have ht1 : t = 1 := by omega
        have h3c : (partX3 G X).card = 3 := by rw [ht, ht1]
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hfa, hfb, hfc, hpart⟩ :=
          extract_triangle_in_partX3 hP4 h3c
        have hfb7 : fanFourSpectralBound 7 = 4 := by rw [fanFourSpectralBound_def]; norm_num
        have hsub3 : ({a, b, c} : Finset V) ⊆ X := hpart ▸ fun _ hx ↦ (mem_partX3_iff.mp hx).1
        rcases hd56 with hd5 | hd6
        · have hdiff2 : (X \ {a, b, c}).card = 2 := by
            rw [card_sdiff_triangle hsub3 hab hac hbc]; omega
          obtain ⟨v₁, v₂, hv₁₂, hv_eq⟩ := card_eq_two.mp hdiff2
          obtain ⟨hv₁, hv₁_not⟩ := mem_sdiff.mp (hv_eq ▸ mem_insert_self v₁ {v₂})
          obtain ⟨hv₂, hv₂_not⟩ := mem_sdiff.mp
            (hv_eq ▸ mem_insert_of_mem (mem_singleton_self v₂))
          simp only [mem_insert, mem_singleton, not_or] at hv₁_not hv₂_not
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by omega : Y.card = 1)
          have hw : w ∈ Y := hw_eq ▸ mem_singleton_self w
          obtain ⟨p, q, r, hpX, hqX, hrX, hpq, hpr, hqr, htri, hfp, hfq, hfr, hwq, hwr⟩ :=
            exists_non_adj_triangle_pair hG ha hb hc hfa hfb hfc hab hac hbc hw
          have hv₁_not' : v₁ ∉ ({p, q, r} : Finset V) := htri ▸ by simp [hv₁_not]
          have hv₂_not' : v₂ ∉ ({p, q, r} : Finset V) := htri ▸ by simp [hv₂_not]
          simp only [mem_insert, mem_singleton, not_or] at hv₁_not' hv₂_not'
          obtain ⟨hv₁p, hv₁q, hv₁r⟩ :=
            triangle_mem_sdiff_not_adj hfp hfq hfr hv₁ hv₁_not'.1 hv₁_not'.2.1 hv₁_not'.2.2
          obtain ⟨hv₂p, hv₂q, hv₂r⟩ :=
            triangle_mem_sdiff_not_adj hfp hfq hfr hv₂ hv₂_not'.1 hv₂_not'.2.1 hv₂_not'.2.2
          have huw : u ≠ w := fun h ↦ (mem_sdiff.mp hw).2 (h ▸ mem_insert_self u _)
          have hXw : ∀ x ∈ X, x ≠ w := fun x hx h ↦
            (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hx))
          linarith only [hspec, hfb7,
            adjSpectralRadius_lt_four_of_avoid_triangle_two hn7 ![u, p, q, r, v₁, v₂, w]
              (fin7_inj ((G.mem_neighborFinset u p).mp hpX).ne
                ((G.mem_neighborFinset u q).mp hqX).ne ((G.mem_neighborFinset u r).mp hrX).ne
                ((G.mem_neighborFinset u v₁).mp hv₁).ne ((G.mem_neighborFinset u v₂).mp hv₂).ne
                huw hpq hpr (Ne.symm hv₁_not'.1) (Ne.symm hv₂_not'.1) (hXw p hpX) hqr
                (Ne.symm hv₁_not'.2.1) (Ne.symm hv₂_not'.2.1) (hXw q hqX) (Ne.symm hv₁_not'.2.2)
                (Ne.symm hv₂_not'.2.2) (hXw r hrX) hv₁₂ (hXw v₁ hv₁) (hXw v₂ hv₂))
              (fun h ↦ (mem_sdiff.mp hw).2 (mem_insert_of_mem ((G.mem_neighborFinset u w).mpr h)))
              (fun h ↦ hv₁p h.symm) (fun h ↦ hv₁q h.symm) (fun h ↦ hv₁r h.symm)
              (fun h ↦ hv₂p h.symm) (fun h ↦ hv₂q h.symm) (fun h ↦ hv₂r h.symm)
              (fun h ↦ hwq h.symm) (fun h ↦ hwr h.symm)]
        · have hdiff3 : (X \ {a, b, c}).card = 3 := by
            rw [card_sdiff_triangle hsub3 hab hac hbc]; omega
          obtain ⟨v₀, v₁, v₂, hv₀₁, hv₀₂, hv₁₂, hv_eq⟩ := card_eq_three.mp hdiff3
          obtain ⟨hv₀, hv₀_not⟩ := mem_sdiff.mp (hv_eq ▸ mem_insert_self v₀ _)
          obtain ⟨hv₁, hv₁_not⟩ := mem_sdiff.mp (hv_eq ▸ mem_insert_of_mem (mem_insert_self v₁ _))
          obtain ⟨hv₂, hv₂_not⟩ := mem_sdiff.mp
            (hv_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v₂)))
          simp only [mem_insert, mem_singleton, not_or] at hv₀_not hv₁_not hv₂_not
          have hnot_tri : ¬ G.Adj v₁ v₂ ∨ ¬ G.Adj v₀ v₂ ∨ ¬ G.Adj v₀ v₁ := by
            by_contra! hall
            have hv₀_in : v₀ ∈ partX3 G X :=
              (mem_partX3_of_triangle hP4 hv₀ hv₁ hv₂ hall.2.2 hall.2.1 hall.1).2
            rw [hpart] at hv₀_in; simp [hv₀_not.1, hv₀_not.2.1, hv₀_not.2.2] at hv₀_in
          rcases hnot_tri with hne | hne | hne
          · linarith only [hspec, hfb7, lt_four_of_triangle_and_three_non hn7 ha hb hc hfa hfb hfc
              hab hac hbc hv₀ hv₁ hv₂ hv₀₁ hv₀₂ hv₁₂ hv₀_not hv₁_not hv₂_not hne]
          · linarith only [hspec, hfb7, lt_four_of_triangle_and_three_non hn7 ha hb hc hfa hfb hfc
              hab hac hbc hv₁ hv₀ hv₂ hv₀₁.symm hv₁₂ hv₀₂ hv₁_not hv₀_not hv₂_not hne]
          · linarith only [hspec, hfb7, lt_four_of_triangle_and_three_non hn7 ha hb hc hfa hfb hfc
              hab hac hbc hv₂ hv₀ hv₁ hv₀₂.symm hv₁₂.symm hv₀₁ hv₂_not hv₀_not hv₁_not hne]
      · have h21_z : (21 : ℤ) ≤ m := by exact_mod_cast hm8 hn8
        have hn8_z : (n : ℤ) = 8 := by exact_mod_cast hn8
        nlinarith only [hm_le_z, h21_z, hn8_z, sq_nonneg ((d : ℤ) - 6)]
      · have h25 := hm_odd (by rw [hn9]); rw [hn9] at h25; norm_num at h25
        have h25_z : (25 : ℤ) ≤ m := by exact_mod_cast h25
        have hn9_z : (n : ℤ) = 9 := by exact_mod_cast hn9
        nlinarith only [hm_le_z, h25_z, hn9_z, sq_nonneg (2 * (d : ℤ) - 13)]

/-! ### 3. Star-Center Cap (`|X₂'| ≤ 1`) and Unified Join-Matching Decomposition -/

private lemma card_partX2Center_le_one_of_partX3_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hG : fanFourGraph.Free G) {u : V}
    (hm : Fintype.card V * (Fintype.card V + 2) / 4 ≤
      (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
        crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hX3 : partX3 G (G.neighborFinset u) = ∅) :
    (partX2Center G (G.neighborFinset u)).card ≤ 1 := by
  by_contra! hgt
  obtain ⟨hP4, h_sum_eq, _, _, h_uXY, h4m_z⟩ := neighborhood_partX3_empty_facts hG hX3 hm
  set X := G.neighborFinset u
  set Y := univ \ insert u X
  change X.card + 2 * inducedEdgeCount G X + 2 * (partX0 G X).card + (partX1 G X).card +
    2 * (partX2Center G X).card = 3 * X.card at h_sum_eq
  change Fintype.card V = 1 + X.card + Y.card at h_uXY
  change (partX2Center G X).card > 1 at hgt
  have hY_eq : Y.card = Fintype.card V - 1 - X.card := by omega
  have h32 : 3 * (partX2Center G X).card ≤ (partX2 G X).card :=
    three_mul_card_partX2Center_le_card_partX2 hP4
  have h_ind : X.card + 2 * inducedEdgeCount G X ≤ 3 * X.card - 4 := by omega
  have h_cross : crossEdgeCount G X Y ≤ (X.card - 2) * Y.card := by
    rw [crossEdgeCount_eq_sum_degIn_right]
    have hs := sum_degIn_X_le_of_partX3_empty hG hX3 (S := Y) subset_rfl
    change Y.sum (degIn G X) ≤ (X.card - (partX2Center G X).card) * Y.card at hs
    exact hs.trans (Nat.mul_le_mul_right _ (by omega))
  have hcardX := card_eq_sum_card_partX G X
  have hX2_sub : (partX2 G X).card ≤ X.card := by rw [hcardX]; omega
  have hd_ge : 6 ≤ X.card := by omega
  have hd_le : X.card ≤ Fintype.card V - 1 := by omega
  have hm_le : X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y ≤
      3 * X.card - 4 + (X.card - 2) * (Fintype.card V - 1 - X.card) := by rw [← hY_eq]; omega
  have hm_le_z := ofNat_le_sub_mul_sub hm_le (by omega) (by omega) hd_le (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hm_le_z
  have hn6_z : (6 : ℤ) ≤ Fintype.card V := by exact_mod_cast hn
  nlinarith only [hm_le_z, h4m_z, hn6_z, sq_nonneg (2 * (X.card : ℤ) - (Fintype.card V + 4))]

private lemma adjSpectralRadius_congr_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) {d₁ : DecidableRel G₁.Adj} {d₂ : DecidableRel G₂.Adj} :
    @SimpleGraph.adjSpectralRadius V _ G₁ d₁ = @SimpleGraph.adjSpectralRadius V _ G₂ d₂ := by
  cases h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

private lemma iso_graphHn_of_parts_and_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hconn : G.Connected) (hspec : fanFourSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius)
    {A B : Finset V} (hA : 1 ≤ A.card) (hdisj : Disjoint A B) (huniv : A ∪ B = univ)
    (hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hdeg : ∀ z ∈ B, degIn G B z ≤ 1) :
    Nonempty (G ≃g graphHn (Fintype.card V)) := by
  classical
  obtain ⟨a₀, _⟩ := card_pos.mp hA; have _ : Nonempty V := ⟨a₀⟩
  obtain ⟨b, c, J, hc, hsum, hGJ, ⟨eJ⟩⟩ :=
    exists_supergraph_joinIndepMatchingGraph_of_parts hdisj huniv hind hdeg
  have hJ_conn : J.Connected := ⟨fun x y ↦ (hconn x y).mono hGJ⟩
  have hJ_spec : J.adjSpectralRadius = (joinIndepMatchingGraph A.card b c).adjSpectralRadius :=
    Iso.adjSpectralRadius_eq eJ
  have hG_le_J : G.adjSpectralRadius ≤ J.adjSpectralRadius := adjSpectralRadius_mono hGJ
  have h_abc : (A.card, b, c) =
      (hnPartA (Fintype.card V), hnPartB (Fintype.card V), hnPartC (Fintype.card V)) := by
    by_contra hne
    have hlt := adjSpectralRadius_joinIndepMatchingGraph_lt_fanFourSpectralBound hn hA hc hsum hne
    linarith only [hspec, hG_le_J, hJ_spec, hlt]
  have hJ_eq_bound : J.adjSpectralRadius = fanFourSpectralBound (Fintype.card V) := by
    have heq := adjSpectralRadius_graphHn hn
    rw [adjSpectralRadius_congr_graph (graphHn_def (Fintype.card V))
      (d₂ := inferInstance)] at heq
    rw [hJ_spec, Iso.adjSpectralRadius_eq (joinIndepMatchingGraph_iso_of_eq
      (congrArg (·.1) h_abc) (congrArg (·.2.1) h_abc) (congrArg (·.2.2) h_abc))]
    exact heq
  have hG_eq_J : G = J := by
    by_contra hne
    have hlt := hJ_conn.adjSpectralRadius_lt_of_lt_right (lt_of_le_of_ne hGJ hne)
    linarith only [hspec, hJ_eq_bound, hlt]
  rw [hG_eq_J, graphHn_def]
  exact ⟨eJ.trans (joinIndepMatchingGraph_iso_of_eq
    (congrArg (·.1) h_abc) (congrArg (·.2.1) h_abc) (congrArg (·.2.2) h_abc))⟩

/-! ### 4. Case 1 (`|X₂'| = 1`), Case 2 (`|X₂'| = 0`), and Theorem 5.1 -/

private lemma iso_graphHn_of_case_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hG : fanFourGraph.Free G) (hconn : G.Connected)
    (hspec : fanFourSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {u : V}
    (hm : Fintype.card V * (Fintype.card V + 2) / 4 ≤
      (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
        crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hm_odd : Fintype.card V % 2 = 1 →
      ((Fintype.card V + 1) / 2) ^ 2 ≤
        (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
          crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hX3 : partX3 G (G.neighborFinset u) = ∅)
    (hC1 : (partX2Center G (G.neighborFinset u)).card = 1) :
    Nonempty (G ≃g graphHn (Fintype.card V)) := by
  set n := Fintype.card V; set X := G.neighborFinset u; set Y := univ \ insert u X
  set d := X.card; set m := X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y
  obtain ⟨hP4, h_sum_eq, hcardX, hX3c, h_uXY, h4m_z⟩ :=
    neighborhood_partX3_empty_facts hG hX3 hm
  change 6 ≤ n at hn; change n * (n + 2) / 4 ≤ m at hm
  change n % 2 = 1 → ((n + 1) / 2) ^ 2 ≤ m at hm_odd
  change partX3 G X = ∅ at hX3; change (partX2Center G X).card = 1 at hC1
  change X.card + 2 * inducedEdgeCount G X + 2 * (partX0 G X).card + (partX1 G X).card +
    2 * (partX2Center G X).card = 3 * X.card at h_sum_eq
  change X.card = (partX0 G X).card + (partX1 G X).card + (partX2 G X).card +
    (partX3 G X).card at hcardX
  change (partX3 G X).card = 0 at hX3c; change n = 1 + X.card + Y.card at h_uXY
  change (n : ℤ) ^ 2 + 2 * n - 3 ≤ 4 * (m : ℤ) at h4m_z
  have hd_def : X.card = d := rfl
  have hY_eq : Y.card = n - 1 - d := by omega
  have h32 : 3 * (partX2Center G X).card ≤ (partX2 G X).card :=
    three_mul_card_partX2Center_le_card_partX2 hP4
  have hd_ge3 : 3 ≤ d := by omega
  have hd_le : d ≤ n - 1 := by omega
  have hX01 : (partX0 G X).card = 0 ∧ (partX1 G X).card = 0 := by
    by_contra hnot
    have h21 : 2 ∣ (partX1 G X).card := two_dvd_card_partX1 G X
    have h_ind : X.card + 2 * inducedEdgeCount G X ≤ 3 * d - 4 := by omega
    have h_cross : crossEdgeCount G X Y ≤ (d - 1) * Y.card := by
      rw [crossEdgeCount_eq_sum_degIn_right]
      have hs := sum_degIn_X_le_of_partX3_empty hG hX3 (S := Y) subset_rfl
      change Y.sum (degIn G X) ≤ (X.card - (partX2Center G X).card) * Y.card at hs
      rw [hC1] at hs; exact hs
    have hm_le_nat : m ≤ 3 * d - 4 + (d - 1) * (n - 1 - d) := by rw [← hY_eq]; omega
    have hm_le := ofNat_le_sub_mul_sub hm_le_nat (by omega) (by omega) hd_le (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hm_le
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hodd_sq : (1 : ℤ) ≤ (2 * (d : ℤ) - (n + 3)) ^ 2 := by
        rcases (by omega : 1 ≤ 2 * (d : ℤ) - (n + 3) ∨ 2 * (d : ℤ) - (n + 3) ≤ -1) with h | h <;>
          nlinarith only [h]
      nlinarith only [hm_le, h4m_z, hodd_sq]
    · have hm_o := hm_odd hodd
      have h4m_z' : ((n : ℤ) + 1) ^ 2 ≤ 4 * (m : ℤ) := by
        have : (n + 1) / 2 * 2 = n + 1 := by omega
        exact_mod_cast (by nlinarith only [hm_o, this] : (n + 1) ^ 2 ≤ 4 * m)
      nlinarith only [hm_le, h4m_z', sq_nonneg (2 * (d : ℤ) - (n + 3))]
  have hX_eq_X2 : X = partX2 G X := eq_of_subset_of_card_le (by
    conv_lhs => rw [← partX_union_eq G X]
    intro v hv; simp only [mem_union] at hv
    rcases hv with ((hv0 | hv1) | hv2) | hv3
    exacts [absurd (card_pos.mpr ⟨v, hv0⟩) (by omega),
      absurd (card_pos.mpr ⟨v, hv1⟩) (by omega), hv2,
      absurd (card_pos.mpr ⟨v, hv3⟩) (by omega)]) (by omega)
  have h_ind_eq : X.card + 2 * inducedEdgeCount G X = 3 * d - 2 := by omega
  obtain ⟨c, hc_eq⟩ := card_eq_one.mp hC1
  have hcC : c ∈ partX2Center G X := hc_eq ▸ mem_singleton_self c
  have hcX : c ∈ X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1
  set A := X.erase c
  have hA_card : A.card = d - 1 := card_erase_of_mem hcX; have hA_ge2 : 2 ≤ A.card := by omega
  have hA_leaf : ∀ l ∈ A, degIn G X l = 1 ∧ G.Adj l c ∧ G.Adj c l := fun l hl ↦ by
    obtain ⟨hlc, hlX⟩ := mem_erase.mp hl
    have hl_notC : l ∉ partX2Center G X := by rw [hc_eq, mem_singleton]; exact hlc
    obtain ⟨hl_deg, c', ⟨hc'C, hlc'⟩, _⟩ :=
      degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
        (mem_sdiff.mpr ⟨hX_eq_X2 ▸ hlX, hl_notC⟩)
    obtain rfl : c' = c := mem_singleton.mp (hc_eq ▸ hc'C)
    exact ⟨hl_deg, hlc', hlc'.symm⟩
  have hA_ind : ∀ l₁ ∈ A, ∀ l₂ ∈ A, ¬ G.Adj l₁ l₂ := fun l₁ hl₁ l₂ hl₂ hadj ↦ by
    obtain ⟨hl₁_deg, hl₁c, _⟩ := hA_leaf l₁ hl₁
    have hfilt : X.filter (G.Adj l₁) = {c} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨hcX, hl₁c⟩, fun z hz ↦ by
        by_contra hne
        have h2 : 2 ≤ (X.filter (G.Adj l₁)).card :=
          one_lt_card.mpr ⟨z, hz, c, mem_filter.mpr ⟨hcX, hl₁c⟩, hne⟩
        rw [← degIn_apply] at h2; omega⟩
    exact (mem_erase.mp hl₂).1
      (mem_singleton.mp (hfilt ▸ mem_filter.mpr ⟨mem_of_mem_erase hl₂, hadj⟩))
  have h_lose_bd : ∀ {S : Finset V}, S ⊆ Y →
      S.sum (degIn G X) + (d - 2) ≤ S.card * (d - 1) → False := fun {S} hSY hS_sum ↦ by
    have hsum_eq : crossEdgeCount G X Y = (Y \ S).sum (degIn G X) + S.sum (degIn G X) := by
      rw [crossEdgeCount_eq_sum_degIn_right, ← sum_sdiff hSY]
    have hrest : (Y \ S).sum (degIn G X) ≤ (Y.card - S.card) * (d - 1) := by
      have hs := sum_degIn_X_le_of_partX3_empty hG hX3 (sdiff_subset (s := Y) (t := S))
      change (Y \ S).sum (degIn G X) ≤ (X.card - (partX2Center G X).card) * (Y \ S).card at hs
      rw [hC1, card_sdiff, inter_eq_left.mpr hSY, hd_def, mul_comm] at hs; exact hs
    have hmul_eq : (Y.card - S.card) * (d - 1) + S.card * (d - 1) = (d - 1) * Y.card := by
      rw [← add_mul, Nat.sub_add_cancel (card_le_card hSY), mul_comm]
    have hcross_add : crossEdgeCount G X Y + (d - 2) ≤ (d - 1) * Y.card := by
      linarith only [hsum_eq, hrest, hS_sum, hmul_eq]
    have hm_add : m + (d - 2) ≤ 3 * d - 2 + (d - 1) * (n - 1 - d) := by
      have hm_eq : m = 3 * d - 2 + crossEdgeCount G X Y := by
        change X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y = _; rw [h_ind_eq]
      rw [← hY_eq]; omega
    have hm_add_z := ofNat_le_sub_mul_sub hm_add (by omega) (by omega) hd_le (by omega)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hm_add_z
    have hadd_cast : ((m + (d - 2) : ℕ) : ℤ) = (m : ℤ) + ((d : ℤ) - 2) := by
      zify [show 2 ≤ d by omega]
    rw [hadd_cast] at hm_add_z
    have hn6_z : (6 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith only [hm_add_z, h4m_z, hn6_z, sq_nonneg (2 * (d : ℤ) - (n + 2))]
  have hcY : ∀ w ∈ Y, ¬ G.Adj c w := fun w hw hcw ↦ by
    have hw_deg1 : degIn G X w ≤ 1 := by
      have hsub : X.filter (G.Adj w) ⊆ {c} := fun z hz ↦ by
        obtain ⟨hzX, hwz⟩ := mem_filter.mp hz
        by_cases hzc : z = c
        · exact mem_singleton.mpr hzc
        · exact absurd ⟨hcw.symm, hwz⟩ (not_adj_center_and_leaf_of_partX2Center hG hcC hzX
            (hA_leaf z (mem_erase.mpr ⟨hzc, hzX⟩)).2.2 hw)
      rw [degIn_apply]; exact (card_le_card hsub).trans (by simp)
    exact h_lose_bd (singleton_subset_iff.mpr hw)
      (by rw [sum_singleton, card_singleton, one_mul]; omega)
  have hY_deg : ∀ w₂ ∈ Y, degIn G Y w₂ ≤ 1 := fun w₂ hw₂ ↦ by
    by_contra! hgt2
    rw [degIn_apply] at hgt2
    obtain ⟨w₁, hw₁_mem⟩ := card_pos.mp (by omega : 0 < (Y.filter (G.Adj w₂)).card)
    obtain ⟨w₃, hw₃_mem⟩ := card_pos.mp (by
      rw [card_erase_of_mem hw₁_mem]; omega : 0 < ((Y.filter (G.Adj w₂)).erase w₁).card)
    obtain ⟨hw₁Y, hw₂₁⟩ := mem_filter.mp hw₁_mem
    obtain ⟨hw₃₁, hw₃_f⟩ := mem_erase.mp hw₃_mem
    obtain ⟨hw₃Y, hw₂₃⟩ := mem_filter.mp hw₃_f
    have hne12 : w₁ ≠ w₂ := hw₂₁.ne.symm; have hne32 : w₃ ≠ w₂ := hw₂₃.ne.symm
    have hdeg_A : ∀ w ∈ Y, degIn G X w = degIn G A w := fun w hw ↦ by
      dsimp [A]; rw [degIn_apply, degIn_apply, ← insert_erase hcX, filter_insert]
      simp [show ¬ G.Adj w c from fun h ↦ hcY w hw h.symm]
    have h_triple : ¬ (2 ≤ (A.filter (fun l ↦ G.Adj w₂ l ∧ G.Adj w₃ l)).card ∧
        (A.filter (fun l ↦ G.Adj w₁ l ∧ G.Adj w₂ l ∧ G.Adj w₃ l)).Nonempty) := by
      rintro ⟨h2, l₁, hl₁_mem⟩
      obtain ⟨hl₁A, hl₁1, hl₁2, hl₁3⟩ := mem_filter.mp hl₁_mem
      obtain ⟨l₂, hl₂_mem⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_filter.mpr ⟨hl₁A, hl₁2, hl₁3⟩)]; omega :
          0 < ((A.filter (fun l ↦ G.Adj w₂ l ∧ G.Adj w₃ l)).erase l₁).card)
      obtain ⟨hl₂₁, hl₂_f⟩ := mem_erase.mp hl₂_mem
      obtain ⟨hl₂A, hl₂2, hl₂3⟩ := mem_filter.mp hl₂_f
      exact not_fanFourGraph_of_five hG hw₃₁.symm
        (fun h ↦ (mem_sdiff.mp hw₁Y).2 (mem_insert_of_mem (h.symm ▸ mem_of_mem_erase hl₂A)))
        hl₂₁.symm hw₂₁ hl₁2 hw₂₃ hl₂2 hl₁1 hl₁3.symm hl₂3
    have hsum3_le : degIn G X w₁ + degIn G X w₂ + degIn G X w₃ ≤ 2 * d - 1 := by
      rw [hdeg_A w₁ hw₁Y, hdeg_A w₂ hw₂, hdeg_A w₃ hw₃Y]
      by_cases h2 : (A.filter (fun l ↦ G.Adj w₂ l ∧ G.Adj w₃ l)).card ≤ 1
      · have hI : A.filter (G.Adj w₂) ∩ A.filter (G.Adj w₃) =
            A.filter (fun l ↦ G.Adj w₂ l ∧ G.Adj w₃ l) := by
          ext l; simp only [mem_inter, mem_filter]; tauto
        have hsum2 : degIn G A w₂ + degIn G A w₃ ≤ A.card + 1 := by
          rw [degIn_apply, degIn_apply, ← card_union_add_card_inter, hI]
          exact add_le_add
            (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) h2
        have h1 : degIn G A w₁ ≤ A.card := by rw [degIn_apply]; exact card_filter_le _ _
        omega
      · have h0 : A.filter (fun l ↦ G.Adj w₁ l ∧ G.Adj w₂ l ∧ G.Adj w₃ l) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun l hl ↦ h_triple ⟨by omega, l, hl⟩
        have hle_sum : degIn G A w₁ + degIn G A w₂ + degIn G A w₃ ≤ 2 * A.card := by
          simp_rw [degIn_apply, card_filter, ← sum_add_distrib]
          rw [mul_comm, ← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun l hl ↦ ?_
          have hnot : ¬ (G.Adj w₁ l ∧ G.Adj w₂ l ∧ G.Adj w₃ l) := fun h ↦
            (h0 ▸ notMem_empty l) (mem_filter.mpr ⟨hl, h⟩)
          split_ifs with h1 h2 h3 <;> try omega
          exact absurd ⟨h1, h2, h3⟩ hnot
        omega
    let T : Finset V := {w₁, w₂, w₃}
    have hT_sub : T ⊆ Y := fun z hz ↦ by
      simp only [T, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hT_card : T.card = 3 := by
      rw [card_insert_of_notMem (by simp [hne12, hw₃₁.symm]), card_pair hne32.symm]
    have hsum_T : T.sum (degIn G X) = degIn G X w₁ + degIn G X w₂ + degIn G X w₃ := by
      rw [sum_insert (by simp [hne12, hw₃₁.symm]), sum_insert (by simp [hne32.symm]),
        sum_singleton, add_assoc]
    exact h_lose_bd hT_sub (by rw [hT_card, hsum_T]; omega)
  let B := univ \ A; have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have huniv : A ∪ B = univ := union_sdiff_of_subset (subset_univ A)
  have hdegB : ∀ z ∈ B, degIn G B z ≤ 1 := fun z hzB ↦ by
    have hz_nA : z ∉ A := (mem_sdiff.mp hzB).2
    rw [degIn_apply]
    by_cases hzu : z = u
    · subst hzu
      refine (card_le_card (t := {c}) fun k hk ↦ ?_).trans (by simp)
      obtain ⟨hkB, hzk⟩ := mem_filter.mp hk; rw [mem_singleton]; by_contra hkc
      exact (mem_sdiff.mp hkB).2 (mem_erase.mpr ⟨hkc, (G.mem_neighborFinset z k).mpr hzk⟩)
    · by_cases hzc : z = c
      · subst hzc
        refine (card_le_card (t := {u}) fun k hk ↦ ?_).trans (by simp)
        obtain ⟨hkB, hzk⟩ := mem_filter.mp hk; rw [mem_singleton]; by_contra hku
        by_cases hkX : k ∈ X
        · exact (mem_sdiff.mp hkB).2 (mem_erase.mpr ⟨hzk.ne.symm, hkX⟩)
        · exact hcY k (mem_sdiff.mpr ⟨mem_univ k, by simp [hku, hkX]⟩) hzk
      · have hzY : z ∈ Y := mem_sdiff.mpr
          ⟨mem_univ z, by simp [hzu, show z ∉ X from fun h ↦ hz_nA (mem_erase.mpr ⟨hzc, h⟩)]⟩
        have hYd := hY_deg z hzY; rw [degIn_apply] at hYd
        refine (card_le_card (t := Y.filter (G.Adj z)) fun k hk ↦ ?_).trans hYd
        obtain ⟨hkB, hzk⟩ := mem_filter.mp hk
        have hku : k ≠ u := fun h ↦ (mem_sdiff.mp hzY).2
          (mem_insert_of_mem ((G.mem_neighborFinset u z).mpr (h ▸ hzk.symm)))
        have hkX : k ∉ X := fun h ↦ (mem_sdiff.mp hkB).2
          (mem_erase.mpr ⟨fun hkc ↦ hcY z hzY (hkc ▸ hzk.symm), h⟩)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ k, by simp [hku, hkX]⟩, hzk⟩
  exact iso_graphHn_of_parts_and_le hn hconn hspec (by omega) hdisj huniv hA_ind hdegB

private lemma crossEdgeCount_eq_mul_of_tight {d c y : ℕ} (_hc_le : c ≤ d * y)
    (h_prod : 4 * (2 * d + c) = 4 * (2 * d + d * y)) : c = d * y := by
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) h_prod; omega

private lemma iso_graphHn_of_case_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hG : fanFourGraph.Free G) (hconn : G.Connected)
    (hspec : fanFourSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {u : V}
    (hm : Fintype.card V * (Fintype.card V + 2) / 4 ≤
      (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
        crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hm_odd : Fintype.card V % 2 = 1 →
      ((Fintype.card V + 1) / 2) ^ 2 ≤
        (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
          crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hm_mod0 : Fintype.card V % 4 = 0 →
      Fintype.card V * (Fintype.card V + 2) / 4 + 1 ≤
        (G.neighborFinset u).card + 2 * inducedEdgeCount G (G.neighborFinset u) +
          crossEdgeCount G (G.neighborFinset u) (univ \ insert u (G.neighborFinset u)))
    (hX3 : partX3 G (G.neighborFinset u) = ∅)
    (hC0 : (partX2Center G (G.neighborFinset u)).card = 0) :
    Nonempty (G ≃g graphHn (Fintype.card V)) := by
  obtain ⟨hP4, h_sum_eq, hcardX, hX3c, h_uXY, _⟩ := neighborhood_partX3_empty_facts hG hX3 hm
  set n := Fintype.card V; set X := G.neighborFinset u; set Y := univ \ insert u X
  set d := X.card; set m := X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y
  change 6 ≤ n at hn; change n * (n + 2) / 4 ≤ m at hm
  change n % 2 = 1 → ((n + 1) / 2) ^ 2 ≤ m at hm_odd
  change n % 4 = 0 → n * (n + 2) / 4 + 1 ≤ m at hm_mod0
  change partX3 G X = ∅ at hX3; change (partX2Center G X).card = 0 at hC0
  change X.card + 2 * inducedEdgeCount G X + 2 * (partX0 G X).card + (partX1 G X).card +
    2 * (partX2Center G X).card = 3 * X.card at h_sum_eq
  change X.card = (partX0 G X).card + (partX1 G X).card + (partX2 G X).card +
    (partX3 G X).card at hcardX
  change (partX3 G X).card = 0 at hX3c; change n = 1 + X.card + Y.card at h_uXY
  have hd_def : X.card = d := rfl
  have hY_eq : Y.card = n - 1 - d := by omega
  have hX2_e : partX2 G X = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    have hC_e : partX2Center G X = ∅ := card_eq_zero.mp hC0
    obtain ⟨_, c, ⟨hc, _⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
      (mem_sdiff.mpr ⟨hw, hC_e ▸ notMem_empty w⟩)
    exact (hC_e ▸ notMem_empty c) hc
  have hX_split : X = partX0 G X ∪ partX1 G X := by
    have hu := partX_union_eq G X; rw [hX2_e, hX3, union_empty, union_empty] at hu; exact hu.symm
  have hdegX : ∀ z ∈ X, degIn G X z ≤ 1 := fun z hz ↦ by
    rw [hX_split] at hz; rcases mem_union.mp hz with hz0 | hz1
    · rw [(mem_partX0_iff.mp hz0).2]; omega
    · rw [(mem_partX1_iff.mp hz1).2.1]
  have hX2c : (partX2 G X).card = 0 := by rw [hX2_e, card_empty]
  have h_ind_eq : X.card + 2 * inducedEdgeCount G X = 2 * d - (partX0 G X).card := by omega
  have h_cross_bd : crossEdgeCount G X Y ≤ d * Y.card := by
    rw [crossEdgeCount_eq_sum_degIn_right, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ ↦ by rw [degIn_apply]; exact card_filter_le _ _
  have hd_le : d ≤ n - 1 := by omega
  have h21 := two_dvd_card_partX1 G X
  have hm_le_nat : m ≤ 2 * d - (partX0 G X).card + d * (n - 1 - d) := by rw [← hY_eq]; omega
  have hp0_le : (partX0 G X).card ≤ 2 * d := by omega
  have hm_le : (m : ℤ) ≤
      2 * (d : ℤ) - ((partX0 G X).card : ℤ) + (d : ℤ) * ((n : ℤ) - 1 - d) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, sub_zero] using
      ofNat_le_sub_mul_sub (c₂ := 0) (by simpa only [Nat.sub_zero] using hm_le_nat)
        hp0_le (Nat.zero_le _) hd_le (by omega)
  have h_odd_case : n % 2 = 1 →
      (partX0 G X).card = 0 ∧ 2 * d = n + 1 ∧ 4 * (m : ℤ) = ((n : ℤ) + 1) ^ 2 := fun hodd ↦ by
    have hm_o := hm_odd hodd
    have h4m_z : ((n : ℤ) + 1) ^ 2 ≤ 4 * (m : ℤ) := by
      have : (n + 1) / 2 * 2 = n + 1 := by omega
      exact_mod_cast (by nlinarith only [hm_o, this] : (n + 1) ^ 2 ≤ 4 * m)
    have hp0 : (partX0 G X).card = 0 := by
      by_contra hne0
      have hne_z : (1 : ℤ) ≤ (partX0 G X).card := by exact_mod_cast Nat.pos_of_ne_zero hne0
      nlinarith only [hm_le, h4m_z, hne_z, sq_nonneg (2 * (d : ℤ) - (n + 1))]
    have hp0_z : ((partX0 G X).card : ℤ) = 0 := by exact_mod_cast hp0
    have hd_eq : 2 * d = n + 1 := by
      have hsq0 : (2 * (d : ℤ) - (n + 1)) ^ 2 ≤ 0 := by nlinarith only [hm_le, h4m_z, hp0_z]
      have heq0 : 2 * (d : ℤ) - (n + 1) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      omega
    have hd_z : 2 * (d : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hd_eq
    exact ⟨hp0, hd_eq, by nlinarith only [hm_le, h4m_z, hp0_z, hd_z]⟩
  have hm_of_hp0 : (partX0 G X).card = 0 → m = 2 * d + crossEdgeCount G X Y := fun hp0 ↦ by
    change X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y = _
    rw [h_ind_eq, hp0, Nat.sub_zero]
  have h_tight : (partX0 G X).card = 0 ∧ crossEdgeCount G X Y = d * Y.card ∧ 4 ≤ d := by
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
    · have h4d : 4 * (n * (n + 2) / 4) = n * (n + 2) :=
        Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _)
      have h1 : n * (n + 2) + 4 ≤ 4 * m := by have := hm_mod0 h0; omega
      have h1z : (n : ℤ) * (n + 2) + 4 ≤ 4 * (m : ℤ) := by exact_mod_cast h1
      exfalso; nlinarith only [hm_le, h1z, sq_nonneg (2 * (d : ℤ) - (n + 1))]
    · obtain ⟨hp0, hd_eq, _⟩ := h_odd_case (by omega)
      have hd_even : 2 ∣ d := by rw [← hd_def, hcardX, hp0, hX2c, hX3c]; omega
      exfalso; omega
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      have h4d : 4 ∣ n * (n + 2) := ⟨(2 * k + 1) * (2 * k + 2), by rw [hk]; ring⟩
      have h1 : n * (n + 2) ≤ 4 * m := by have := Nat.mul_div_cancel' h4d; omega
      have h4m_z : (n : ℤ) * (n + 2) ≤ 4 * (m : ℤ) := by exact_mod_cast h1
      have hodd_sq : (1 : ℤ) ≤ (2 * (d : ℤ) - (n + 1)) ^ 2 := by
        rcases (by omega : 1 ≤ 2 * (d : ℤ) - (n + 1) ∨ 2 * (d : ℤ) - (n + 1) ≤ -1) with h | h <;>
          nlinarith only [h]
      have hp0 : (partX0 G X).card = 0 := by
        by_contra hne0
        have hne_z : (1 : ℤ) ≤ (partX0 G X).card := by exact_mod_cast Nat.pos_of_ne_zero hne0
        nlinarith only [hm_le, h4m_z, hodd_sq, hne_z]
      have hp0_z : ((partX0 G X).card : ℤ) = 0 := by exact_mod_cast hp0
      have hsq1 : (2 * (d : ℤ) - (n + 1)) ^ 2 = 1 := by
        have : (2 * (d : ℤ) - (n + 1)) ^ 2 ≤ 1 := by nlinarith only [hm_le, h4m_z, hp0_z]
        linarith only [this, hodd_sq]
      have hd_even : 2 ∣ d := by rw [← hd_def, hcardX, hp0, hX2c, hX3c]; omega
      have hd_eq : d = (n + 2) / 2 := by
        have : 2 * (d : ℤ) - (n + 1) = 1 ∨ 2 * (d : ℤ) - (n + 1) = -1 := sq_eq_one_iff.mp hsq1
        omega
      have hm_eq : 4 * (m : ℤ) = (n : ℤ) ^ 2 + 2 * n := by
        nlinarith only [hm_le, h4m_z, hp0_z, hsq1]
      have hcross_eq : crossEdgeCount G X Y = d * Y.card := by
        have h_nat : 4 * m = n ^ 2 + 2 * n := by exact_mod_cast hm_eq
        have h_prod : 4 * (2 * d + d * Y.card) = n ^ 2 + 2 * n := by
          rw [hY_eq, hd_eq, hk, show (4 * k + 2 + 2) / 2 = 2 * k + 2 by omega,
            show 4 * k + 2 - 1 - (2 * k + 2) = 2 * k - 1 by omega]
          zify [show 1 ≤ 2 * k by omega]; ring
        exact crossEdgeCount_eq_mul_of_tight h_cross_bd
          (by linarith only [h_nat, h_prod, hm_of_hp0 hp0])
      exact ⟨hp0, hcross_eq, by omega⟩
    · obtain ⟨hp0, hd_eq, hm_eq⟩ := h_odd_case (by omega)
      have hcross_eq : crossEdgeCount G X Y = d * Y.card := by
        have h_nat : 4 * m = (n + 1) ^ 2 := by exact_mod_cast hm_eq
        have h_sub : n - 1 - d = d - 2 := Nat.sub_eq_of_eq_add (by omega)
        have hd2 : 2 ≤ d := by linarith only [hd_eq, hn]
        have h_prod : 4 * (2 * d + d * Y.card) = (n + 1) ^ 2 := by
          rw [hY_eq, h_sub]; have hd_z : 2 * (d : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hd_eq
          zify [hd2]; nlinarith only [hd_z]
        exact crossEdgeCount_eq_mul_of_tight h_cross_bd
          (by linarith only [h_nat, h_prod, hm_of_hp0 hp0])
      exact ⟨hp0, hcross_eq, by linarith only [hd_eq, hn]⟩
  obtain ⟨hp0, hcross_eq, hd4⟩ := h_tight
  have hY_ind : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y, ¬ G.Adj w₁ w₂ := fun w₁ hw₁ w₂ hw₂ hadj12 ↦ by
    have hdeg_all : ∀ w ∈ Y, degIn G X w = d := fun w hw ↦ by
      by_contra! hne
      have hlt : degIn G X w < d :=
        lt_of_le_of_ne (by rw [degIn_apply]; exact card_filter_le _ _) hne
      have hsum_lt : crossEdgeCount G X Y < d * Y.card := by
        have hsum_eq : crossEdgeCount G X Y = degIn G X w + (Y.erase w).sum (degIn G X) := by
          rw [crossEdgeCount_eq_sum_degIn_right]
          conv_lhs => rw [← insert_erase hw, sum_insert (notMem_erase w Y)]
        have hrest : (Y.erase w).sum (degIn G X) ≤ (Y.card - 1) * d := by
          rw [← card_erase_of_mem hw, ← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun y _ ↦ by rw [degIn_apply]; exact card_filter_le _ _
        have h1Y : 1 ≤ Y.card := card_pos.mpr ⟨w, hw⟩
        have hmul_eq : (Y.card - 1) * d + d = d * Y.card := by
          (conv_rhs => rw [mul_comm, show Y.card = (Y.card - 1) + 1 by omega]); ring
        linarith only [hlt, hsum_eq, hrest, hmul_eq]
      omega
    have hadj_all : ∀ w ∈ Y, ∀ v ∈ X, G.Adj w v := fun w hw v hv ↦ by
      have hfilt : X.filter (G.Adj w) = X := eq_of_subset_of_card_le (filter_subset _ _)
        (by rw [← degIn_apply, hdeg_all w hw])
      exact (mem_filter.mp (hfilt ▸ hv)).2
    have hX1_eq : X = partX1 G X := by
      conv_lhs => rw [hX_split, card_eq_zero.mp hp0, empty_union]
    obtain ⟨v₁, hv₁⟩ := card_pos.mp (by omega : 0 < X.card)
    obtain ⟨v₂, ⟨hv₂, hv₁₂⟩, _⟩ := existsUnique_adj_of_mem_partX1 (hX1_eq ▸ hv₁)
    have hXY : ∀ v ∈ X, ∀ w ∈ Y, v ≠ w := fun v hv w hw h ↦
      (mem_sdiff.mp hw).2 (mem_insert_of_mem (h ▸ hv))
    have huY : ∀ w ∈ Y, u ≠ w := fun w hw h ↦ (mem_sdiff.mp hw).2 (h ▸ mem_insert_self u _)
    exact not_fanFourGraph_of_five hG (hXY v₂ hv₂ w₂ hw₂).symm (huY w₂ hw₂).symm (huY w₁ hw₁).symm
      (hadj_all w₂ hw₂ v₁ hv₁).symm (hadj_all w₁ hw₁ v₁ hv₁).symm hv₁₂
      ((G.mem_neighborFinset u v₁).mp hv₁).symm hadj12.symm (hadj_all w₁ hw₁ v₂ hv₂)
      ((G.mem_neighborFinset u v₂).mp hv₂).symm
  let A := insert u Y
  have hdisj : Disjoint A X := disjoint_left.mpr fun z hzA hzX ↦ by
    rcases mem_insert.mp hzA with rfl | hzY
    exacts [G.notMem_neighborFinset_self z hzX, (mem_sdiff.mp hzY).2 (mem_insert_of_mem hzX)]
  have huniv : A ∪ X = univ := by
    ext z
    simp only [mem_union, mem_insert, mem_sdiff, mem_univ, true_and, not_or, A, Y, iff_true]
    by_cases hzu : z = u <;> by_cases hzX : z ∈ X <;> simp [hzu, hzX]
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hadj ↦ by
    rcases mem_insert.mp hx with rfl | hxY <;> rcases mem_insert.mp hy with rfl | hyY
    exacts [G.ne_of_adj hadj rfl,
      (mem_sdiff.mp hyY).2 (mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj)),
      (mem_sdiff.mp hxY).2 (mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hadj.symm)),
      hY_ind x hxY y hyY hadj]
  exact iso_graphHn_of_parts_and_le hn hconn hspec (card_pos.mpr ⟨u, mem_insert_self u Y⟩)
    hdisj huniv hA_ind hdegX

private lemma iso_graphHn_of_connected_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V) (hG : fanFourGraph.Free G)
    (hconn : G.Connected)
    (hspec : fanFourSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g graphHn (Fintype.card V)) := by
  classical
  obtain ⟨x, u, hx_pos, _, hx_eig, _, hx_max⟩ := exists_max_perron_vector hconn
  obtain ⟨hm, hm8, hm_odd, hm_mod0⟩ :=
    neighborhood_bound_le_of_fanFourSpectralBound_le hn hspec hx_eig (hx_pos u) hx_max
  have hX3 : partX3 G (G.neighborFinset u) = ∅ :=
    partX3_eq_empty_of_fanFourGraph_free hn hG hspec hm hm8 hm_odd
  have hC_le := card_partX2Center_le_one_of_partX3_empty hn hG hm hX3
  rcases Nat.eq_zero_or_pos (partX2Center G (G.neighborFinset u)).card with hC0 | hC_pos
  · exact iso_graphHn_of_case_two hn hG hconn hspec hm hm_odd hm_mod0 hX3 hC0
  · exact iso_graphHn_of_case_one hn hG hconn hspec hm hm_odd hX3 (by omega)

/-- **Theorem 5.1**: If `G` is a finite simple graph on `n ≥ 6` vertices
containing no copy of $K_1 \vee P_4$ (`fanFourGraph.Free G`), then
`G.adjSpectralRadius ≤ fanFourSpectralBound n`, with equality if and only if
`Nonempty (G ≃g graphHn n)`. -/
theorem adjSpectralRadius_le_fanFourSpectralBound_of_fanFourGraph_free
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 6 ≤ Fintype.card V) (hG : fanFourGraph.Free G) :
    G.adjSpectralRadius ≤ fanFourSpectralBound (Fintype.card V) ∧
      (G.adjSpectralRadius = fanFourSpectralBound (Fintype.card V) ↔
        Nonempty (G ≃g graphHn (Fintype.card V))) := by
  classical
  let S : Finset (SimpleGraph V) := univ.filter (fun H ↦ fanFourGraph.Free H)
  have hGS : G ∈ S := mem_filter.mpr ⟨mem_univ G, hG⟩
  obtain ⟨M, hMS, hM_max⟩ :=
    S.exists_max_image (fun H : SimpleGraph V ↦ H.adjSpectralRadius) ⟨G, hGS⟩
  have hM_free : fanFourGraph.Free M := (mem_filter.mp hMS).2
  have hM_max' : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      fanFourGraph.Free H → @adjSpectralRadius V _ H dH ≤ M.adjSpectralRadius :=
    fun H dH hH ↦ (adjSpectralRadius_congr dH _).trans_le
      (hM_max H (mem_filter.mpr ⟨mem_univ H, hH⟩))
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hM_conn : M.Connected := connected_of_max_fanFourGraph_free hM_free hM_max'
  have hM_spec : fanFourSpectralBound (Fintype.card V) ≤ M.adjSpectralRadius := by
    let e : (Fin (hnPartA (Fintype.card V)) ⊕
        ((Fin (hnPartB (Fintype.card V)) × Fin 2) ⊕ Fin (hnPartC (Fintype.card V)))) ≃ V :=
      (Fintype.equivFinOfCardEq (card_graphHn_vertex (by omega))).trans (Fintype.equivFin V).symm
    let K : SimpleGraph V := (graphHn (Fintype.card V)).map e.toEmbedding
    have hK_iso : K ≃g graphHn (Fintype.card V) := (Iso.map e (graphHn (Fintype.card V))).symm
    have hK_free : fanFourGraph.Free K := fun ⟨f⟩ ↦
      fanFourGraph_free_graphHn (Fintype.card V)
        ⟨⟨⟨fun x ↦ hK_iso (f x), fun h ↦ hK_iso.map_rel_iff.mpr (f.toHom.map_adj h)⟩,
          hK_iso.injective.comp f.injective⟩⟩
    rw [← show K.adjSpectralRadius = fanFourSpectralBound (Fintype.card V) by
      rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ inferInstance _ hK_iso,
        adjSpectralRadius_graphHn hn]]
    exact hM_max' K inferInstance hK_free
  obtain ⟨isoM⟩ := @iso_graphHn_of_connected_ge V _ M inferInstance hn hM_free hM_conn hM_spec
  have hM_eq : M.adjSpectralRadius = fanFourSpectralBound (Fintype.card V) := by
    rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ inferInstance _ isoM, adjSpectralRadius_graphHn hn]
  have hGM : G.adjSpectralRadius ≤ M.adjSpectralRadius :=
    (adjSpectralRadius_congr _ (Classical.decRel G.Adj)).trans_le (hM_max G hGS)
  refine ⟨hGM.trans_eq hM_eq, ⟨fun heq ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩⟩
  · have hG_max : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
        fanFourGraph.Free H → @adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius :=
      fun H dH hH ↦ by rw [heq, ← hM_eq]; exact hM_max' H dH hH
    exact iso_graphHn_of_connected_ge hn hG (connected_of_max_fanFourGraph_free hG hG_max) heq.ge
  · rw [iso.adjSpectralRadius_eq, adjSpectralRadius_graphHn hn]

/-- Joint non-vacuity witnesses for Theorem 5.1 across all four congruence
classes modulo `4` (`n ∈ {6, 7, 8, 9}`). -/
theorem exists_fanFourGraph_free_eq_fanFourSpectralBound_mod_four :
    ∀ n ∈ ({6, 7, 8, 9} : Finset ℕ),
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = n ∧ fanFourGraph.Free G ∧
          G.adjSpectralRadius = fanFourSpectralBound n := by
  intro n hn
  have h6 : 6 ≤ n := by
    simp only [mem_insert, mem_singleton] at hn; rcases hn with rfl | rfl | rfl | rfl <;> omega
  exact ⟨Fin (hnPartA n) ⊕ ((Fin (hnPartB n) × Fin 2) ⊕ Fin (hnPartC n)), inferInstance,
    graphHn n, inferInstance, card_graphHn_vertex (by omega),
    fanFourGraph_free_graphHn n, adjSpectralRadius_graphHn h6⟩

end Papers.arxiv_2406_17820

end
