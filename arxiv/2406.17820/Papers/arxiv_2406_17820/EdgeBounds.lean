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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2406_17820.MinDegreeBounds

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Extremal Edge Bound for `DCC₁`-Free Graphs and Bipartite Equality

This module proves Lemma 4.1 of Xu and Zhou (`arXiv:2406.17820`): via Bondy's
longest-cycle external-edge analysis at `n = 6` and Czipszer's minimum-degree bound for `n ≥ 7`,
every `n`-vertex `DCC₁`-free graph (`n ≥ 6`) has at most `3 * n - 9` edges, with equality in the
bipartite case if and only if the graph is isomorphic to `graphK3 n` ($K_{3, n-3}$).

## Main declarations

* `card_edgeFinset_le_of_not_hasDCC1`: Lemma 4.1 edge upper bound `G.edgeFinset.card ≤ 3 * n - 9`
  for `6 ≤ n` and `¬ HasDCC1 G`.
* `card_edgeFinset_eq_iff_iso_graphK3_of_isBipartite`: Lemma 4.1 bipartite equality
  characterization `G.edgeFinset.card = 3 * n - 9 ↔ Nonempty (G ≃g graphK3 n)`.

## Source correspondence

* Section 4 (`\label{cdouble2}`, lines 453–475): Bondy's longest-cycle external-edge bound at
  order `6`, `card_edgeFinset_le_of_not_hasDCC1`, and
  `card_edgeFinset_eq_iff_iso_graphK3_of_isBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph

private lemma cycle_detour_isCycle {V : Type*} {G : SimpleGraph V} {S : Set V} {x y a b : V}
    {q : G.Walk x y} (hq : q.IsPath) (hqS : ∀ z ∈ q.support, z ∉ S) (hb : b ∈ S) (hab : a ≠ b)
    (hax : G.Adj a x) (hyb : G.Adj y b) {r : G.Walk b a} (hr : r.IsPath)
    (hrS : ∀ z ∈ r.support, z ∈ S) : (Walk.cons hax ((q.concat hyb).append r)).IsCycle := by
  refine isCycle_cons_of_isPath ?_ ?_ hax
  · rw [Walk.isPath_append]
    refine ⟨(Walk.isPath_concat hyb).mpr ⟨hq, fun hm ↦ hqS b hm hb⟩, hr.tail, ?_⟩
    rw [Walk.support_concat]; intro z hz1 hz2
    rcases List.mem_append.mp hz1 with hzq | hzb
    · exact hqS z hzq (hrS z (List.mem_of_mem_tail hz2))
    · rw [List.mem_singleton.mp hzb] at hz2
      exact (List.nodup_cons.mp (r.cons_tail_support ▸ hr.support_nodup)).1 hz2
  · rw [Walk.length_append, Walk.length_concat]
    have := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := r) hab.symm); omega

private lemma two_mul_add_two_le_of_max_isCycle {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {C : G.Walk u₀ u₀} (hc : C.IsCycle)
    (hmax : ∀ v : V, ∀ c' : G.Walk v v, c'.IsCycle → c'.length ≤ C.length)
    {x y a b : V} {q : G.Walk x y} (hq : q.IsPath) (hqC : ∀ z ∈ q.support, z ∉ C.support)
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) (hax : G.Adj a x) (hyb : G.Adj y b) :
    2 * (q.length + 2) ≤ C.length := by
  classical
  let C' := C.rotate a ha; have hc' : C'.IsCycle := hc.rotate ha
  have hb' : b ∈ C'.support := (C.mem_support_rotate_iff a ha).mpr hb
  let p₁ := C'.takeUntil b hb'; let p₂ := C'.dropUntil b hb'
  have happ : p₁.append p₂ = C' := C'.take_spec hb'
  have hp₁ := Walk.IsCycle.isPath_of_append_left (Walk.not_nil_of_ne hab.symm) (happ ▸ hc')
  have hp₂ := Walk.IsCycle.isPath_of_append_right (Walk.not_nil_of_ne hab) (happ ▸ hc')
  have hp₁_s : ∀ z ∈ p₁.support, z ∈ C.support := fun z hz ↦
    (C.mem_support_rotate_iff a ha).mp ((C'.support_takeUntil_subset_support hb') hz)
  have hp₂_s : ∀ z ∈ p₂.support, z ∈ C.support := fun z hz ↦
    (C.mem_support_rotate_iff a ha).mp ((C'.support_dropUntil_subset_support hb') hz)
  have l1 := hmax a _ (cycle_detour_isCycle (S := {z | z ∈ C.support}) hq hqC hb hab hax hyb hp₂
    hp₂_s)
  have l2 := hmax a _ (cycle_detour_isCycle (S := {z | z ∈ C.support}) hq hqC hb hab hax hyb
    hp₁.reverse fun z hz ↦ hp₁_s z (by simpa using hz))
  simp only [Walk.length_cons, Walk.length_append, Walk.length_concat, Walk.length_reverse] at l1 l2
  have hsum : p₁.length + p₂.length = C.length := by
    rw [← Walk.length_append, happ, C.length_rotate a ha]
  omega

private lemma mem_tail_toFinset_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u₀ : V}
    {C : G.Walk u₀ u₀} (hc : C.IsCycle) (z : V) :
    z ∈ C.support.tail.toFinset ↔ z ∈ C.support := by
  rw [List.mem_toFinset]
  exact (eq_or_ne z u₀).elim (fun h ↦ ⟨List.mem_of_mem_tail, fun _ ↦ h ▸ C.end_mem_tail_support
    hc.not_nil⟩) fun h ↦ ⟨List.mem_of_mem_tail, fun hm ↦ (C.mem_support_iff.mp hm).resolve_left h⟩

private lemma degIn_cycle_le_div_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u₀ : V} {C : G.Walk u₀ u₀} (hc : C.IsCycle)
    (hmax : ∀ v : V, ∀ c' : G.Walk v v, c'.IsCycle → c'.length ≤ C.length) {x : V}
    (hx : x ∉ C.support) : degIn G C.support.tail.toFinset x ≤ C.length / 2 := by
  have hc3 : 3 ≤ C.length := hc.three_le_length
  let I := (Finset.range C.length).filter (fun i ↦ G.Adj x (C.getVert i))
  have hI_card : I.card = degIn G C.support.tail.toFinset x := by
    rw [degIn_apply]
    refine Finset.card_bij (fun i _ ↦ C.getVert i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨(mem_tail_toFinset_isCycle hc _).mpr
        (C.getVert_mem_support i), (Finset.mem_filter.mp hi).2⟩)
      (fun i hi j hj hij ↦ hc.getVert_injOn'
        (by have := Finset.mem_range.mp (Finset.mem_of_mem_filter i hi); simp; omega)
        (by have := Finset.mem_range.mp (Finset.mem_of_mem_filter j hj); simp; omega) hij)
      fun w hw ↦ ?_
    obtain ⟨i, hiw, hile⟩ := Walk.mem_support_iff_exists_getVert.mp
      ((mem_tail_toFinset_isCycle hc w).mp (Finset.mem_filter.mp hw).1)
    rcases eq_or_lt_of_le hile with rfl | hilt
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [← hiw] using (Finset.mem_filter.mp hw).2⟩, by simpa using hiw⟩
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt,
        hiw ▸ (Finset.mem_filter.mp hw).2⟩, hiw⟩
  let step : ℕ → ℕ := fun i ↦ (i + 1) % C.length
  have hstep_inj : Set.InjOn step (I : Set ℕ) := fun i hi j hj hij ↦ by
    have := Finset.mem_range.mp (Finset.mem_of_mem_filter i hi)
    have := Finset.mem_range.mp (Finset.mem_of_mem_filter j hj)
    dsimp [step] at hij
    rcases eq_or_lt_of_le (by omega : i + 1 ≤ C.length) with hi1 | hi1 <;>
      rcases eq_or_lt_of_le (by omega : j + 1 ≤ C.length) with hj1 | hj1 <;>
      simp_all only [Nat.mod_self, Nat.mod_eq_of_lt] <;> omega
  let J := I.image step
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun j hjI hjJ ↦ by
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hjJ
    have hi_lt : i < C.length := Finset.mem_range.mp (Finset.mem_of_mem_filter i hiI)
    have hadj_xi : G.Adj x (C.getVert i) := (Finset.mem_filter.mp hiI).2
    have hadj_xj : G.Adj x (C.getVert (i + 1)) := by
      have h := (Finset.mem_filter.mp hjI).2; dsimp [step] at h
      rcases eq_or_lt_of_le (by omega : i + 1 ≤ C.length) with heq | hlt
      · rwa [heq, Nat.mod_self, Walk.getVert_zero, ← Walk.getVert_length C, ← heq] at h
      · rwa [Nat.mod_eq_of_lt hlt] at h
    let b := C.getVert i; let a := C.getVert (i + 1); have hb_s := C.getVert_mem_support i
    let C' := C.rotate b hb_s; have hc' : C'.IsCycle := hc.rotate hb_s
    have hedge' : s(b, a) ∈ C'.edges := (C.rotate_edges b hb_s).perm.mem_iff.mpr <| by
      have hi_e : i < C.edges.length := by simpa using hi_lt
      rw [← C.getElem_edges hi_e]; exact List.getElem_mem hi_e
    have hlen' : C'.length = C.length := C.length_rotate b hb_s
    have hchoice : a = C'.snd ∨ a = C'.penultimate := by
      rw [← C'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.mem_cons] at hedge'
      refine hedge'.imp (fun hhd ↦ (Sym2.eq_iff.mp hhd).elim (·.2) fun h' ↦
        False.elim ((C'.adj_snd hc'.not_nil).ne h'.1)) fun htl ↦ ?_
      have hp := hc'.isPath_tail.mk_end_mem_edges_iff (w := a)
      rw [C'.penultimate_tail_eq_penultimate (by omega)] at hp; exact (hp.mp htl).1
    obtain ⟨r, hr, hr_len, hr_sub⟩ : ∃ r : G.Walk b a, r.IsPath ∧ r.length = C.length - 1 ∧
        ∀ z ∈ r.support, z ∈ C.support := hchoice.elim
      (fun hs ↦ ⟨C'.tail.reverse.copy rfl hs.symm, (Walk.isPath_copy _ _ _).mpr
        hc'.isPath_tail.reverse, by rw [Walk.length_copy, Walk.length_reverse, Walk.length_tail,
          hlen'], fun z hz ↦ by
          rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
          exact (C.mem_support_rotate_iff b hb_s).mp (List.mem_of_mem_tail
            (C'.support_tail_of_not_nil hc'.not_nil ▸ hz))⟩)
      fun hp ↦ ⟨C'.dropLast.copy rfl hp.symm, (Walk.isPath_copy _ _ _).mpr hc'.isPath_dropLast,
        by rw [Walk.length_copy, Walk.length_dropLast, hlen'], fun z hz ↦ by
          rw [Walk.support_copy] at hz
          exact (C.mem_support_rotate_iff b hb_s).mp (List.mem_of_mem_dropLast
            (C'.support_dropLast hc'.not_nil ▸ hz))⟩
    have hle := hmax a _ (cycle_detour_isCycle (S := {z | z ∈ C.support}) Walk.IsPath.nil
      (fun z hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx) hb_s
      (C.adj_getVert_succ hi_lt).ne.symm hadj_xj.symm hadj_xi hr hr_sub)
    simp only [Walk.length_cons, Walk.length_append, Walk.length_concat, Walk.length_nil,
      hr_len] at hle; omega
  have hsub : I ∪ J ⊆ Finset.range C.length :=
    Finset.union_subset (Finset.filter_subset _ (Finset.range C.length)) fun j hj ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have h2le : I.card + J.card ≤ C.length := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range C.length)
  have hJ_card : J.card = I.card := Finset.card_image_of_injOn hstep_inj
  omega

private lemma card_edgeFinset_le_nine_of_card_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 6) (hG : ¬ HasDCC1 G) :
    G.edgeFinset.card ≤ 9 := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hacyc : G.IsAcyclic
  · have hle := hacyc.ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card, hcard, ← G.coe_edgeFinset, Set.ncard_coe_finset] at hle; omega
  · obtain ⟨u₀, c₀, hc₀⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
    let Lset : Set ℕ := {m | ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = m}
    have hLfin : Lset.Finite := (Set.finite_le_nat 6).subset fun m ⟨v, c, hc, hm⟩ ↦ by
      have hlen : c.support.tail.length = c.length := by
        rw [← c.support_tail_of_not_nil hc.not_nil, Walk.length_support, Walk.length_tail]
        have := hc.three_le_length; omega
      have := hc.support_nodup.length_le_card; dsimp; omega
    obtain ⟨_, ⟨⟨u, C, hc, rfl⟩, hmax_set⟩⟩ := hLfin.exists_maximal ⟨c₀.length, u₀, c₀, hc₀, rfl⟩
    have hmax : ∀ v : V, ∀ c' : G.Walk v v, c'.IsCycle → c'.length ≤ C.length := fun v c' hc' ↦
      le_of_not_gt fun hgt ↦ not_le.mpr hgt (hmax_set ⟨v, c', hc', rfl⟩ hgt.le)
    let S := C.support.tail.toFinset
    have hScard : S.card = C.length := by
      rw [List.toFinset_card_of_nodup hc.support_nodup, ← C.support_tail_of_not_nil hc.not_nil,
        Walk.length_support, Walk.length_tail]; have := hc.three_le_length; omega
    have hc3 : 3 ≤ C.length := hc.three_le_length
    have hc6 : C.length ≤ 6 := hScard ▸ hcard ▸ Finset.card_le_univ S
    have hSc_card : (Finset.univ \ S).card = 6 - C.length := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ,
        hcard, hScard]
    have hdeg_in : ∀ v ∈ S, degIn G S v ≤ 3 := fun v hv ↦ le_of_not_gt fun h4 ↦
      hG (hasDCC1_of_cycle_four_neighbors hc ((mem_tail_toFinset_isCycle hc v).mp hv)
        (S.filter (G.Adj v)) (degIn_apply G S v ▸ h4) fun w hw ↦
        ⟨(mem_tail_toFinset_isCycle hc w).mp (Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2⟩)
    have hEin_deg : 2 * (G.induce (S : Set V)).edgeFinset.card ≤ 3 * C.length := by
      rw [← sum_degIn_self_eq_twice_card_edgeFinset_induce]
      exact (Finset.sum_le_sum hdeg_in).trans (by rw [Finset.sum_const, smul_eq_mul, hScard]; omega)
    have hEin_ch : (G.induce (S : Set V)).edgeFinset.card ≤ C.length.choose 2 := by
      simpa [hScard] using (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
    have hEout_ch : (G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset.card ≤
        (6 - C.length).choose 2 := by
      simpa [hcard, hScard] using
        (G.induce ((Finset.univ \ S : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
    have hcross_le : (∑ x ∈ Finset.univ \ S, degIn G S x) ≤ (6 - C.length) * (C.length / 2) :=
      (Finset.sum_le_sum fun x hx ↦ degIn_cycle_le_div_two hc hmax fun hm ↦
        (Finset.mem_sdiff.mp hx).2 ((mem_tail_toFinset_isCycle hc x).mpr hm)).trans
        (by rw [Finset.sum_const, smul_eq_mul, hSc_card])
    have hpart := card_edgeFinset_eq_induce_add_sum_degIn G S
    have hlen_eq : C.length = 3 ∨ C.length = 4 ∨ C.length = 5 ∨ C.length = 6 := by omega
    rcases hlen_eq with hclen | hclen | hclen | hclen
    · rw [hclen] at hEin_ch hEout_ch hcross_le; simp only [Nat.choose] at hEin_ch hEout_ch; omega
    · have hEout1 : (G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset.card ≤ 1 := by
        rw [hclen] at hEout_ch; exact hEout_ch
      obtain ⟨x, y, hxy_ne, hSc_eq⟩ := Finset.card_eq_two.mp (hclen ▸ hSc_card)
      have hx_not : x ∉ C.support := fun hm ↦
        (Finset.mem_sdiff.mp (hSc_eq ▸ Finset.mem_insert_self x {y})).2
          ((mem_tail_toFinset_isCycle hc x).mpr hm)
      have hy_not : y ∉ C.support := fun hm ↦
        (Finset.mem_sdiff.mp (hSc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
          ((mem_tail_toFinset_isCycle hc y).mpr hm)
      have hx_le2 : degIn G S x ≤ 2 := by simpa [hclen] using degIn_cycle_le_div_two hc hmax hx_not
      have hy_le2 : degIn G S y ≤ 2 := by simpa [hclen] using degIn_cycle_le_div_two hc hmax hy_not
      have hsum_xy : (∑ z ∈ Finset.univ \ S, degIn G S z) = degIn G S x + degIn G S y := by
        rw [hSc_eq, Finset.sum_pair hxy_ne]
      rcases le_or_gt (G.induce (S : Set V)).edgeFinset.card 5 with hEin5 | hEin6
      · by_cases hadj_xy : G.Adj x y
        · have hxy3 : degIn G S x + degIn G S y ≤ 3 := le_of_not_gt fun h4 ↦ by
            obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp
              (by rw [← degIn_apply]; omega : 1 < (S.filter (G.Adj x)).card)
            obtain ⟨b, hb⟩ := Finset.card_pos.mp
              (by rw [← degIn_apply]; omega : 0 < (S.filter (G.Adj y)).card)
            obtain ⟨a, ha, hab⟩ : ∃ a ∈ S.filter (G.Adj x), a ≠ b :=
              if h : a₁ = b then ⟨a₂, ha₂, h ▸ ha12.symm⟩ else ⟨a₁, ha₁, h⟩
            rw [Finset.mem_filter] at ha hb
            have h6 := two_mul_add_two_le_of_max_isCycle hc hmax hadj_xy.isPath_toWalk
              (by intro z hz; simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl <;> assumption)
              ((mem_tail_toFinset_isCycle hc a).mp ha.1)
              ((mem_tail_toFinset_isCycle hc b).mp hb.1) hab ha.2.symm hb.2
            simp only [Adj.toWalk, Walk.length_cons, Walk.length_nil] at h6; omega
          omega
        · have hE0 : (G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro e he
            induction e using Sym2.ind with | _ u₁ u₂
            have ha : G.Adj u₁.1 u₂.1 := mem_edgeFinset.mp he
            have hu1 : u₁.1 = x ∨ u₁.1 = y := by simpa [hSc_eq] using u₁.2
            have hu2 : u₂.1 = x ∨ u₂.1 = y := by simpa [hSc_eq] using u₂.2
            rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> rw [h1, h2] at ha
            · exact G.loopless.irrefl x ha
            · exact hadj_xy ha
            · exact hadj_xy ha.symm
            · exact G.loopless.irrefl y ha
          rw [hE0, Finset.card_empty] at hpart; omega
      · have hEin_eq : (G.induce (S : Set V)).edgeFinset.card = 6 := by omega
        have hall3 : ∀ v ∈ S, degIn G S v = 3 := (Finset.sum_eq_sum_iff_of_le hdeg_in).mp (by
          rw [sum_degIn_self_eq_twice_card_edgeFinset_induce, hEin_eq, Finset.sum_const,
            smul_eq_mul, hScard, hclen])
        have hK4 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := fun a ha b hb hab ↦ by
          have heq : S.filter (G.Adj a) = S.erase a := Finset.eq_of_subset_of_card_le
            (fun w hw ↦ Finset.mem_erase.mpr
              ⟨(Finset.mem_filter.mp hw).2.ne.symm, (Finset.mem_filter.mp hw).1⟩)
            (by rw [Finset.card_erase_of_mem ha, hScard, hclen, ← degIn_apply, hall3 a ha])
          exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).2
        have hdeg1 : ∀ z ∈ Finset.univ \ S, degIn G S z ≤ 1 := fun z hz ↦ le_of_not_gt fun hz2 ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (degIn_apply G S z ▸ hz2)
          rw [Finset.mem_filter] at ha hb
          have hrem2 : (S \ {a, b}).card = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr fun w hw ↦ by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact ha.1
              · exact Finset.mem_singleton.mp hw' ▸ hb.1, Finset.card_pair hab, hScard, hclen]
          obtain ⟨u₁, u₂, hu12, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
          have hu1 : u₁ ∈ S \ {a, b} := hrem_eq ▸ Finset.mem_insert_self u₁ {u₂}
          have hu2 : u₂ ∈ S \ {a, b} :=
            hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu1 hu2
          have hz_not : z ∉ S := (Finset.mem_sdiff.mp hz).2
          let q5 : G.Walk z b :=
            Walk.cons ha.2 <| Walk.cons (hK4 a ha.1 u₁ hu1.1 (Ne.symm hu1.2.1)) <|
            Walk.cons (hK4 u₁ hu1.1 u₂ hu2.1 hu12) <|
            Walk.cons (hK4 u₂ hu2.1 b hb.1 hu2.2.2) Walk.nil
          have hq5 : q5.IsPath := by
            rw [Walk.isPath_def]; change [z, a, u₁, u₂, b].Nodup
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true]
            exact ⟨⟨fun h ↦ hz_not (h ▸ ha.1), fun h ↦ hz_not (h ▸ hu1.1),
              fun h ↦ hz_not (h ▸ hu2.1), fun h ↦ hz_not (h ▸ hb.1)⟩,
              ⟨Ne.symm hu1.2.1, Ne.symm hu2.2.1, hab⟩, ⟨hu12, hu1.2.2⟩, hu2.2.2⟩
          have hle5 := hmax b _ (isCycle_cons_of_isPath hq5 (by simp [q5]) hb.2.symm)
          simp only [q5, Walk.length_cons, Walk.length_nil] at hle5; omega
        have := (Finset.sum_le_sum hdeg1).trans
          (by rw [Finset.sum_const, smul_eq_mul, hSc_card, hclen]); omega
    · have hc5 : (6 - 5).choose 2 = 0 := rfl
      rw [hclen] at hEin_deg hEout_ch hcross_le; rw [hc5] at hEout_ch; omega
    · have hc6' : (6 - 6).choose 2 = 0 := rfl
      rw [hclen] at hEin_deg hEout_ch hcross_le; rw [hc6'] at hEout_ch; omega

private lemma card_edgeFinset_le_dcc1_aux :
    ∀ k : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = k + 6 → ¬ HasDCC1 G → G.edgeFinset.card ≤ 3 * (k + 6) - 9
  | 0, _, _, _, _, hcard, hG => card_edgeFinset_le_nine_of_card_six hcard hG
  | k + 1, V, _, G, _, hcard, hG => by
    classical
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hmin : G.minDegree ≤ 3 := le_of_not_gt fun h4 ↦ hG (hasDCC1_of_four_le_minDegree h4)
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hcard' : Fintype.card {x : V | x ≠ v} = k + 6 := by
      rw [card_induce_ne_verts v, hcard]; omega
    have ih := card_edgeFinset_le_dcc1_aux k hcard' (G := G.induce {x : V | x ≠ v})
      (fun h ↦ hG (h.of_embedding (.induce _)))
    have hedge := card_edgeFinset_eq_induce_ne_add_degree G v; omega

/-- Any finite graph on `n ≥ 6` vertices containing no `DCC₁` has at most `3 * n - 9` edges
(Lemma 4.1 `\label{cdouble2}`). -/
theorem card_edgeFinset_le_of_not_hasDCC1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V) (hG : ¬ HasDCC1 G) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 9 := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 6 := ⟨Fintype.card V - 6, by omega⟩
  rw [hk]; exact card_edgeFinset_le_dcc1_aux k hk hG

private lemma iso_card_edgeFinset_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  refine Finset.card_bij (fun x _ ↦ Sym2.map e x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) fun y hy ↦ ?_
  · induction x using Sym2.ind with | _ a b
    exact mem_edgeFinset.mpr (e.map_rel_iff.mpr (mem_edgeFinset.mp hx))
  · induction y using Sym2.ind with | _ a b
    exact ⟨s(e.symm a, e.symm b),
      mem_edgeFinset.mpr (e.symm.map_rel_iff.mpr (mem_edgeFinset.mp hy)), by simp⟩

private lemma iso_completeBipartiteGraph_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {a b : ℕ} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hA : A.card = a) (hB : B.card = b) (hedge : G.edgeFinset.card = a * b) :
    Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  have hall_deg : ∀ v ∈ A, G.degree v = B.card :=
    (Finset.sum_eq_sum_iff_of_le fun v hv ↦ isBipartiteWith_degree_le hbip hv).mp (by
      rw [isBipartiteWith_sum_degrees_eq_card_edges hbip, hedge, Finset.sum_const, smul_eq_mul,
        hA, hB])
  have hall_adj : ∀ v ∈ A, ∀ w ∈ B, G.Adj v w := fun v hv w hw ↦ by
    have heq : G.neighborFinset v = B := Finset.eq_of_subset_of_card_le
      (isBipartiteWith_neighborFinset_subset hbip hv)
      (by rw [card_neighborFinset_eq_degree, hall_deg v hv])
    exact (mem_neighborFinset _ _ _).mp (heq ▸ hw)
  have hmemB : ∀ x : V, x ∉ A → x ∈ B := fun x hxA ↦
    (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left hxA
  have eA : A ≃ Fin a := Fintype.equivFinOfCardEq (by simp [hA])
  have eB : B ≃ Fin b := Fintype.equivFinOfCardEq (by simp [hB])
  refine ⟨{
    toFun := fun x ↦ if hx : x ∈ A then Sum.inl (eA ⟨x, hx⟩) else Sum.inr (eB ⟨x, hmemB x hx⟩)
    invFun := fun | .inl i => (eA.symm i).1 | .inr j => (eB.symm j).1
    left_inv := fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
    right_inv := by rintro (i | j) <;> [simp [(eA.symm i).2];
      simp [Finset.disjoint_right.mp hdisj (eB.symm j).2]]
    map_rel_iff' := fun {x y} ↦ by
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simpa [hx, hy] using
          fun hadj ↦ Finset.disjoint_left.mp hdisj hy (hbip.mem_of_mem_adj hx hadj)
      · simp [hx, hy, hall_adj x hx y (hmemB y hy)]
      · simp [hx, hy, (hall_adj y hy x (hmemB x hx)).symm]
      · simpa [hx, hy] using
          fun hadj ↦ hy (hbip.mem_of_mem_adj' (hmemB x hx) hadj.symm)
  }⟩

private lemma extend_bipartition_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {X Y : Finset V} {b : ℕ} (hvX : v ∉ X) (hvY : v ∉ Y)
    (hdisj : Disjoint X Y) (hcover : ∀ x : V, x ≠ v → x ∈ X ∨ x ∈ Y)
    (hadj₀ : ∀ x y : V, x ≠ v → y ≠ v → (G.Adj x y ↔ (x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X)))
    (hNv : G.neighborFinset v ⊆ X) (hX : X.card = 3) (hY : Y.card = b)
    (hedge : G.edgeFinset.card = 3 * (b + 1)) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin (b + 1))) := by
  classical
  let B := insert v Y
  have hdisj' : Disjoint X B := Finset.disjoint_insert_right.mpr ⟨hvX, hdisj⟩
  have hunion' : X ∪ B = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true, B]
    exact (eq_or_ne x v).elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦ (hcover x h).imp id Or.inr
  have hbip' : G.IsBipartiteWith (X : Set V) (B : Set V) :=
    ⟨by exact_mod_cast hdisj', fun x y h ↦ by
      by_cases hxv : x = v
      · rw [hxv] at h ⊢
        exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self v Y),
          Finset.mem_coe.mpr (hNv ((mem_neighborFinset _ _ _).mpr h))⟩
      · by_cases hyv : y = v
        · rw [hyv] at h ⊢
          exact Or.inl ⟨Finset.mem_coe.mpr (hNv ((mem_neighborFinset _ _ _).mpr h.symm)),
            Finset.mem_coe.mpr (Finset.mem_insert_self v Y)⟩
        · exact ((hadj₀ x y hxv hyv).mp h).imp
            (fun ⟨hx, hy⟩ ↦ ⟨hx, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy)⟩)
            (fun ⟨hx, hy⟩ ↦ ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx), hy⟩)⟩
  exact iso_completeBipartiteGraph_of_partition hdisj' hunion' hbip' hX
    (by rw [Finset.card_insert_of_notMem hvY, hY]) hedge

private lemma bipartite_eq_iso_graphK3_aux :
    ∀ k : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = k + 6 → ¬ HasDCC1 G → G.IsBipartite →
      G.edgeFinset.card = 3 * (k + 6) - 9 → Nonempty (G ≃g graphK3 (k + 6))
  | 0, V, _, G, _, hcard, _, hbip, hedge => by
    classical
    obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
    let A : Finset V := Finset.univ.filter (· ∈ s); let B : Finset V := Finset.univ \ A
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hbipAB : G.IsBipartiteWith (A : Set V) (B : Set V) := ⟨by exact_mod_cast hdisj,
      fun x y hadj ↦ (hst.mem_of_adj hadj).imp
        (fun ⟨hxs, hyt⟩ ↦ ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxs⟩),
          Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
            fun hyA ↦ Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp hyA).2 hyt⟩)⟩)
        (fun ⟨hxt, hys⟩ ↦ ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
            fun hxA ↦ Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp hxA).2 hxt⟩),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hys⟩)⟩)⟩
    have hsum_card : A.card + B.card = 6 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
    have hle_prod : G.edgeFinset.card ≤ A.card * B.card := by
      rw [← isBipartiteWith_sum_degrees_eq_card_edges hbipAB]
      exact (Finset.sum_le_sum fun v hv ↦ isBipartiteWith_degree_le hbipAB hv).trans
        (by rw [Finset.sum_const, smul_eq_mul])
    have hA : A.card = 3 := by nlinarith
    rw [graphK3_def]
    exact iso_completeBipartiteGraph_of_partition hdisj hunion hbipAB hA (by omega) (by omega)
  | k + 1, V, _, G, _, hcard, hG, hbip, hedge => by
    classical
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hmin : G.minDegree ≤ 3 := le_of_not_gt fun h4 ↦ hG (hasDCC1_of_four_le_minDegree h4)
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    let G' := G.induce {x : V | x ≠ v}
    have hcard' : Fintype.card {x : V | x ≠ v} = k + 6 := by
      rw [card_induce_ne_verts v, hcard]; omega
    have hG' : ¬ HasDCC1 G' := fun h ↦ hG (h.of_embedding (.induce _))
    have hbip' : G'.IsBipartite := by
      obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
      exact (IsBipartiteWith.mk (G := G') (s := {x | x.1 ∈ s}) (t := {x | x.1 ∈ t})
        (Set.disjoint_left.mpr fun x hxs hxt ↦ Set.disjoint_left.mp hst.disjoint hxs hxt)
        fun x y hadj ↦ hst.mem_of_adj hadj).isBipartite
    have hle' := card_edgeFinset_le_of_not_hasDCC1 (G := G') (by omega) hG'
    rw [hcard'] at hle'; dsimp only [G'] at hle'
    have hsplit := card_edgeFinset_eq_induce_ne_add_degree G v
    have hdeg3 : G.degree v = 3 := by omega
    obtain ⟨φ⟩ := bipartite_eq_iso_graphK3_aux k hcard' hG' hbip' (by dsimp only [G']; omega)
    let embL : Fin 3 ↪ V := ⟨fun i ↦ (φ.symm (Sum.inl i)).1,
      fun _ _ h ↦ Sum.inl.inj (φ.symm.injective (Subtype.ext h))⟩
    let embR : Fin (k + 6 - 3) ↪ V := ⟨fun j ↦ (φ.symm (Sum.inr j)).1,
      fun _ _ h ↦ Sum.inr.inj (φ.symm.injective (Subtype.ext h))⟩
    let A₀ := Finset.univ.map embL; let B₀ := Finset.univ.map embR
    have hv_notA : v ∉ A₀ := fun h ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h; exact (φ.symm (Sum.inl i)).2 hi
    have hv_notB : v ∉ B₀ := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; exact (φ.symm (Sum.inr j)).2 hj
    have hdisj₀ : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hzA; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hzB
      cases φ.symm.injective (Subtype.ext (hi.trans hj.symm))
    have hL : ∀ z : {x : V | x ≠ v}, (φ z).isLeft = true ↔ z.1 ∈ A₀ := fun z ↦ by
      rcases hφ : φ z with i | j
      · simp only [Sum.isLeft_inl, true_iff]
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i,
          by change (φ.symm (Sum.inl i)).1 = z.1; rw [← hφ, φ.symm_apply_apply]⟩
      · simp only [Sum.isLeft_inr, Bool.false_eq_true, false_iff]; intro hzA
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hzA
        have h1 : φ.symm (Sum.inl i) = z := Subtype.ext hi
        rw [← h1, φ.apply_symm_apply] at hφ; cases hφ
    have hR : ∀ z : {x : V | x ≠ v}, (φ z).isRight = true ↔ z.1 ∈ B₀ := fun z ↦ by
      rcases hφ : φ z with i | j
      · simp only [Sum.isRight_inl, Bool.false_eq_true, false_iff]; intro hzB
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hzB
        have h1 : φ.symm (Sum.inr j) = z := Subtype.ext hj
        rw [← h1, φ.apply_symm_apply] at hφ; cases hφ
      · simp only [Sum.isRight_inr, true_iff]
        exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j,
          by change (φ.symm (Sum.inr j)).1 = z.1; rw [← hφ, φ.symm_apply_apply]⟩
    have hcover₀ : ∀ x : V, x ≠ v → x ∈ A₀ ∨ x ∈ B₀ := fun x hxv ↦ by
      rcases hφ : φ ⟨x, hxv⟩ with i | j
      · exact Or.inl ((hL ⟨x, hxv⟩).mp (by simp [hφ]))
      · exact Or.inr ((hR ⟨x, hxv⟩).mp (by simp [hφ]))
    have hadj₀ : ∀ x y : V, x ≠ v → y ≠ v →
        (G.Adj x y ↔ (x ∈ A₀ ∧ y ∈ B₀) ∨ (x ∈ B₀ ∧ y ∈ A₀)) := fun x y hxv hyv ↦ by
      change G'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ ↔ _
      rw [← φ.map_rel_iff, graphK3_adj, hL, hR, hR, hL]
    have hNv_sub : G.neighborFinset v ⊆ A₀ ∨ G.neighborFinset v ⊆ B₀ := by
      by_contra hnot; rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
      obtain ⟨⟨b, hbN, hbnotA⟩, ⟨a, haN, hanotB⟩⟩ := hnot
      rw [mem_neighborFinset] at haN hbN
      have hab : G.Adj a b := (hadj₀ a b haN.ne.symm hbN.ne.symm).mpr
        (Or.inl ⟨(hcover₀ a haN.ne.symm).resolve_right hanotB,
          (hcover₀ b hbN.ne.symm).resolve_left hbnotA⟩)
      obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
      rcases hst.mem_of_adj haN with ⟨hvs, hat⟩ | ⟨hvt, has⟩
      · exact Set.disjoint_left.mp hst.disjoint (hst.mem_of_mem_adj' hat hab.symm)
          (hst.mem_of_mem_adj hvs hbN)
      · exact Set.disjoint_left.mp hst.disjoint (hst.mem_of_mem_adj' hvt hbN.symm)
          (hst.mem_of_mem_adj has hab)
    rcases hNv_sub with hsubA | hsubB
    · rw [graphK3_def]
      exact extend_bipartition_iso hv_notA hv_notB hdisj₀ hcover₀ hadj₀ hsubA (by simp [A₀])
        (b := k + 3) (by simp [B₀]) (by omega)
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [graphK3_def]
        exact extend_bipartition_iso hv_notB hv_notA hdisj₀.symm
          (fun x hx ↦ (hcover₀ x hx).symm)
          (fun x y hx hy ↦ (hadj₀ x y hx hy).trans (by tauto)) hsubB (by simp [B₀])
          (b := 3) (by simp [A₀]) (by omega)
      · have hNv_card : (G.neighborFinset v).card = 3 :=
          (card_neighborFinset_eq_degree G v).trans hdeg3
        obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, hNv_eq⟩ := Finset.card_eq_three.mp hNv_card
        have hv1_N : v₁ ∈ G.neighborFinset v := hNv_eq ▸ by simp
        have hv2_N : v₂ ∈ G.neighborFinset v := hNv_eq ▸ by simp
        have hv3_N : v₃ ∈ G.neighborFinset v := hNv_eq ▸ by simp
        obtain ⟨v₄, hv4_mem⟩ := Finset.card_pos.mp (show 0 < (B₀ \ G.neighborFinset v).card by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubB, hNv_card]; simp [B₀]; omega)
        obtain ⟨hv4_B, hv4_notN⟩ := Finset.mem_sdiff.mp hv4_mem
        let u₁ := embL 0; let u₂ := embL 1; let u₃ := embL 2
        have hu1_A : u₁ ∈ A₀ := Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩
        have hu2_A : u₂ ∈ A₀ := Finset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩
        have hu3_A : u₃ ∈ A₀ := Finset.mem_map.mpr ⟨2, Finset.mem_univ _, rfl⟩
        have hadj_AB : ∀ x ∈ A₀, ∀ y ∈ B₀, G.Adj x y := fun x hx y hy ↦
          (hadj₀ x y (fun h ↦ hv_notA (h ▸ hx)) (fun h ↦ hv_notB (h ▸ hy))).mpr (Or.inl ⟨hx, hy⟩)
        have ne_AB : ∀ x ∈ A₀, ∀ y ∈ B₀, x ≠ y := fun x hx y hy h ↦
          Finset.disjoint_left.mp hdisj₀ hx (h ▸ hy)
        let q8 : G.Walk v v₂ :=
          Walk.cons ((mem_neighborFinset _ _ _).mp hv1_N) <|
          Walk.cons (hadj_AB u₁ hu1_A v₁ (hsubB hv1_N)).symm <|
          Walk.cons (hadj_AB u₁ hu1_A v₄ hv4_B) <|
          Walk.cons (hadj_AB u₃ hu3_A v₄ hv4_B).symm <|
          Walk.cons (hadj_AB u₃ hu3_A v₃ (hsubB hv3_N)) <|
          Walk.cons (hadj_AB u₂ hu2_A v₃ (hsubB hv3_N)).symm <|
          Walk.cons (hadj_AB u₂ hu2_A v₂ (hsubB hv2_N)) Walk.nil
        have hq8 : q8.IsPath := by
          rw [Walk.isPath_def]; change [v, v₁, u₁, v₄, u₃, v₃, u₂, v₂].Nodup
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨fun h ↦ hv_notB (h ▸ hsubB hv1_N), fun h ↦ hv_notA (h ▸ hu1_A),
            fun h ↦ hv_notB (h ▸ hv4_B), fun h ↦ hv_notA (h ▸ hu3_A),
            fun h ↦ hv_notB (h ▸ hsubB hv3_N), fun h ↦ hv_notA (h ▸ hu2_A),
            fun h ↦ hv_notB (h ▸ hsubB hv2_N)⟩,
            ⟨(ne_AB _ hu1_A _ (hsubB hv1_N)).symm, fun h ↦ hv4_notN (h ▸ hv1_N),
              (ne_AB _ hu3_A _ (hsubB hv1_N)).symm, hv13,
              (ne_AB _ hu2_A _ (hsubB hv1_N)).symm, hv12⟩,
            ⟨ne_AB _ hu1_A _ hv4_B, embL.injective.ne (by decide),
              ne_AB _ hu1_A _ (hsubB hv3_N), embL.injective.ne (by decide),
              ne_AB _ hu1_A _ (hsubB hv2_N)⟩,
            ⟨(ne_AB _ hu3_A _ hv4_B).symm, fun h ↦ hv4_notN (h ▸ hv3_N),
              (ne_AB _ hu2_A _ hv4_B).symm, fun h ↦ hv4_notN (h ▸ hv2_N)⟩,
            ⟨ne_AB _ hu3_A _ (hsubB hv3_N), embL.injective.ne (by decide),
              ne_AB _ hu3_A _ (hsubB hv2_N)⟩,
            ⟨(ne_AB _ hu2_A _ (hsubB hv3_N)).symm, hv23.symm⟩,
            ne_AB _ hu2_A _ (hsubB hv2_N)⟩
        have hc8 := isCycle_cons_of_isPath hq8 (by simp [q8])
          ((mem_neighborFinset _ _ _).mp hv2_N).symm
        have hs4 : 4 ≤ ({v, u₁, u₂, u₃} : Finset V).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair (embL.injective.ne (by decide))]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨embL.injective.ne (by decide), embL.injective.ne (by decide)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hv_notA (h ▸ hu1_A), fun h ↦ hv_notA (h ▸ hu2_A),
              fun h ↦ hv_notA (h ▸ hu3_A)⟩
        exact False.elim (hG (hasDCC1_of_cycle_four_neighbors hc8
          (by change v₁ ∈ [v₂, v, v₁, u₁, v₄, u₃, v₃, u₂, v₂]; simp)
          {v, u₁, u₂, u₃} hs4 fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            change w ∈ [v₂, v, v₁, u₁, v₄, u₃, v₃, u₂, v₂] ∧ G.Adj v₁ w
            rcases hw with rfl | rfl | rfl | rfl
            · exact ⟨by simp, ((mem_neighborFinset _ _ _).mp hv1_N).symm⟩
            · exact ⟨by simp, (hadj_AB u₁ hu1_A v₁ (hsubB hv1_N)).symm⟩
            · exact ⟨by simp, (hadj_AB u₂ hu2_A v₁ (hsubB hv1_N)).symm⟩
            · exact ⟨by simp, (hadj_AB u₃ hu3_A v₁ (hsubB hv1_N)).symm⟩))

/-- For any bipartite graph `G` on `n ≥ 6` vertices containing no `DCC₁`, `G` has `3 * n - 9` edges
if and only if `G` is isomorphic to `graphK3 n` ($K_{3, n-3}$) (Lemma 4.1 `\label{cdouble2}`). -/
theorem card_edgeFinset_eq_iff_iso_graphK3_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V) (hG : ¬ HasDCC1 G)
    (hbip : G.IsBipartite) :
    G.edgeFinset.card = 3 * Fintype.card V - 9 ↔ Nonempty (G ≃g graphK3 (Fintype.card V)) := by
  refine ⟨fun hedge ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 6 := ⟨Fintype.card V - 6, by omega⟩
    rw [hk] at hedge ⊢; exact bipartite_eq_iso_graphK3_aux k hk hG hbip hedge
  · rw [iso_card_edgeFinset_eq e, card_edgeFinset_graphK3 (by omega)]

end Papers.arxiv_2406_17820

end
