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

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2406_17820.ExtremalGraphs
public import Papers.arxiv_2406_17820.Preliminaries

/-!
# Minimum-Degree Thresholds, `DCC` Edge Bound, and Subset-Degree Identities

This module establishes the Pósa rotation and Czipszer minimum-degree thresholds for doubly
chorded cycles (`DCC` and `DCC₁`), the `2 * n - 3` extremal edge bound,
and subset-degree counting identities on `degIn` from `Preliminaries`.

## Main declarations

* **Cycle/chord walk helpers**: `isCycle_cons_of_isPath`, `isChord_cons_of_isPath`,
  `hasDoublyChordedCycle_of_cons_isPath`.
* **Minimum-degree thresholds and `DCC` edge bound**:
  `hasDoublyChordedCycle_of_three_le_minDegree`, `card_edgeFinset_le_of_not_hasDoublyChordedCycle`,
  `sharp_card_edgeFinset_not_hasDoublyChordedCycle`, `hasDCC1_of_four_le_minDegree`.
* **Subset-degree and edge-partition lemmas**: `degIn_empty`, `degIn_pos_iff`, `degIn_eq_zero_iff`,
  `sum_degIn_comm`, `sum_degIn_self_eq_twice_card_edgeFinset_induce`,
  `card_edgeFinset_eq_induce_add_sum_degIn`, `card_edgeFinset_eq_induce_ne_add_degree`,
  `card_induce_ne_verts`.

## Source correspondence

* Section 3 (`\label{cdouble}`, lines 260–270): `hasDoublyChordedCycle_of_three_le_minDegree`,
  `card_edgeFinset_le_of_not_hasDoublyChordedCycle`,
  `sharp_card_edgeFinset_not_hasDoublyChordedCycle`.
* Section 4 (Czipszer's theorem, line 454): `hasDCC1_of_four_le_minDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph

/-! ### 1. Pósa Rotation, Minimum-Degree Thresholds, and `DCC` Edge Bound -/

section MinDegreeAndDCC

/-- Closing a path `q` of length at least `2` with an edge from end to start yields a cycle. -/
lemma isCycle_cons_of_isPath {V : Type*} {G : SimpleGraph V} {x y : V} {q : G.Walk x y}
    (hq : q.IsPath) (hlen : 2 ≤ q.length) (hadj : G.Adj y x) : (Walk.cons hadj q).IsCycle := by
  refine (Walk.cons_isCycle_iff q hadj).mpr ⟨hq, fun hmem ↦ ?_⟩
  have h0 : q.getVert 0 = q.getVert (q.length - 1) := by
    simpa using (hq.mk_end_mem_edges_iff.mp hmem).1
  exact absurd (hq.getVert_injOn (by simp) (by simp) h0) (by omega)

/-- A non-cycle edge between path indices `i + 1 < j` yields a chord of `Walk.cons hadj q`. -/
lemma isChord_cons_of_isPath {V : Type*} {G : SimpleGraph V} {x y : V} {q : G.Walk x y}
    (hq : q.IsPath) {hadj : G.Adj y x} {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ q.length)
    (hend : ¬ (i = 0 ∧ j = q.length)) (hchord : G.Adj (q.getVert i) (q.getVert j)) :
    (Walk.cons hadj q).IsChord s(q.getVert i, q.getVert j) := by
  refine Walk.isChord_sym2Mk.mpr ⟨hchord, ?_, List.mem_cons_of_mem _ (q.getVert_mem_support i),
    List.mem_cons_of_mem _ (q.getVert_mem_support j)⟩
  rw [Walk.edges_cons, List.mem_cons]
  rintro (hhead | htail)
  · have hh : s(q.getVert i, q.getVert j) = s(q.getVert q.length, q.getVert 0) := by
      simpa using hhead
    rcases Sym2.eq_iff.mp hh with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd (hq.getVert_injOn (by simp; omega) (by simp) h1) (by omega)
    · exact hend ⟨hq.getVert_injOn (by simp; omega) (by simp) h1,
        hq.getVert_injOn (by simp; omega) (by simp) h2⟩
  · obtain ⟨r, hr, heq⟩ := q.mk_mem_edges_iff_exists.mp htail
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have := hq.getVert_injOn (by simp; omega) (by simp; omega) h1
        have := hq.getVert_injOn (by simp; omega) (by simp; omega) h2; omega

/-- Two distinct chord pairs on `Walk.cons hadj q` yield `HasDoublyChordedCycle G`. -/
lemma hasDoublyChordedCycle_of_cons_isPath {V : Type*} {G : SimpleGraph V} {x y : V}
    {q : G.Walk x y} (hq : q.IsPath) (hlen : 2 ≤ q.length) (hadj : G.Adj y x) {i₁ j₁ i₂ j₂ : ℕ}
    (hne : (i₁, j₁) ≠ (i₂, j₂))
    (h1 : i₁ + 1 < j₁) (hj1 : j₁ ≤ q.length) (he1 : ¬ (i₁ = 0 ∧ j₁ = q.length))
    (ha1 : G.Adj (q.getVert i₁) (q.getVert j₁))
    (h2 : i₂ + 1 < j₂) (hj2 : j₂ ≤ q.length) (he2 : ¬ (i₂ = 0 ∧ j₂ = q.length))
    (ha2 : G.Adj (q.getVert i₂) (q.getVert j₂)) : HasDoublyChordedCycle G := by
  refine hasDoublyChordedCycle_iff.mpr ⟨y, Walk.cons hadj q, isDoublyChordedCycle_iff.mpr
    ⟨isCycle_cons_of_isPath hq hlen hadj, s(q.getVert i₁, q.getVert j₁),
      s(q.getVert i₂, q.getVert j₂), fun hsym ↦ ?_,
      isChord_cons_of_isPath hq h1 hj1 he1 ha1, isChord_cons_of_isPath hq h2 hj2 he2 ha2⟩⟩
  rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hne (Prod.ext (hq.getVert_injOn (by simp; omega) (by simp; omega) e1)
      (hq.getVert_injOn (by simp; omega) (by simp; omega) e2))
  · have := hq.getVert_injOn (by simp; omega) (by simp; omega) e1
    have := hq.getVert_injOn (by simp; omega) (by simp; omega) e2; omega

private lemma mem_support_of_max_isPath {V : Type*} {G : SimpleGraph V} {u₀ w₀ : V}
    {p : G.Walk u₀ w₀} (hp : p.IsPath)
    (hmax : ∀ u' v' : V, ∀ p' : G.Walk u' v', p'.IsPath → p'.length ≤ p.length)
    {z : V} (hadj : G.Adj u₀ z) : z ∈ p.support := by
  by_contra hz
  have hle := hmax z w₀ (Walk.cons hadj.symm p) ((Walk.cons_isPath_iff _ _).mpr ⟨hp, hz⟩)
  simp only [Walk.length_cons] at hle; omega

private lemma card_neighborIndices_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u₀ w₀ v : V} {p : G.Walk u₀ w₀} (hp : p.IsPath)
    (hsub : ∀ z : V, G.Adj v z → z ∈ p.support) :
    ((Finset.range (p.length + 1)).filter (fun i ↦ G.Adj v (p.getVert i))).card = G.degree v := by
  classical
  let S := (Finset.range (p.length + 1)).filter (fun i ↦ G.Adj v (p.getVert i))
  have hinj : Set.InjOn p.getVert (S : Set ℕ) := fun i hi j hj hij ↦ hp.getVert_injOn
    (by have := Finset.mem_range.mp (Finset.mem_of_mem_filter i hi); simp; omega)
    (by have := Finset.mem_range.mp (Finset.mem_of_mem_filter j hj); simp; omega) hij
  have himg : S.image p.getVert = G.neighborFinset v := by
    ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, mem_neighborFinset, S]
    refine ⟨fun ⟨i, ⟨_, hadj⟩, hiz⟩ ↦ hiz ▸ hadj, fun hadj ↦ ?_⟩
    obtain ⟨i, hiz, hile⟩ := Walk.mem_support_iff_exists_getVert.mp (hsub z hadj)
    exact ⟨i, ⟨by omega, hiz.symm ▸ hadj⟩, hiz⟩
  rw [← card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injOn hinj]

private lemma isPath_append_cons {V : Type*} {G : SimpleGraph V} {x y z w : V}
    {q₁ : G.Walk x y} {q₂ : G.Walk z w} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath) (hadj : G.Adj y z)
    (hdisj : q₁.support.Disjoint q₂.support) : (q₁.append (Walk.cons hadj q₂)).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hq₁, ?_, by simpa using hdisj⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons,
    List.tail_cons, ← Walk.isPath_def]
  exact hq₂

/-- Every finite nonempty graph of minimum degree at least `3` contains a doubly chorded cycle. -/
theorem hasDoublyChordedCycle_of_three_le_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : 3 ≤ G.minDegree) :
    HasDoublyChordedCycle G := by
  classical
  obtain ⟨u₀, w₀, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  let S := (Finset.range (p.length + 1)).filter (fun i ↦ G.Adj u₀ (p.getVert i))
  have hScard : 3 ≤ S.card := by
    have h := hdeg.trans (G.minDegree_le_degree u₀)
    rwa [← card_neighborIndices_eq_degree hp (fun z hz ↦ mem_support_of_max_isPath hp hmax hz)] at h
  have h0not : 0 ∉ S := fun h ↦ by
    have ha := (Finset.mem_filter.mp h).2; rw [Walk.getVert_zero] at ha
    exact G.loopless.irrefl _ ha
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hSne; let c := S.max' hSne
  have haS : a ∈ S := S.min'_mem hSne; have hcS : c ∈ S := S.max'_mem hSne
  obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (show 0 < (S \ {a, c}).card by
    have := Finset.card_le_card_sdiff_add_card (s := S) (t := ({a, c} : Finset ℕ))
    have := Finset.card_le_two (a := a) (b := c); omega)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb_mem
  rcases hb_mem with ⟨hbS, hba, hbc⟩
  have hab : a < b := lt_of_le_of_ne (S.min'_le b hbS) (Ne.symm hba)
  have hbc' : b < c := lt_of_le_of_ne (S.le_max' b hbS) hbc
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ h0not (h0 ▸ haS)
  have hck : c ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_of_mem_filter c hcS); omega
  have hadj_a : G.Adj u₀ (p.getVert a) := (Finset.mem_filter.mp haS).2
  have hadj_b : G.Adj u₀ (p.getVert b) := (Finset.mem_filter.mp hbS).2
  have hadj_c : G.Adj u₀ (p.getVert c) := (Finset.mem_filter.mp hcS).2
  let qc := p.take c; have hqc : qc.IsPath := hp.take c
  have hqc_len : qc.length = c := (p.take_length c).trans (Nat.min_eq_left hck)
  have hqc_v : ∀ i ≤ c, qc.getVert i = p.getVert i := fun i hi ↦
    (p.take_getVert c i).trans (congrArg p.getVert (Nat.min_eq_right hi))
  rcases lt_or_eq_of_le ha1 with ha_gt | ha_eq
  · exact hasDoublyChordedCycle_of_cons_isPath hqc (by omega) hadj_c.symm
      (i₁ := 0) (j₁ := a) (i₂ := 0) (j₂ := b) (by rw [ne_eq, Prod.ext_iff]; omega)
      (by omega) (by omega) (by omega)
      (by rwa [hqc_v 0 (by omega), hqc_v a (by omega), Walk.getVert_zero])
      (by omega) (by omega) (by omega)
      (by rwa [hqc_v 0 (by omega), hqc_v b (by omega), Walk.getVert_zero])
  · let p' : G.Walk (p.getVert (b - 1)) w₀ :=
      (p.take (b - 1)).reverse.append (Walk.cons hadj_b (p.drop b))
    have hp' : p'.IsPath := isPath_append_cons (hp.take (b - 1)).reverse (hp.drop b) hadj_b
      fun x hx₁ hx₂ ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hx₁
        obtain ⟨i, hix, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx₁
        have hi_le : i ≤ b - 1 := le_trans (p.take_length (b - 1) ▸ hile) (Nat.min_le_left _ _)
        rw [Walk.take_getVert, Nat.min_eq_right hi_le] at hix
        obtain ⟨j, hjx, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hx₂
        rw [Walk.drop_length] at hjle; rw [Walk.drop_getVert] at hjx
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) (hix.trans hjx.symm); omega
    have hp'_len : p'.length = p.length := by
      simp only [p', Walk.length_append, Walk.length_reverse, Walk.take_length, Walk.length_cons,
        Walk.drop_length, Nat.min_eq_left (by omega : b - 1 ≤ p.length)]; omega
    have hp'_sub : ∀ z ∈ p'.support, z ∈ p.support := fun z hz ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
        List.mem_cons] at hz
      exact hz.elim (fun h ↦ (p.isSubwalk_take (b - 1)).support_subset h) fun h ↦
        h.elim (· ▸ p.start_mem_support) fun h' ↦ (p.isSubwalk_drop b).support_subset h'
    let T := (Finset.range (p.length + 1)).filter (fun d ↦ G.Adj (p.getVert (b - 1)) (p.getVert d))
    have hTcard : 3 ≤ T.card := by
      have h := hdeg.trans (G.minDegree_le_degree (p.getVert (b - 1)))
      rwa [← card_neighborIndices_eq_degree hp (fun z hz ↦
        hp'_sub z (mem_support_of_max_isPath hp' (fun u' v' r hr ↦ hp'_len ▸ hmax u' v' r hr) hz))]
        at h
    have hbm1_not : b - 1 ∉ T := fun h ↦ G.loopless.irrefl _ (Finset.mem_filter.mp h).2
    obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp (show 0 < (T \ {b - 2, b}).card by
      have := Finset.card_le_card_sdiff_add_card (s := T) (t := ({b - 2, b} : Finset ℕ))
      have := Finset.card_le_two (a := b - 2) (b := b); omega)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_mem
    rcases hd_mem with ⟨hdT, hdb2, hdb⟩
    have hdk : d ≤ p.length := by
      have := Finset.mem_range.mp (Finset.mem_of_mem_filter d hdT); omega
    have hadj_d : G.Adj (p.getVert (b - 1)) (p.getVert d) := (Finset.mem_filter.mp hdT).2
    have hdb1 : d ≠ b - 1 := fun heq ↦ hbm1_not (heq ▸ hdT)
    rcases le_or_gt d c with hdc | hcd
    · rcases lt_or_gt_of_ne hdb1 with hd_lt | hd_gt
      · exact hasDoublyChordedCycle_of_cons_isPath hqc (by omega) hadj_c.symm
          (i₁ := 0) (j₁ := b) (i₂ := d) (j₂ := b - 1) (by rw [ne_eq, Prod.ext_iff]; omega)
          (by omega) (by omega) (by omega)
          (by rwa [hqc_v 0 (by omega), hqc_v b (by omega), Walk.getVert_zero])
          (by omega) (by omega) (by omega)
          (by rw [hqc_v d (by omega), hqc_v (b - 1) (by omega)]; exact hadj_d.symm)
      · exact hasDoublyChordedCycle_of_cons_isPath hqc (by omega) hadj_c.symm
          (i₁ := 0) (j₁ := b) (i₂ := b - 1) (j₂ := d) (by rw [ne_eq, Prod.ext_iff]; omega)
          (by omega) (by omega) (by omega)
          (by rwa [hqc_v 0 (by omega), hqc_v b (by omega), Walk.getVert_zero])
          (by omega) (by omega) (by omega) (by rwa [hqc_v (b - 1) (by omega), hqc_v d (by omega)])
    · have hdrop_d : (p.drop b).getVert (d - b) = p.getVert d := by
        rw [Walk.drop_getVert]; congr 1; omega
      let r₂' : G.Walk (p.getVert b) (p.getVert d) := ((p.drop b).take (d - b)).copy rfl hdrop_d
      let q : G.Walk u₀ (p.getVert b) := (p.take (b - 1)).append (Walk.cons hadj_d r₂'.reverse)
      have hr₂'_len : r₂'.length = d - b := by
        simp only [r₂', Walk.length_copy, Walk.take_length, Walk.drop_length]
        exact Nat.min_eq_left (by omega)
      have hq : q.IsPath := isPath_append_cons (hp.take (b - 1))
        (((Walk.isPath_copy _ _ _).mpr ((hp.drop b).take (d - b))).reverse) hadj_d
        fun x hx₁ hx₂ ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hx₂
          obtain ⟨i, hix, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx₁
          have hi_le : i ≤ b - 1 := le_trans (p.take_length (b - 1) ▸ hile) (Nat.min_le_left _ _)
          rw [Walk.take_getVert, Nat.min_eq_right hi_le] at hix
          obtain ⟨j, hjx, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hx₂
          have hj_le : j ≤ d - b :=
            le_trans (((p.drop b).take_length (d - b)) ▸ hjle) (Nat.min_le_left _ _)
          rw [Walk.take_getVert, Nat.min_eq_right hj_le, Walk.drop_getVert] at hjx
          have := hp.getVert_injOn (by simp; omega) (by simp; omega) (hix.trans hjx.symm); omega
      have hlen1 : (p.take (b - 1)).length = b - 1 :=
        (p.take_length (b - 1)).trans (Nat.min_eq_left (by omega))
      have hq_len : q.length = d := by
        simp only [q, Walk.length_append, hlen1, Walk.length_cons, Walk.length_reverse, hr₂'_len]
        omega
      have hq_b1 : q.getVert (b - 1) = p.getVert (b - 1) := by
        rw [Walk.getVert_append', hlen1]; split_ifs <;> [simp; omega]
      have hq_c : q.getVert (b + (d - c)) = p.getVert c := by
        rw [Walk.getVert_append, hlen1]; split_ifs with hlt
        · omega
        · rw [show b + (d - c) - (b - 1) = (d - c) + 1 by omega, Walk.getVert_cons_succ,
            Walk.getVert_reverse, hr₂'_len]
          simp only [r₂', Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert]; congr 1; omega
      have hadj_bb1 : G.Adj (p.getVert (b - 1)) (p.getVert b) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using
          p.adj_getVert_succ (i := b - 1) (by omega)
      exact hasDoublyChordedCycle_of_cons_isPath hq (by omega) hadj_b.symm
        (i₁ := b - 1) (j₁ := d) (i₂ := 0) (j₂ := b + (d - c)) (by rw [ne_eq, Prod.ext_iff]; omega)
        (by omega) (by omega) (by omega)
        (by rw [hq_b1, ← hq_len, Walk.getVert_length]; exact hadj_bb1)
        (by omega) (by omega) (by omega) (by rw [Walk.getVert_zero, hq_c]; exact hadj_c)

/-- Edge-count split `e(G) = e(G - v) + d_G(v)` for any vertex `v`. -/
lemma card_edgeFinset_eq_induce_ne_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card = (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v := by
  let G' := G.induce {x : V | x ≠ v}
  have hpart := (Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := (v ∈ ·))).symm
  have hinc : (G.edgeFinset.filter (v ∈ ·)).card = G.degree v := by
    rw [← G.incidenceFinset_eq_filter v, G.card_incidenceFinset_eq_degree v]
  have hrest : G.edgeFinset.filter (v ∉ ·) =
      G'.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    ext e; induction e using Sym2.ind with | _ a b
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hadj, hav, hbv⟩ ↦ ⟨s(⟨a, Ne.symm hav⟩, ⟨b, Ne.symm hbv⟩), hadj, rfl⟩, ?_⟩
    rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ x y
    rcases Sym2.eq_iff.mp (Sym2.map_mk Subtype.val x y ▸ heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he', Ne.symm x.2, Ne.symm y.2⟩
    · exact ⟨he'.symm, Ne.symm y.2, Ne.symm x.2⟩
  rw [hpart, hinc, hrest, Finset.card_map, add_comm]

/-- Vertex count of `G - v` is `Fintype.card V - 1`. -/
lemma card_induce_ne_verts {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V | x ≠ v} = Fintype.card V - 1 := by
  change Fintype.card {x : V // x ≠ v} = Fintype.card V - 1
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

private lemma card_edgeFinset_le_dcc_aux :
    ∀ k : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = k + 3 → ¬ HasDoublyChordedCycle G → G.edgeFinset.card ≤ 2 * (k + 3) - 3
  | 0, _, _, G, _, hcard, _ => (hcard ▸ G.card_edgeFinset_le_card_choose_two).trans (by decide)
  | k + 1, V, _, G, _, hcard, hG => by
    classical
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hmin : G.minDegree ≤ 2 :=
      le_of_not_gt fun h3 ↦ hG (hasDoublyChordedCycle_of_three_le_minDegree h3)
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hcard' : Fintype.card {x : V | x ≠ v} = k + 3 := by
      rw [card_induce_ne_verts v, hcard]; omega
    have ih := card_edgeFinset_le_dcc_aux k hcard' (G := G.induce {x : V | x ≠ v})
      (fun h ↦ hG (h.of_embedding (.induce _)))
    have hedge := card_edgeFinset_eq_induce_ne_add_degree G v; omega

/-- Any finite graph on `n ≥ 3` vertices containing no doubly chorded cycle has at most
`2 * n - 3` edges (Lemma 3.1 `\label{cdouble}`). -/
theorem card_edgeFinset_le_of_not_hasDoublyChordedCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hG : ¬ HasDoublyChordedCycle G) : G.edgeFinset.card ≤ 2 * Fintype.card V - 3 := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 3 := ⟨Fintype.card V - 3, by omega⟩
  rw [hk]; exact card_edgeFinset_le_dcc_aux k hk hG

/-- Sharpness of `2 * n - 3` for `n ≥ 3`: `graphK11 n` ($K_{1,1,n-2}$) has `n` vertices, contains
no doubly chorded cycle, and has `2 * n - 3` edges. -/
theorem sharp_card_edgeFinset_not_hasDoublyChordedCycle {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (Σ i : Fin 3, Fin (![1, 1, n - 2] i)) = n ∧
      ¬ HasDoublyChordedCycle (graphK11 n) ∧ (graphK11 n).edgeFinset.card = 2 * n - 3 :=
  ⟨card_graphK11_vertex (by omega), not_hasDoublyChordedCycle_graphK11 n,
    card_edgeFinset_graphK11 hn⟩

/-- Every finite nonempty graph of minimum degree at least `4` contains a `DCC₁` (Czipszer). -/
theorem hasDCC1_of_four_le_minDegree {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : 4 ≤ G.minDegree) : HasDCC1 G := by
  classical
  obtain ⟨u₀, w₀, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  let S := (Finset.range (p.length + 1)).filter (fun i ↦ G.Adj u₀ (p.getVert i))
  have hScard : 4 ≤ S.card := by
    have h := hdeg.trans (G.minDegree_le_degree u₀)
    rwa [← card_neighborIndices_eq_degree hp (fun z hz ↦ mem_support_of_max_isPath hp hmax hz)] at h
  have h0not : 0 ∉ S := fun h ↦ by
    have ha := (Finset.mem_filter.mp h).2; rw [Walk.getVert_zero] at ha
    exact G.loopless.irrefl _ ha
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.max' hSne; have hmS : m ∈ S := S.max'_mem hSne
  have hmk : m ≤ p.length := by have := Finset.mem_range.mp (Finset.mem_of_mem_filter m hmS); omega
  have hm4 : 4 ≤ m := by
    have := hScard.trans (Finset.card_le_card (t := Finset.Icc 1 m) fun i hi ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ h0not (h0 ▸ hi), S.le_max' i hi⟩)
    rw [Nat.card_Icc] at this; omega
  have hadj_m : G.Adj u₀ (p.getVert m) := (Finset.mem_filter.mp hmS).2
  have hcyc : (Walk.cons hadj_m.symm (p.take m)).IsCycle := isCycle_cons_of_isPath (hp.take m)
    (by rw [Walk.take_length, Nat.min_eq_left hmk]; omega) hadj_m.symm
  refine hasDCC1_of_cycle_four_neighbors hcyc
    (List.mem_cons_of_mem _ (p.take m).start_mem_support) (G.neighborFinset u₀)
    (by rw [card_neighborFinset_eq_degree]; exact hdeg.trans (G.minDegree_le_degree u₀))
    fun w hw ↦ ?_
  rw [mem_neighborFinset] at hw
  obtain ⟨i, hiw, hile⟩ := Walk.mem_support_iff_exists_getVert.mp
    (mem_support_of_max_isPath hp hmax hw)
  have him : i ≤ m :=
    S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hiw.symm ▸ hw⟩)
  have hqw : (p.take m).getVert i = w := by rw [Walk.take_getVert, Nat.min_eq_right him, hiw]
  exact ⟨List.mem_cons_of_mem _ (hqw ▸ (p.take m).getVert_mem_support i), hw⟩

end MinDegreeAndDCC

/-! ### 2. Additional Subset-Degree (`degIn`) and Edge-Partition Lemmas -/

section SubsetDegreeHelpers

/-- Subset degree in the empty finset is `0`. -/
lemma degIn_empty {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degIn G ∅ v = 0 := by rw [degIn_apply]; simp

/-- Positivity characterization of `degIn`. -/
lemma degIn_pos_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    0 < degIn G X v ↔ ∃ w ∈ X, G.Adj v w := by
  simp only [degIn_apply, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]

/-- Zero characterization of `degIn`. -/
lemma degIn_eq_zero_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}
    {v : V} : degIn G X v = 0 ↔ ∀ w ∈ X, ¬ G.Adj v w := by
  simp only [degIn_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Double-counting symmetry for cross-degrees between two vertex finsets `A` and `B`. -/
theorem sum_degIn_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, degIn G B a = ∑ b ∈ B, degIn G A b := by
  simp_rw [degIn_apply, Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [G.adj_comm]

/-- The sum of `degIn G X v` over `v ∈ X` equals twice the edge count of `G.induce X`. -/
theorem sum_degIn_self_eq_twice_card_edgeFinset_induce {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    ∑ v ∈ X, degIn G X v = 2 * (G.induce (X : Set V)).edgeFinset.card := by
  classical
  let H := G.induce (X : Set V)
  rw [← H.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ x : (X : Set V), H.degree x = degIn G X x.1 := fun x ↦ by
    rw [← H.card_neighborFinset_eq_degree x, degIn_apply]
    exact Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp y.2,
        induce_adj.mp ((mem_neighborFinset H x y).mp hy)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
        (mem_neighborFinset H x _).mpr (induce_adj.mpr (Finset.mem_filter.mp hw).2), rfl⟩)
  simp_rw [hdeg]; exact (Finset.sum_coe_sort X (fun v ↦ degIn G X v)).symm

/-- Decomposition of `G.edgeFinset.card` into internal edges of `S`, cross-edges between `S` and
`univ \ S`, and internal edges of `univ \ S`. -/
theorem card_edgeFinset_eq_induce_add_sum_degIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card +
      (∑ x ∈ Finset.univ \ S, degIn G S x) +
      (G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset.card := by
  apply Nat.mul_left_cancel (by omega : 0 < 2)
  have h1 := sum_degIn_self_eq_twice_card_edgeFinset_induce G S
  have h2 := sum_degIn_self_eq_twice_card_edgeFinset_induce G (Finset.univ \ S)
  have hcomm := sum_degIn_comm G S (Finset.univ \ S)
  have hdeg : ∀ v : V, G.degree v = degIn G S v + degIn G (Finset.univ \ S) v := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree v, degIn_apply, degIn_apply,
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter w hw2)).2 (Finset.mem_of_mem_filter w hw1))]
    congr 1; ext w; simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have htot : 2 * G.edgeFinset.card =
      (∑ v ∈ S, G.degree v) + (∑ x ∈ Finset.univ \ S, G.degree x) := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  simp_rw [hdeg, Finset.sum_add_distrib] at htot; omega

end SubsetDegreeHelpers

end Papers.arxiv_2406_17820

end
