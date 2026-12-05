module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14557.Preliminaries

/-!
# Extremal Vertex Cycle-Count Bound, Moore Characterization, and Disconnected Counterexamples

Proposition 1 from Section 2 of `arXiv:2408.14557v1`: odd/even sphere cycle-count formulas
(`odd_vertexCycleCount_eq_card_midEdges`, `even_cycles_eq_sum_antipodal`), `λ ≤ nc(k, g)`,
equivalence with `(k, g)`-Moore graphs under `G.Connected`, Moore VGR witnesses (`K_{k+1}`, `K_4`,
`K_{3,3}`, `C_g`), and disconnected counterexamples (`K_4 ⊕g K_4`, `K_{3,3} ⊕g K_{3,3}`).

## Main declarations

- **Sphere formulas**: `Papers.arxiv_2408_14557.odd_vertexCycleCount_eq_card_midEdges`,
  `Papers.arxiv_2408_14557.even_cycles_eq_sum_antipodal`.
- **Proposition 1 & Moore characterization**: `Papers.arxiv_2408_14557.prop1_le_nc_odd`,
  `Papers.arxiv_2408_14557.prop1_le_nc_even`, `Papers.arxiv_2408_14557.prop1_le_nc`,
  `Papers.arxiv_2408_14557.IsMooreGraph.isVGRWith`,
  `Papers.arxiv_2408_14557.prop1_moore_imp_eq`,
  `Papers.arxiv_2408_14557.prop1_eq_nc_iff_isMooreGraph_of_connected`.
- **Witnesses & errata**: `Papers.arxiv_2408_14557.isVGRWith_completeGraph`,
  `Papers.arxiv_2408_14557.isVGRWith_completeBipartiteGraph_fin_three_three`,
  `Papers.arxiv_2408_14557.isVGRWith_cycleGraph`, `Papers.arxiv_2408_14557.disproof_prop1_odd`,
  `Papers.arxiv_2408_14557.disproof_prop1_even`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Section 2
(Proposition 1, lines 350–395). Source discrepancies: `λ = nc(k, g) → IsMooreGraph G k g` requires
`G.Connected` (`disproof_prop1_odd`, `disproof_prop1_even`; repaired in
`prop1_eq_nc_iff_isMooreGraph_of_connected`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (k : ℕ) :
    @IsRegularOfDegree V G l₁ k ↔ @IsRegularOfDegree V G l₂ k := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _; subst hl; rfl

/-! ### 1. Odd Girth Sphere Cycle-Count Identity and Bound -/

section Prop1Odd

/-- In a finite graph `G` of odd extended girth `2 * t + 1` (`t ≥ 1`), the number of girth-cycles
containing `u₀` equals the number of edges induced on the distance-`t` sphere around `u₀`. -/
theorem odd_vertexCycleCount_eq_card_midEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hg : G.egirth = ((2 * t + 1 : ℕ) : ℕ∞)) (u₀ : V) :
    let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u₀ x = m
    let Et := (S t).sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset
    vertexCycleCount G (2 * t + 1) u₀ = #Et := by
  intro S Et
  have hmem_Et : ∀ e, e ∈ Et ↔ e ∈ G.edgeFinset ∧ ∀ x ∈ e, x ∈ S t := fun e ↦ by
    dsimp only [Et]; simp only [Finset.mem_filter, Finset.mem_sym2_iff, mem_edgeFinset]
    refine ⟨fun ⟨h, _, hadj⟩ ↦ ⟨hadj, h⟩, fun ⟨hadj, h⟩ ↦ ⟨h, ?_, hadj⟩⟩
    induction e using Sym2.ind with | _ a b => exact Sym2.mk_isDiag_iff.not.mpr hadj.ne
  have hidx_mid : ∀ {c : G.Walk u₀ u₀}, c.IsCycle → c.length = 2 * t + 1 → ∀ {k : ℕ},
      k < 2 * t + 1 → s(c.getVert k, c.getVert (k + 1)) ∈ Et → k = t := by
    intro c hc hlen k hk hket; by_contra hne; have he_end := ((hmem_Et _).mp hket).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem := Finset.mem_filter.mp (he_end (c.getVert k) (Sym2.mem_mk_left _ _))
      rw [edist_getVert_eq_of_isCycle hc hlen hg (g := 2 * t + 1) (by omega)] at hmem
      exact hlt.ne (Nat.cast_injective hmem.2)
    · have hmem := Finset.mem_filter.mp (he_end (c.getVert (k + 1)) (Sym2.mem_mk_right _ _))
      rw [show c.getVert (k + 1) = c.getVert (2 * t + 1 - (2 * t + 1 - (k + 1))) by
        congr 1; omega, edist_getVert_sub_eq_of_isCycle hc hlen hg (g := 2 * t + 1)
        (i := 2 * t + 1 - (k + 1)) (by omega)] at hmem
      have := Nat.cast_injective hmem.2; omega
  rw [vertexCycleCount_def]; refine card_eq_of_unique_rel (vertexCyclesOfLength G (2 * t + 1) u₀)
    Et (fun γ e ↦ e ∈ γ.edges) ?_ ?_
  · intro γ hγ; obtain ⟨c, hc, hlen, rfl⟩ := exists_walk_at_of_mem_vertexCyclesOfLength hγ
    refine ⟨s(c.getVert t, c.getVert (t + 1)), ⟨(hmem_Et _).mpr ⟨mem_edgeFinset.mpr
      (c.adj_getVert_succ (by omega)), fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
      (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (getVert_mem_edges (by omega))⟩, ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact edist_getVert_eq_of_isCycle hc hlen hg (g := 2 * t + 1) (by omega)
      · simpa [show 2 * t + 1 - t = t + 1 by omega] using
          edist_getVert_sub_eq_of_isCycle hc hlen hg (g := 2 * t + 1) (i := t) (by omega)
    · rintro e' ⟨he'E, he'γ⟩; rw [SimpleCycle.mem_edges_ofWalk_iff] at he'γ
      obtain ⟨j, hj, he'j⟩ := mem_edges_iff_exists_getVert.mp he'γ
      have hj_eq := hidx_mid hc hlen (hlen ▸ hj) (he'j ▸ he'E); rw [he'j, hj_eq]
  · intro e he; have hex : ∃ γ ∈ vertexCyclesOfLength G (2 * t + 1) u₀, e ∈ γ.edges := by
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := mem_edgeFinset.mp ((hmem_Et _).mp he).1
      obtain ⟨p, hp, hplen⟩ := exists_path_of_edist_eq
        (Finset.mem_filter.mp (((hmem_Et _).mp he).2 a (Sym2.mem_mk_left a b))).2
      obtain ⟨q, hq, hqlen⟩ := exists_path_of_edist_eq
        (Finset.mem_filter.mp (((hmem_Et _).mp he).2 b (Sym2.mem_mk_right a b))).2
      have hc := cycle_of_disjoint_adj_paths hp hq (hplen.trans hqlen.symm) hadj hg
        (by rw [hplen]) (by omega)
      let γ := SimpleCycle.ofWalk (p.append (Walk.cons hadj q.reverse)) hc
      obtain ⟨e₀, he₀, hu₀e⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp
        (Walk.start_mem_support _)
      refine ⟨γ, (mem_vertexCyclesOfLength G (2 * t + 1) u₀ γ).mpr ⟨by
          rw [SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_cons,
            Walk.length_reverse, hplen, hqlen]; omega,
          e₀, (SimpleCycle.mem_edges_ofWalk_iff _ hc e₀).mpr he₀, hu₀e⟩,
        (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (by
          rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons]
          exact .inr (.inl rfl))⟩
    obtain ⟨γ, hγ, heγ⟩ := hex; refine ⟨γ, ⟨hγ, heγ⟩, fun γ' ⟨hγ', heγ'⟩ ↦ ?_⟩
    obtain ⟨c₁, hc₁, hlen₁, rfl⟩ := exists_walk_at_of_mem_vertexCyclesOfLength hγ'
    obtain ⟨c₂, hc₂, hlen₂, rfl⟩ := exists_walk_at_of_mem_vertexCyclesOfLength hγ
    rw [SimpleCycle.mem_edges_ofWalk_iff] at heγ' heγ
    obtain ⟨i₁, hi₁, hei₁⟩ := mem_edges_iff_exists_getVert.mp heγ'
    obtain ⟨i₂, hi₂, hei₂⟩ := mem_edges_iff_exists_getVert.mp heγ
    rw [hidx_mid (k := i₁) hc₁ hlen₁ (hlen₁ ▸ hi₁) (hei₁ ▸ he)] at hei₁
    rw [hidx_mid (k := i₂) hc₂ hlen₂ (hlen₂ ▸ hi₂) (hei₂ ▸ he)] at hei₂
    have hmatch : ∀ (c₂' : G.Walk u₀ u₀) (hc₂' : c₂'.IsCycle), c₂'.length = 2 * t + 1 →
        c₁.getVert t = c₂'.getVert t → c₁.getVert (t + 1) = c₂'.getVert (t + 1) →
        SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₂' hc₂' := fun c₂' hc₂' hlen₂' ha hb ↦ by
      have hce : c₁ = c₂' := eq_of_isCycle_getVert_mid hc₁ hc₂' hlen₁ hlen₂' hg
        (r := t) (s := t) (by omega) (by omega) (by omega) ha
        (by simpa [show 2 * t + 1 - t = t + 1 by omega] using hb) (fun _ _ _ ↦ by omega)
      subst hce; rfl
    rcases Sym2.eq_iff.mp (hei₁.symm.trans hei₂) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hmatch c₂ hc₂ hlen₂ ha hb
    · rw [← SimpleCycle.ofWalk_reverse c₂ hc₂]
      exact hmatch c₂.reverse hc₂.reverse (by rw [Walk.length_reverse, hlen₂])
        (by rw [Walk.getVert_reverse, hlen₂, show 2 * t + 1 - t = t + 1 by omega, ha])
        (by rw [Walk.getVert_reverse, hlen₂, show 2 * t + 1 - (t + 1) = t by omega, hb])

private lemma odd_vertexCycleCount_le_and_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {k t : ℕ} (ht : 1 ≤ t)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = ((2 * t + 1 : ℕ) : ℕ∞)) (u₀ : V) :
    vertexCycleCount G (2 * t + 1) u₀ ≤ nc k (2 * t + 1) ∧
    (Fintype.card V = mooreBound k (2 * t + 1) →
      vertexCycleCount G (2 * t + 1) u₀ = nc k (2 * t + 1)) ∧
    (G.Connected → vertexCycleCount G (2 * t + 1) u₀ = nc k (2 * t + 1) →
      Fintype.card V = mooreBound k (2 * t + 1)) := by
  classical
  have hk2 := (obs_mooreBound hreg hg).2.1
  have hreg' : ∀ x : V, G.degree x = k := (isRegularOfDegree_congr _ _ k).mp hreg
  let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u₀ x = m
  let ball := (Finset.range (t + 1)).biUnion S
  let Et := (S t).sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset
  obtain ⟨hS0_card, hS_card, hnb_ball, hpar⟩ :=
    sphere_structure ht le_rfl ((isRegularOfDegree_congr _ _ k).mp hreg) hg u₀
  have hball_card : #ball = mooreBound k (2 * t + 1) := by
    have hdisj : (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint S := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro x hi hj
      exact hij (Nat.cast_injective
        ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ', hS0_card, add_comm,
      mooreBound_of_odd k ⟨t, rfl⟩, mooreBoundOdd_def]
    simp only [show (2 * t + 1 - 1) / 2 = t by omega, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      simpa [S] using hS_card (i + 1) (Nat.succ_pos i) (by have := Finset.mem_range.mp hi; omega)
  have hcyc : vertexCycleCount G (2 * t + 1) u₀ = #Et := by
    simpa [S, Et] using odd_vertexCycleCount_eq_card_midEdges ht hg u₀
  have hEt_sum : 2 * #Et = ∑ a ∈ S t, (G.neighborFinset a ∩ S t).card := by
    rw [two_mul_card_sym2_filter, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.card_filter]; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, mem_edgeFinset,
      mem_edgeSet]
    exact ⟨fun ⟨hb, _, hadj⟩ ↦ ⟨hadj, hb⟩, fun ⟨hadj, hb⟩ ↦ ⟨hb, hadj.ne, hadj⟩⟩
  have hdeg_le : ∀ a ∈ S t, (G.neighborFinset a ∩ S t).card ≤ k - 1 := fun a ha ↦ by
    obtain ⟨p, hp, hadj, _⟩ := hpar a ha; have hp_not : p ∉ S t := fun hpt ↦ by
      have := Nat.cast_injective
        ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hpt).2); omega
    have hle := Finset.card_le_card (show G.neighborFinset a ∩ S t ⊆ (G.neighborFinset a).erase p
      from fun w hw ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ hp_not (heq ▸ (Finset.mem_inter.mp hw).2), (Finset.mem_inter.mp hw).1⟩)
    rwa [Finset.card_erase_of_mem ((mem_neighborFinset G a p).mpr hadj),
      card_neighborFinset_eq_degree, hreg' a] at hle
  have h2nc : 2 * nc k (2 * t + 1) = (k - 1) * #(S t) := by
    rw [two_mul_nc k (by omega), show (2 * t + 1) / 2 = t by omega, hS_card t ht le_rfl]
    (conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']); ring
  have hsum_le : ∑ a ∈ S t, (G.neighborFinset a ∩ S t).card ≤ (k - 1) * #(S t) :=
    (Finset.sum_le_sum hdeg_le).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  refine ⟨by rw [hcyc]; omega, fun hmoore ↦ ?_, fun hconn heq_nc ↦ ?_⟩
  · have hball_univ := Finset.eq_univ_of_card ball (hball_card.trans hmoore.symm)
    have hdeg_full : ∀ a ∈ S t, (G.neighborFinset a ∩ S t).card = k - 1 := fun a ha ↦ by
      obtain ⟨p, _, hadj, hun⟩ := hpar a ha
      have hsub : (G.neighborFinset a).erase p ⊆ G.neighborFinset a ∩ S t := fun w hw ↦ by
        rw [Finset.mem_erase, mem_neighborFinset] at hw
        refine Finset.mem_inter.mpr ⟨(mem_neighborFinset G a w).mpr hw.2, ?_⟩
        obtain ⟨m, hm, hwm⟩ := Finset.mem_biUnion.mp (hball_univ ▸ Finset.mem_univ w)
        have hmle : m ≤ t := by have := Finset.mem_range.mp hm; omega
        rcases eq_or_lt_of_le hmle with rfl | hmlt
        · exact hwm
        · exact absurd (hun w hw.2 ((Finset.mem_filter.mp hwm).2 ▸ Nat.cast_lt.mpr hmlt)) hw.1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G a p).mpr hadj),
        card_neighborFinset_eq_degree, hreg' a] at hle
      exact le_antisymm (hdeg_le a ha) hle
    have hsum_full : ∑ a ∈ S t, (G.neighborFinset a ∩ S t).card = (k - 1) * #(S t) := by
      rw [Finset.sum_congr rfl hdeg_full, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcyc]; omega
  · have hsum_full : ∑ a ∈ S t, (G.neighborFinset a ∩ S t).card = (k - 1) * #(S t) := by
      rw [hcyc] at heq_nc; omega
    have hdeg_full : ∀ a ∈ S t, (G.neighborFinset a ∩ S t).card = k - 1 := fun a ha ↦ by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum hdeg_le ⟨a, ha, lt_of_le_of_ne (hdeg_le a ha) hne⟩
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_lt; exact hsum_lt.ne hsum_full
    have hclosed : ∀ v ∈ ball, ∀ w, G.Adj v w → w ∈ ball := fun v hv w hadj ↦ by
      obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.mp hv
      have hmle : m ≤ t := by have := Finset.mem_range.mp hm; omega
      rcases eq_or_lt_of_le hmle with hm_eq | hmlt
      · rw [hm_eq] at hvm; obtain ⟨p, hp, hadjp, _⟩ := hpar v hvm
        have hdisj : Disjoint (G.neighborFinset v ∩ S t) {p} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_inter]; rintro ⟨_, hpt⟩
          have := Nat.cast_injective
            ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hpt).2); omega
        have hsub : insert p (G.neighborFinset v ∩ S t) ⊆
            G.neighborFinset v ∩ ball := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with hz_eq | hz
          · rw [hz_eq]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v p).mpr hadjp,
              Finset.mem_biUnion.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), hp⟩⟩
          · rw [Finset.mem_inter] at hz ⊢
            exact ⟨hz.1, Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), hz.2⟩⟩
        have hge : k ≤ (G.neighborFinset v ∩ ball).card := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdisj),
            hdeg_full v hvm] at h1; omega
        have hsub_eq : G.neighborFinset v ∩ ball = G.neighborFinset v :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [card_neighborFinset_eq_degree, hreg' v]; exact hge)
        exact (Finset.mem_inter.mp (hsub_eq ▸ (mem_neighborFinset G v w).mpr hadj)).2
      · exact hnb_ball m hmlt v hvm (by simpa [mem_neighborFinset] using hadj)
    have hne_ball : ball.Nonempty := ⟨u₀, Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
    change Fintype.card V = mooreBound k (2 * t + 1)
    rw [← hball_card, mem_reachable_ball_univ hconn hne_ball hclosed, Finset.card_univ]

end Prop1Odd

/-! ### 2. Even Girth Antipodal Cycle-Count Identity and Bound -/

section Prop1Even

private lemma even_antipodal_unique {V : Type*} {G : SimpleGraph V} {u₁ : V}
    {c : G.Walk u₁ u₁} (hc : c.IsCycle) {h i : ℕ} (hlen : c.length = 2 * h)
    (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) (hi : i ≤ 2 * h)
    (hed : G.edist u₁ (c.getVert i) = (h : ℕ)) : i = h := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [edist_getVert_eq_of_isCycle hc hlen hg (g := 2 * h) (by omega)] at hed
    exact hlt.ne (Nat.cast_injective hed)
  · have hsub : c.getVert i = c.getVert (2 * h - (2 * h - i)) := by congr 1; omega
    rw [hsub, edist_getVert_sub_eq_of_isCycle hc hlen hg (g := 2 * h) (by omega)] at hed
    have := Nat.cast_injective hed; omega

private lemma even_edge_at_antipodal {V : Type*} {G : SimpleGraph V} {u₁ : V}
    {c : G.Walk u₁ u₁} (hc : c.IsCycle) {h : ℕ} (hh : 2 ≤ h) (hlen : c.length = 2 * h)
    (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) {x y : V} (hedx : G.edist u₁ x = (h : ℕ))
    (he : s(x, y) ∈ c.edges) :
    x = c.getVert h ∧ (y = c.getVert (h - 1) ∨ y = c.getVert (h + 1)) := by
  obtain ⟨i, hi, hei⟩ := mem_edges_iff_exists_getVert.mp he
  have hmem : x ∈ s(c.getVert i, c.getVert (i + 1)) := hei ▸ Sym2.mem_mk_left x y
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · have hi_eq := even_antipodal_unique hc hlen hg (by omega) hedx
    subst hi_eq; refine ⟨rfl, .inr ?_⟩
    exact (Sym2.eq_iff.mp hei).elim And.right fun h ↦ absurd h.1 (c.adj_getVert_succ (by omega)).ne
  · have hi_eq := even_antipodal_unique hc hlen hg (by omega) hedx
    have hi_sub : i = h - 1 := by omega
    refine ⟨by rw [hi_sub, show h - 1 + 1 = h by omega], .inl ?_⟩
    have hadj := c.adj_getVert_succ (i := h - 1) (by omega)
    rw [hi_sub, show h - 1 + 1 = h by omega] at hei; rw [show h - 1 + 1 = h by omega] at hadj
    exact (Sym2.eq_iff.mp hei).elim (fun h ↦ absurd h.1 hadj.ne') And.right

/-- In a finite graph `G` of even extended girth `2 * h` (`h ≥ 2`), twice the number of
`(2 * h)`-cycles through `u₁` equals `∑ w ∈ S_h(u₁), d(w) * (d(w) - 1)`, where `d(w)` is the
number of neighbors of `w` in the sphere `S_{h - 1}(u₁)`. -/
theorem even_cycles_eq_sum_antipodal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℕ} (hh : 2 ≤ h)
    (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) (u₁ : V) :
    let S₁p := Finset.univ.filter fun a : V ↦ G.edist u₁ a = ((h - 1 : ℕ) : ℕ∞)
    let S₁h := Finset.univ.filter fun w : V ↦ G.edist u₁ w = (h : ℕ)
    2 * vertexCycleCount G (2 * h) u₁ =
      ∑ w ∈ S₁h, (G.neighborFinset w ∩ S₁p).card * ((G.neighborFinset w ∩ S₁p).card - 1) := by
  intro S₁p S₁h; let P₂ : Finset (V × Sym2 V) := S₁h.biUnion fun w ↦
    ((G.neighborFinset w ∩ S₁p).sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag).map
      ⟨(w, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hP_sum : 2 * #P₂ =
      ∑ w ∈ S₁h, (G.neighborFinset w ∩ S₁p).card * ((G.neighborFinset w ∩ S₁p).card - 1) := by
    rw [Finset.card_biUnion (fun w₁ _ w₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; rintro ⟨x, y⟩ h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨_, _, he₁⟩; rcases Finset.mem_map.mp h₂ with ⟨_, _, he₂⟩
      exact hne ((congrArg Prod.fst he₁).trans (congrArg Prod.fst he₂).symm)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.card_map]; exact two_mul_card_sym2_diag (G.neighborFinset w ∩ S₁p)
  let R : SimpleCycle G → (V × Sym2 V) → Prop := fun γ x ↦
    ∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ x.2 = s(a₁, a₂) ∧ s(x.1, a₁) ∈ γ.edges ∧ s(x.1, a₂) ∈ γ.edges
  have hmem_P2 : ∀ w e, (w, e) ∈ P₂ ↔ w ∈ S₁h ∧ ∃ a₁ a₂, a₁ ≠ a₂ ∧ e = s(a₁, a₂) ∧
      a₁ ∈ G.neighborFinset w ∩ S₁p ∧ a₂ ∈ G.neighborFinset w ∩ S₁p := fun w e ↦ by
    simp only [P₂, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_sym2_iff]
    refine ⟨?_, fun ⟨hw, a₁, a₂, hne, he, ha₁, ha₂⟩ ↦ ⟨w, hw, s(a₁, a₂), ⟨fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption,
      Sym2.mk_isDiag_iff.not.mpr hne⟩, Prod.ext rfl he.symm⟩⟩
    rintro ⟨w', hw', e', ⟨he', hnd⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    induction e' using Sym2.ind with | _ a₁ a₂ =>
    exact ⟨hw', a₁, a₂, Sym2.mk_isDiag_iff.not.mp hnd, rfl, he' a₁ (Sym2.mem_mk_left _ _),
      he' a₂ (Sym2.mem_mk_right _ _)⟩
  have huniq : ∀ {c : G.Walk u₁ u₁} (hc : c.IsCycle), c.length = 2 * h →
      ∀ x ∈ P₂, R (SimpleCycle.ofWalk c hc) x →
      x.1 = c.getVert h ∧ x.2 = s(c.getVert (h - 1), c.getVert (h + 1)) := by
    rintro c hc hlen ⟨w, e⟩ hx ⟨a₁, a₂, hne, he, h1, h2⟩
    have hedw := (Finset.mem_filter.mp ((hmem_P2 w e).mp hx).1).2
    rw [SimpleCycle.mem_edges_ofWalk_iff] at h1 h2
    obtain ⟨hw_eq, ha₁_or⟩ := even_edge_at_antipodal hc hh hlen hg hedw h1
    obtain ⟨_, ha₂_or⟩ := even_edge_at_antipodal hc hh hlen hg hedw h2
    refine ⟨hw_eq, he.trans ?_⟩
    rcases ha₁_or with rfl | rfl <;> rcases ha₂_or with h' | h' <;>
      first | exact absurd h'.symm hne | (rw [h']; done) | (rw [h']; exact Sym2.eq_swap)
  have hC_eq : #(vertexCyclesOfLength G (2 * h) u₁) = #P₂ := by
    refine card_eq_of_unique_rel (vertexCyclesOfLength G (2 * h) u₁) P₂ R ?_ ?_
    · intro γ hγ; obtain ⟨c, hc, hlen, rfl⟩ := exists_walk_at_of_mem_vertexCyclesOfLength hγ
      let w := c.getVert h; let a₁ := c.getVert (h - 1); let a₂ := c.getVert (h + 1)
      have hedw := edist_getVert_eq_of_isCycle hc hlen hg (g := 2 * h) (i := h) (by omega)
      have heda1 := edist_getVert_eq_of_isCycle hc hlen hg (g := 2 * h) (i := h - 1) (by omega)
      have heda2 : G.edist u₁ a₂ = ((h - 1 : ℕ) : ℕ∞) := by
        simpa [show 2 * h - (h - 1) = h + 1 by omega] using
          edist_getVert_sub_eq_of_isCycle hc hlen hg (g := 2 * h) (i := h - 1) (by omega)
      have hadj_a1 : G.Adj w a₁ := by
        have := c.adj_getVert_succ (i := h - 1) (by omega)
        rw [show h - 1 + 1 = h by omega] at this; exact this.symm
      have hadj_a2 : G.Adj w a₂ := c.adj_getVert_succ (by omega)
      have hne_a : a₁ ≠ a₂ := hc.getVert_sub_one_ne_getVert_add_one (by omega)
      have hxP2 : (w, s(a₁, a₂)) ∈ P₂ := (hmem_P2 w s(a₁, a₂)).mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hedw⟩, a₁, a₂, hne_a, rfl,
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G w a₁).mpr hadj_a1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, heda1⟩⟩,
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G w a₂).mpr hadj_a2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, heda2⟩⟩⟩
      refine ⟨(w, s(a₁, a₂)), ⟨hxP2, ⟨a₁, a₂, hne_a, rfl,
        (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (by
          simpa [Sym2.eq_swap, show h - 1 + 1 = h by omega] using
            getVert_mem_edges (p := c) (i := h - 1) (by omega)),
        (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (getVert_mem_edges (p := c) (i := h)
          (by omega))⟩⟩, fun ⟨w', e'⟩ ⟨hx', hR'⟩ ↦ ?_⟩
      obtain ⟨h1, h2⟩ := huniq hc hlen (w', e') hx' hR'; exact Prod.ext h1 h2
    · rintro ⟨w, e⟩ hx; obtain ⟨hwS, a₁, a₂, hne_a, rfl, ha₁, ha₂⟩ := (hmem_P2 w e).mp hx
      have hedw := (Finset.mem_filter.mp hwS).2
      have heda1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₁).2).2
      have heda2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂).2).2
      have hadj₁ : G.Adj a₁ w := ((mem_neighborFinset G w a₁).mp (Finset.mem_inter.mp ha₁).1).symm
      have hadj₂ : G.Adj a₂ w := ((mem_neighborFinset G w a₂).mp (Finset.mem_inter.mp ha₂).1).symm
      obtain ⟨p₁, hp₁, hp₁len⟩ := exists_path_of_edist_eq heda1
      obtain ⟨p₂, hp₂, hp₂len⟩ := exists_path_of_edist_eq heda2
      have hw_not1 : w ∉ p₁.support := fun hm ↦ not_le_of_gt (by omega : h - 1 < h)
        ((Nat.cast_le.mp (hedw ▸ (p₁.takeUntil w hm).edist_le)).trans
          ((p₁.length_takeUntil_le_length hm).trans_eq hp₁len))
      have hw_not2 : w ∉ p₂.support := fun hm ↦ not_le_of_gt (by omega : h - 1 < h)
        ((Nat.cast_le.mp (hedw ▸ (p₂.takeUntil w hm).edist_le)).trans
          ((p₂.length_takeUntil_le_length hm).trans_eq hp₂len))
      have hdisj : ∀ z ∈ p₁.support, z ∈ p₂.support → z = u₁ := fun z hzp₁ hzp₂ ↦ by
        classical
        by_contra hzu
        have hd : ∀ {a : V} (p : G.Walk u₁ a) (hz : z ∈ p.support), p.length = h - 1 →
            (p.dropUntil z hz).length ≤ h - 2 := fun p hz hpl ↦ by
          have := (Walk.not_nil_iff_lt_length (p := p.takeUntil z hz)).mp
            (Walk.not_nil_of_ne (Ne.symm hzu))
          have hp := congrArg Walk.length (p.take_spec hz); rw [Walk.length_append] at hp; omega
        have hd1 := hd p₁ hzp₁ hp₁len; have hd2 := hd p₂ hzp₂ hp₂len
        have hpen := congrArg Walk.penultimate (eq_of_isPath_of_add_lt
          ((hp₁.dropUntil hzp₁).concat
            (fun hm ↦ hw_not1 ((p₁.isSubwalk_dropUntil hzp₁).support_subset hm)) hadj₁)
          ((hp₂.dropUntil hzp₂).concat
            (fun hm ↦ hw_not2 ((p₂.isSubwalk_dropUntil hzp₂).support_subset hm)) hadj₂)
          hg (by rw [Walk.length_concat, Walk.length_concat]; omega))
        rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen; exact hne_a hpen
      let q₂ := Walk.cons hadj₁ (Walk.cons hadj₂.symm p₂.reverse)
      have hq₂ : q₂.IsPath := (Walk.cons_isPath_iff hadj₁ _).mpr
        ⟨(Walk.cons_isPath_iff hadj₂.symm _).mpr ⟨hp₂.reverse, by simpa using hw_not2⟩,
        fun hm ↦ by
          rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hm
          rcases hm with rfl | hm
          · exact hadj₁.ne rfl
          · rw [hdisj a₁ p₁.end_mem_support hm, SimpleGraph.edist_self] at heda1
            exact absurd (Nat.cast_injective heda1.symm) (by omega)⟩
      have hdisj_tail : p₁.support.tail.Disjoint q₂.support.tail := by
        rw [Walk.support_cons, List.tail_cons, List.disjoint_left]; intro z hzp hzq
        rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hzq
        rcases hzq with rfl | hzq
        · exact hw_not1 (List.mem_of_mem_tail hzp)
        · have hzu := hdisj z (List.mem_of_mem_tail hzp) hzq; subst hzu
          have hnd := hp₁.support_nodup; rw [← Walk.cons_tail_support p₁, List.nodup_cons] at hnd
          exact hnd.1 hzp
      have hc := hp₁.isCycle_append hq₂ hdisj_tail (Or.inr (by simp [q₂]))
      have hclen : (p₁.append q₂).length = 2 * h := by
        simp [q₂, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁len, hp₂len]; omega
      let γ := SimpleCycle.ofWalk (p₁.append q₂) hc
      have hγ : γ ∈ vertexCyclesOfLength G (2 * h) u₁ :=
        (mem_vertexCyclesOfLength G (2 * h) u₁ γ).mpr ⟨by rw [SimpleCycle.length_ofWalk, hclen], by
          obtain ⟨e₀, he₀, hu₀⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp
            (Walk.start_mem_support _)
          exact ⟨e₀, (SimpleCycle.mem_edges_ofWalk_iff _ hc e₀).mpr he₀, hu₀⟩⟩
      have hR : R γ (w, s(a₁, a₂)) := ⟨a₁, a₂, hne_a, rfl,
        (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (by
          simp only [q₂, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
          exact .inr (.inl Sym2.eq_swap)),
        (SimpleCycle.mem_edges_ofWalk_iff _ hc _).mpr (by
          simp only [q₂, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
          exact .inr (.inr (.inl trivial)))⟩
      refine ⟨γ, ⟨hγ, hR⟩, fun γ' ⟨hγ', hR'⟩ ↦ ?_⟩
      obtain ⟨c₁, hc₁, hlen₁, rfl⟩ := exists_walk_at_of_mem_vertexCyclesOfLength hγ'
      obtain ⟨hw₁, he₁⟩ := huniq hc₁ hlen₁ (w, s(a₁, a₂)) hx hR'
      obtain ⟨hw₂, he₂⟩ := huniq hc hclen (w, s(a₁, a₂)) hx hR
      have hmatch : ∀ (c₂' : G.Walk u₁ u₁) (hc₂' : c₂'.IsCycle), c₂'.length = 2 * h →
          c₁.getVert h = c₂'.getVert h → c₁.getVert (h - 1) = c₂'.getVert (h - 1) →
          c₁.getVert (h + 1) = c₂'.getVert (h + 1) →
          SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₂' hc₂' :=
        fun c₂' hc₂' hlen₂' hw_ hL hR_ ↦ by
          have hce : c₁ = c₂' := eq_of_isCycle_getVert_mid hc₁ hc₂' hlen₁ hlen₂' hg
            (r := h - 1) (s := h - 1) (by omega) (by omega) (by omega) hL
            (by simpa [show 2 * h - (h - 1) = h + 1 by omega] using hR_)
            (fun j _ _ ↦ by rw [show j = h by omega]; exact hw_)
          subst hce; rfl
      rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨hL, hR_⟩ | ⟨hL, hR_⟩
      · exact hmatch (p₁.append q₂) hc hclen (hw₁.symm.trans hw₂) hL hR_
      · dsimp only [γ]; rw [← SimpleCycle.ofWalk_reverse (p₁.append q₂) hc]
        refine hmatch (p₁.append q₂).reverse hc.reverse (by rw [Walk.length_reverse, hclen])
          (by rw [Walk.getVert_reverse, hclen, show 2 * h - h = h by omega]
              exact hw₁.symm.trans hw₂)
          (by rw [Walk.getVert_reverse, hclen, show 2 * h - (h - 1) = h + 1 by omega]; exact hL)
          (by rw [Walk.getVert_reverse, hclen, show 2 * h - (h + 1) = h - 1 by omega]; exact hR_)
  rw [vertexCycleCount_def, hC_eq, hP_sum]

private lemma mooreBoundEven_sum_eq (k h : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) :
    1 + ∑ m ∈ Finset.Ico 1 h, k * (k - 1) ^ (m - 1) + (k - 1) ^ (h - 1) =
      2 * ∑ i ∈ Finset.range h, (k - 1) ^ i := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), Finset.sum_range_succ, mul_add, ← ih (by omega)]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rhs; rw [Nat.add_sub_cancel]
    calc 1 + (k * (k - 1) ^ n + ∑ m ∈ Finset.Ico 1 (n + 1), k * (k - 1) ^ (m - 1)) +
          (k - 1) ^ (n + 1)
        = (1 + ∑ m ∈ Finset.Ico 1 (n + 1), k * (k - 1) ^ (m - 1) + (k - 1) ^ n) +
            ((k - 1) + 1) * (k - 1) ^ n + (k - 1) ^ (n + 1) - (k - 1) ^ n := by
          rw [← hk_eq]; omega
      _ = (1 + ∑ m ∈ Finset.Ico 1 (n + 1), k * (k - 1) ^ (m - 1) + (k - 1) ^ n) +
            2 * (k - 1) ^ (n + 1) := by
          rw [add_mul, one_mul, ← pow_succ']; omega

private lemma even_vertexCycleCount_le_and_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {k h : ℕ} (hh : 2 ≤ h)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) (u₁ : V) :
    vertexCycleCount G (2 * h) u₁ ≤ nc k (2 * h) ∧
    (Fintype.card V = mooreBound k (2 * h) → vertexCycleCount G (2 * h) u₁ = nc k (2 * h)) ∧
    (G.Connected → vertexCycleCount G (2 * h) u₁ = nc k (2 * h) →
      Fintype.card V = mooreBound k (2 * h)) := by
  classical
  have hk2 := (obs_mooreBound hreg hg).2.1
  have hreg' : ∀ x : V, G.degree x = k := (isRegularOfDegree_congr _ _ k).mp hreg
  let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u₁ x = m
  let ballh := (Finset.range (h + 1)).biUnion S
  obtain ⟨hS0_card, hS_card, hnb_prev, hpar_prev⟩ := sphere_structure (t := h - 1)
    (by omega) (by omega) ((isRegularOfDegree_congr _ _ k).mp hreg) hg u₁
  have hno_adj : ∀ a ∈ S (h - 1), ∀ z ∈ S (h - 1), ¬ G.Adj a z := fun a ha z hz hadj ↦ by
    obtain ⟨pa, hpa, hpa_len⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp ha).2
    obtain ⟨pz, hpz, hpz_len⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp hz).2
    have hc := cycle_of_disjoint_adj_paths hpa hpz (hpa_len.trans hpz_len.symm) hadj hg
      (by rw [hpa_len]; omega) (by omega)
    have hlen_c : (pa.append (Walk.cons hadj pz.reverse)).length < 2 * h := by
      simp [Walk.length_append, Walk.length_cons, Walk.length_reverse, hpa_len, hpz_len]; omega
    exact not_lt_of_ge (Nat.cast_le.mp (hg ▸ hc.egirth_le_length)) hlen_c
  have ha_nbrs : ∀ a ∈ S (h - 1), ∃ p ∈ S (h - 2), G.Adj a p ∧
      G.neighborFinset a ∩ S h = (G.neighborFinset a).erase p := fun a ha ↦ by
    obtain ⟨p, hp, hadj, hun⟩ := hpar_prev a ha
    have hp_mem : p ∈ S (h - 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [show h - 1 - 1 = h - 2 by omega] using (Finset.mem_filter.mp hp).2⟩
    refine ⟨p, hp_mem, hadj, ?_⟩
    ext w; simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
    refine ⟨fun ⟨hw, hwS⟩ ↦ ⟨fun hwp ↦ ?_, hw⟩, fun ⟨hne, hw⟩ ↦ ⟨hw, ?_⟩⟩
    · have h1 := (Finset.mem_filter.mp hp_mem).2; have h2 := (Finset.mem_filter.mp hwS).2
      rw [← hwp, h2] at h1; exact absurd (Nat.cast_injective h1) (by omega)
    · have htri := G.edist_triangle (u := u₁) (v := a) (w := w)
      rw [(Finset.mem_filter.mp ha).2, edist_eq_one_iff_adj.mpr hw] at htri
      have h_eq : ((h - 1 : ℕ) : ℕ∞) + 1 = (h : ℕ∞) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (htri.trans_eq h_eq) ?_⟩
      by_contra! hlt
      have hle' : G.edist u₁ w ≤ ((h - 1 : ℕ) : ℕ∞) := by
        cases h1 : G.edist u₁ w with
        | top => rw [h1] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe d => rw [h1] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
      rcases lt_or_eq_of_le hle' with hlt' | heq'
      · exact hne (hun w hw hlt')
      · exact hno_adj a ha w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'⟩) hw
  have hw_bounds : ∀ w ∈ S h,
      1 ≤ (G.neighborFinset w ∩ S (h - 1)).card ∧ (G.neighborFinset w ∩ S (h - 1)).card ≤ k := by
    intro w hw; have hedw := (Finset.mem_filter.mp hw).2; refine ⟨?_, ?_⟩
    · obtain ⟨q, _, hqlen⟩ := exists_path_of_edist_eq hedw
      obtain ⟨_, hadj, hqed⟩ := pred_mem_of_edist_eq (by omega) hqlen hedw
      exact Finset.card_pos.mpr ⟨q.penultimate, Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G w _).mpr hadj.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqed⟩⟩⟩
    · have hex : ∀ a ∈ G.neighborFinset w ∩ S (h - 1), ∃ p : G.Walk u₁ a,
          p.IsPath ∧ p.length = h - 1 := fun a ha ↦
        exists_path_of_edist_eq (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
      let firstStep : V → V := fun a ↦
        if ha : a ∈ G.neighborFinset w ∩ S (h - 1) then (Classical.choose (hex a ha)).snd else u₁
      have hfs : ∀ a (ha : a ∈ G.neighborFinset w ∩ S (h - 1)),
          firstStep a = (Classical.choose (hex a ha)).snd := fun _ _ ↦ by
        dsimp only [firstStep]; split_ifs; rfl
      have hcard := Finset.card_le_card_of_injOn firstStep (fun a ha ↦ by
        simp only [Finset.mem_coe] at ha; rw [hfs a ha]
        exact (mem_neighborFinset G u₁ _).mpr ((Classical.choose (hex a ha)).adj_snd
          (Walk.not_nil_iff_lt_length.mpr (by rw [(Classical.choose_spec (hex a ha)).2]; omega))))
        (fun a₁ ha₁ a₂ ha₂ heq ↦ by
          simp only [Finset.mem_coe] at ha₁ ha₂; rw [hfs a₁ ha₁, hfs a₂ ha₂] at heq
          set p₁ := Classical.choose (hex a₁ ha₁); set p₂ := Classical.choose (hex a₂ ha₂)
          obtain ⟨hp₁, hplen₁⟩ := Classical.choose_spec (hex a₁ ha₁)
          obtain ⟨hp₂, hplen₂⟩ := Classical.choose_spec (hex a₂ ha₂)
          have hw₁ := ((mem_neighborFinset G w a₁).mp (Finset.mem_inter.mp ha₁).1).symm
          have hw₂ := ((mem_neighborFinset G w a₂).mp (Finset.mem_inter.mp ha₂).1).symm
          have hw_not₁ : w ∉ p₁.support := fun hm ↦ not_le_of_gt (by omega : h - 1 < h)
            ((Nat.cast_le.mp (hedw ▸ (p₁.takeUntil w hm).edist_le)).trans
              ((p₁.length_takeUntil_le_length hm).trans_eq hplen₁))
          have hw_not₂ : w ∉ p₂.support := fun hm ↦ not_le_of_gt (by omega : h - 1 < h)
            ((Nat.cast_le.mp (hedw ▸ (p₂.takeUntil w hm).edist_le)).trans
              ((p₂.length_takeUntil_le_length hm).trans_eq hplen₂))
          have hst : ∀ {x y : V} (p : G.Walk x y), p.length = h - 1 →
              p.tail.support ⊆ p.support := fun p hpl z hz ↦ by
            rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))] at hz
            exact List.mem_of_mem_tail hz
          have hcat := eq_of_isPath_of_add_lt ((Walk.isPath_copy _ heq rfl).mpr
            (hp₁.tail.concat (fun hm ↦ hw_not₁ (hst p₁ hplen₁ hm)) hw₁))
            (hp₂.tail.concat (fun hm ↦ hw_not₂ (hst p₂ hplen₂ hm)) hw₂) hg
            (by rw [Walk.length_copy, Walk.length_concat, Walk.length_concat, Walk.length_tail,
              Walk.length_tail, hplen₁, hplen₂]; omega)
          have hpen := congrArg Walk.penultimate hcat
          have hpc : ∀ {x y x' y' : V} (p : G.Walk x y) (hx : x = x') (hy : y = y'),
              (p.copy hx hy).penultimate = p.penultimate := fun _ hx hy ↦ by subst hx hy; rfl
          rwa [hpc _ heq rfl, Walk.penultimate_concat, Walk.penultimate_concat] at hpen)
      rwa [card_neighborFinset_eq_degree, hreg' u₁] at hcard
  have hsum_Sh : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card = k * (k - 1) ^ (h - 1) := by
    have hdc : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card =
        ∑ a ∈ S (h - 1), (G.neighborFinset a ∩ S h).card := by
      have hL : ∀ s t : Finset V, ∑ x ∈ s, (G.neighborFinset x ∩ t).card =
          ∑ x ∈ s, ∑ y ∈ t, (if G.Adj x y then 1 else 0) := fun s t ↦
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          exact Finset.sum_congr (by ext y; simp [Finset.mem_inter, mem_neighborFinset, and_comm])
            fun _ _ ↦ rfl
      rw [hL, hL, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]
    have ha_deg : ∀ a ∈ S (h - 1), (G.neighborFinset a ∩ S h).card = k - 1 := fun a ha ↦ by
      obtain ⟨p, _, hadj, heq⟩ := ha_nbrs a ha
      rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset G a p).mpr hadj),
        card_neighborFinset_eq_degree, hreg' a]
    rw [hdc, Finset.sum_congr rfl ha_deg, Finset.sum_const, smul_eq_mul,
      hS_card (h - 1) (by omega) le_rfl, mul_comm, ← mul_assoc, mul_comm (k - 1) k, mul_assoc,
      ← pow_succ', show h - 1 - 1 + 1 = h - 1 by omega]
  have hcyc_eq : 2 * vertexCycleCount G (2 * h) u₁ = ∑ w ∈ S h,
      (G.neighborFinset w ∩ S (h - 1)).card * ((G.neighborFinset w ∩ S (h - 1)).card - 1) := by
    have hnb_congr : ∀ w : V, @neighborFinset V G w (Subtype.fintype _) =
        @neighborFinset V G w (‹G.LocallyFinite› w) := fun _ ↦ by ext; simp [mem_neighborFinset]
    simpa [S, hnb_congr] using even_cycles_eq_sum_antipodal hh hg u₁
  have h2nc : 2 * nc k (2 * h) = k * (k - 1) ^ h := by
    rw [two_mul_nc k (by omega), Nat.mul_div_right _ (by decide : 0 < 2)]
  have hsum_le : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card *
      ((G.neighborFinset w ∩ S (h - 1)).card - 1) ≤ (k - 1) * (k * (k - 1) ^ (h - 1)) := by
    calc ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card *
            ((G.neighborFinset w ∩ S (h - 1)).card - 1)
        ≤ ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card * (k - 1) :=
          Finset.sum_le_sum fun w hw ↦ Nat.mul_le_mul_left _ (by have := (hw_bounds w hw).2; omega)
      _ = (k - 1) * (k * (k - 1) ^ (h - 1)) := by rw [← Finset.sum_mul, mul_comm, hsum_Sh]
  have hpow_eq : (k - 1) * (k * (k - 1) ^ (h - 1)) = k * (k - 1) ^ h := by
    rw [← mul_assoc, mul_comm (k - 1) k, mul_assoc, ← pow_succ', show h - 1 + 1 = h by omega]
  have hdisj : (Finset.range (h + 1) : Set ℕ).PairwiseDisjoint S := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x hi hj; exact hij (Nat.cast_injective
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  have hball_sum : #ballh = 1 + ∑ m ∈ Finset.Ico 1 h, k * (k - 1) ^ (m - 1) + #(S h) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ, Finset.range_eq_Ico,
      show Finset.Ico 0 h = insert 0 (Finset.Ico 1 h) by ext x; simp; omega,
      Finset.sum_insert (by simp), hS0_card]
    rw [Finset.sum_congr rfl fun m hm ↦ hS_card m (Finset.mem_Ico.mp hm).1
      (by have := (Finset.mem_Ico.mp hm).2; omega)]
  have hmoore_eq : mooreBound k (2 * h) =
      1 + ∑ m ∈ Finset.Ico 1 h, k * (k - 1) ^ (m - 1) + (k - 1) ^ (h - 1) := by
    rw [mooreBound_of_even k ⟨h, by ring⟩, mooreBoundEven_def,
      Nat.mul_div_right _ (by decide : 0 < 2), mooreBoundEven_sum_eq k h (by omega) (by omega)]
  refine ⟨by omega, fun hmoore ↦ ?_, fun hconn heq_nc ↦ ?_⟩
  · have hSh_ge : (k - 1) ^ (h - 1) ≤ #(S h) := Nat.le_of_mul_le_mul_left (by
      calc k * (k - 1) ^ (h - 1) = ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card := hsum_Sh.symm
        _ ≤ ∑ _ ∈ S h, k := Finset.sum_le_sum fun w hw ↦ (hw_bounds w hw).2
        _ = k * #(S h) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]) (by omega)
    have hball_le : #ballh ≤ mooreBound k (2 * h) := hmoore ▸ Finset.card_le_univ ballh
    have hSh_eq : #(S h) = (k - 1) ^ (h - 1) := by rw [hball_sum, hmoore_eq] at hball_le; omega
    have hdeg_k : ∀ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card = k := fun w hw ↦ by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun x hx ↦ (hw_bounds x hx).2)
        ⟨w, hw, lt_of_le_of_ne (hw_bounds w hw).2 hne⟩
      rw [Finset.sum_const, smul_eq_mul, mul_comm, hSh_eq] at hsum_lt; exact hsum_lt.ne hsum_Sh
    have hsum_full : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card *
        ((G.neighborFinset w ∩ S (h - 1)).card - 1) = k * (k - 1) ^ h := by
      rw [Finset.sum_congr rfl fun w hw ↦ by rw [hdeg_k w hw], Finset.sum_const, smul_eq_mul,
        hSh_eq, ← hpow_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hcyc_eq, hsum_full, h2nc])
  · have hsum_full : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card *
        ((G.neighborFinset w ∩ S (h - 1)).card - 1) = (k - 1) * (k * (k - 1) ^ (h - 1)) := by
      have h2 := congrArg (2 * ·) heq_nc; rwa [hcyc_eq, h2nc, ← hpow_eq] at h2
    have hdeg_k : ∀ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card = k := fun w hw ↦ by
      by_contra hne
      have hlt : (G.neighborFinset w ∩ S (h - 1)).card < k := lt_of_le_of_ne (hw_bounds w hw).2 hne
      have hsum_lt := Finset.sum_lt_sum
        (f := fun x ↦ (G.neighborFinset x ∩ S (h - 1)).card *
          ((G.neighborFinset x ∩ S (h - 1)).card - 1))
        (g := fun x ↦ (G.neighborFinset x ∩ S (h - 1)).card * (k - 1))
        (fun x hx ↦ Nat.mul_le_mul_left _ (by have := (hw_bounds x hx).2; omega))
        ⟨w, hw, Nat.mul_lt_mul_of_pos_left (by omega) (hw_bounds w hw).1⟩
      rw [← Finset.sum_mul, hsum_Sh, mul_comm] at hsum_lt; exact hsum_lt.ne hsum_full
    have hSh_eq : #(S h) = (k - 1) ^ (h - 1) := by
      have hd : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card = k * #(S h) := by
        rw [Finset.sum_congr rfl hdeg_k, Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left (by omega) (hd.symm.trans hsum_Sh)
    have hclosed : ∀ v ∈ ballh, ∀ w, G.Adj v w → w ∈ ballh := fun v hv w hadj ↦ by
      have hw_nb : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hadj
      obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.mp hv
      have hm_le : m ≤ h := by have := Finset.mem_range.mp hm; omega
      rcases eq_or_lt_of_le hm_le with hm_eq | hmh
      · rw [hm_eq] at hvm
        have hsub_eq : G.neighborFinset v ∩ S (h - 1) = G.neighborFinset v :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hdeg_k v hvm, card_neighborFinset_eq_degree, hreg' v])
        exact Finset.mem_biUnion.mpr ⟨h - 1, Finset.mem_range.mpr (by omega),
          (Finset.mem_inter.mp (hsub_eq ▸ hw_nb)).2⟩
      · rcases eq_or_lt_of_le (by omega : m ≤ h - 1) with hm_eq' | hmlt
        · rw [hm_eq'] at hvm; obtain ⟨p, hp, _, heq_Sh⟩ := ha_nbrs v hvm
          by_cases hwp : w = p
          · exact Finset.mem_biUnion.mpr ⟨h - 2, Finset.mem_range.mpr (by omega), hwp ▸ hp⟩
          · exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr (by omega),
              (Finset.mem_inter.mp (heq_Sh.symm ▸ Finset.mem_erase.mpr ⟨hwp, hw_nb⟩)).2⟩
        · obtain ⟨j, hj1, hj2⟩ := Finset.mem_biUnion.mp
            (hnb_prev m hmlt v hvm (by simpa [mem_neighborFinset] using hadj))
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hj1; omega), hj2⟩
    have hne_ball : ballh.Nonempty := ⟨u₁, Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
    have hcard_eq : Fintype.card V = #ballh := by
      rw [mem_reachable_ball_univ hconn hne_ball hclosed, Finset.card_univ]
    change Fintype.card V = mooreBound k (2 * h); rw [hcard_eq, hball_sum, hSh_eq, hmoore_eq]

end Prop1Even

/-! ### 3. Main Extremal Cycle-Count Theorems, Moore VGR Witnesses, and Disconnected Errata -/

section Prop1MainAndWitnesses

private lemma single_vertex_prop1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k g : ℕ} (hreg : G.IsRegularOfDegree k) (hg : G.egirth = (g : ℕ∞))
    (u : V) : vertexCycleCount G g u ≤ nc k g ∧
    (Fintype.card V = mooreBound k g → vertexCycleCount G g u = nc k g) ∧
    (G.Connected → vertexCycleCount G g u = nc k g → Fintype.card V = mooreBound k g) := by
  have hg3 := (obs_mooreBound hreg hg).1; rcases Nat.even_or_odd g with ⟨h, hh⟩ | ⟨t, ht⟩
  · have hge : g = 2 * h := by omega
    subst hge; exact even_vertexCycleCount_le_and_eq (by omega) hreg hg u
  · subst ht; exact odd_vertexCycleCount_le_and_eq (by omega) hreg hg u

/-- Every `vgr(v, k, g, lam)`-graph of odd girth `g` satisfies `lam ≤ nc k g`. -/
theorem prop1_le_nc_odd {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) (hg : Odd g) : lam ≤ nc k g := by
  classical
  have hg3 := h.three_le_girth; obtain ⟨t, rfl⟩ := hg; obtain ⟨u⟩ := h.nonempty
  exact h.vertexCycleCount_eq u ▸
    (odd_vertexCycleCount_le_and_eq (by omega) h.isRegularOfDegree h.egirth_eq u).1

/-- Every `vgr(v, k, g, lam)`-graph of even girth `g` satisfies `lam ≤ nc k g`. -/
theorem prop1_le_nc_even {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) (hg : Even g) : lam ≤ nc k g := by
  classical
  have hg3 := h.three_le_girth; obtain ⟨m, hm⟩ := hg
  have hge : g = 2 * m := by omega
  subst hge; obtain ⟨u⟩ := h.nonempty
  exact h.vertexCycleCount_eq u ▸
    (even_vertexCycleCount_le_and_eq (by omega) h.isRegularOfDegree h.egirth_eq u).1

/-- Every `vgr(v, k, g, lam)`-graph satisfies `lam ≤ nc k g`. -/
theorem prop1_le_nc {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : lam ≤ nc k g :=
  (Nat.even_or_odd g).elim (prop1_le_nc_even h) (prop1_le_nc_odd h)

/-- Every `(k, g)`-Moore graph is a `vgr(mooreBound k g, k, g, nc k g)`-graph. -/
theorem IsMooreGraph.isVGRWith {V : Type*} [Fintype V] {G : SimpleGraph V} {k g : ℕ}
    (h : IsMooreGraph G k g) : IsVGRWith G (mooreBound k g) k g (nc k g) := by
  classical
  rw [isVGRWith_iff]; exact ⟨h.card_eq, h.isRegularOfDegree, h.egirth_eq,
    fun u ↦ (single_vertex_prop1 h.isRegularOfDegree h.egirth_eq u).2.1 h.card_eq⟩

/-- Every `(k, g)`-Moore `vgr(v, k, g, lam)`-graph attains `lam = nc k g`. -/
theorem prop1_moore_imp_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (hvgr : IsVGRWith G v k g lam) (hmoore : IsMooreGraph G k g) : lam = nc k g := by
  obtain ⟨u⟩ := hvgr.nonempty
  rw [← hvgr.vertexCycleCount_eq u, hmoore.isVGRWith.vertexCycleCount_eq u]

/-- A connected `vgr(v, k, g, lam)`-graph attains `lam = nc k g` if and only if it is a
`(k, g)`-Moore graph. -/
theorem prop1_eq_nc_iff_isMooreGraph_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v k g lam : ℕ} (hvgr : IsVGRWith G v k g lam) (hconn : G.Connected) :
    lam = nc k g ↔ IsMooreGraph G k g := by
  classical
  refine ⟨fun heq ↦ ?_, prop1_moore_imp_eq hvgr⟩
  obtain ⟨u⟩ := hvgr.nonempty; rw [isMooreGraph_iff]
  exact ⟨hvgr.isRegularOfDegree, hvgr.egirth_eq, (single_vertex_prop1 hvgr.isRegularOfDegree
    hvgr.egirth_eq u).2.2 hconn (by rw [hvgr.vertexCycleCount_eq u, heq])⟩

/-- For `k ≥ 2`, `K_{k+1}` on `Fin (k + 1)` is `vgr(k + 1, k, 3, k.choose 2)`. -/
theorem isVGRWith_completeGraph {k : ℕ} (hk : 2 ≤ k) :
    IsVGRWith (⊤ : SimpleGraph (Fin (k + 1))) (k + 1) k 3 (k.choose 2) := by
  simpa [mooreBound_three, Nat.add_comm, nc_three] using (isMooreGraph_completeGraph hk).isVGRWith

/-- Existence witness `ExistsVGR (k + 1) k 3 (k.choose 2)` for all `k ≥ 2`. -/
theorem existsVGR_completeGraph {k : ℕ} (hk : 2 ≤ k) : ExistsVGR (k + 1) k 3 (k.choose 2) :=
  (isVGRWith_completeGraph hk).existsVGR

/-- `K_4` is `vgr(4, 3, 3, 3)`. -/
theorem isVGRWith_top_fin_four : IsVGRWith (⊤ : SimpleGraph (Fin 4)) 4 3 3 3 :=
  isVGRWith_completeGraph (by omega)

/-- Existence witness `ExistsVGR 4 3 3 3` via `K_4`. -/
theorem existsVGR_top_fin_four : ExistsVGR 4 3 3 3 := isVGRWith_top_fin_four.existsVGR

/-- `K_{3,3}` is `vgr(6, 3, 4, 6)`. -/
theorem isVGRWith_completeBipartiteGraph_fin_three_three :
    IsVGRWith (completeBipartiteGraph (Fin 3) (Fin 3)) 6 3 4 6 := by
  simpa [mooreBound_three_four, nc_three_four] using
    isMooreGraph_completeBipartiteGraph_fin_three_three.isVGRWith

/-- Existence witness `ExistsBipartiteVGR 6 3 4 6` via `K_{3,3}`. -/
theorem existsBipartiteVGR_completeBipartiteGraph_fin_three_three : ExistsBipartiteVGR 6 3 4 6 :=
  isVGRWith_completeBipartiteGraph_fin_three_three.existsBipartiteVGR
    (IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3))

/-- For `g ≥ 3`, `cycleGraph g` is `vgr(g, 2, g, 1)`. -/
theorem isVGRWith_cycleGraph {g : ℕ} (hg : 3 ≤ g) : IsVGRWith (cycleGraph g) g 2 g 1 := by
  simpa [mooreBound_two_left hg, nc_two_left (by omega : 2 ≤ g)] using
    (isMooreGraph_cycleGraph hg).isVGRWith

/-- Existence witness `ExistsVGR g 2 g 1` for all `g ≥ 3`. -/
theorem existsVGR_cycleGraph {g : ℕ} (hg : 3 ≤ g) : ExistsVGR g 2 g 1 :=
  (isVGRWith_cycleGraph hg).existsVGR

/-- Disconnected odd-girth counterexample (`K_4 ⊕g K_4`: `vgr(8, 3, 3, 3)`, `3 = nc 3 3`, not
`(3, 3)`-Moore). -/
theorem disproof_prop1_odd :
    IsVGRWith ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) 8 3 3 3 ∧ 3 = nc 3 3 ∧
      ¬ IsMooreGraph ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) 3 3 :=
  ⟨IsVGRWith.sum isVGRWith_top_fin_four isVGRWith_top_fin_four, nc_three_three.symm, fun hm ↦ by
    have hc := hm.card_eq; simp [Fintype.card_sum, Fintype.card_fin] at hc⟩

/-- Disconnected even-girth counterexample (`K_{3,3} ⊕g K_{3,3}`: `vgr(12, 3, 4, 6)`, `6 = nc 3 4`,
not `(3, 4)`-Moore). -/
theorem disproof_prop1_even :
    IsVGRWith (completeBipartiteGraph (Fin 3) (Fin 3) ⊕g
        completeBipartiteGraph (Fin 3) (Fin 3)) 12 3 4 6 ∧
      6 = nc 3 4 ∧ ¬ IsMooreGraph (completeBipartiteGraph (Fin 3) (Fin 3) ⊕g
        completeBipartiteGraph (Fin 3) (Fin 3)) 3 4 :=
  ⟨IsVGRWith.sum isVGRWith_completeBipartiteGraph_fin_three_three
    isVGRWith_completeBipartiteGraph_fin_three_three, nc_three_four.symm, fun hm ↦ by
    have hc := hm.card_eq; simp [Fintype.card_sum, Fintype.card_fin] at hc⟩

end Prop1MainAndWitnesses

end Papers.arxiv_2408_14557
