module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Reza Hosseini Dolatabadi,
   Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, "On the Δ-edge stability number of
   graphs", arXiv:2403.05254 (v2), https://arxiv.org/abs/2403.05254, DOI:
   https://doi.org/10.1016/j.ejc.2025.104167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2403_05254.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Characterization of Minimum Mitigating Sets Which Are Matchings

This module formalizes the second part of Section 2 (`\label{lem: tutte lemma}` and
`\label{thm:minimum-mitigating}`) of Akbari, Hosseini Dolatabadi, Jamaali, Klavžar, and Movarraei
(`arXiv:2403.05254v2`) on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers under
standard Lean axioms:

- `exists_isMatching_saturating_of_relOddComponents_le`: relative Tutte saturation criterion
  (`\label{lem: tutte lemma}`), re-exported in `Papers.«arxiv-2403.05254»` from
  `SimpleGraph.exists_isMatching_saturating_of_relOddComponents_le`
  (`PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge`).
- `exists_isMatching_saturating_core_iff_exists_isMatchingSet_edgeStability`:
  equivalence between a matching saturating `core G` and a minimum mitigating set that is a
  matching.
- `exists_isMatching_saturating_core_iff_forall_setClosedNeighborSet`: equivalence between a
  matching saturating `core G` and `edgeStability (G[N[S]]) ≤ |V(G[N[S]])| / 2` for every
  `S ⊆ core G`.
- `saturating_core_min_mitigating_tfae`: full three-way equivalence (`List.TFAE`).
- Concrete witnesses: `saturating_core_min_mitigating_cycleGraph_four` (`C₄` satisfies all three
  conditions) and `not_exists_isMatching_saturating_core_top_fin_three` (`K₃` refutes all three
  conditions).

## Source correspondence

- `\label{lem: tutte lemma}` (`main.tex`, lines 152–165):
  `exists_isMatching_saturating_of_relOddComponents_le` (proved in
  `PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge` as
  `SimpleGraph.exists_isMatching_saturating_of_relOddComponents_le`).
- `\label{thm:minimum-mitigating}` (`main.tex`, lines 169–195):
  `exists_isMatching_saturating_core_iff_exists_isMatchingSet_edgeStability`,
  `exists_isMatching_saturating_core_iff_forall_setClosedNeighborSet`,
  `saturating_core_min_mitigating_tfae`,
  `saturating_core_min_mitigating_cycleGraph_four`,
  `not_exists_isMatching_saturating_core_top_fin_three`.
-/

public section

namespace Papers.arxiv_2403_05254

open Finset SimpleGraph

/-! ### 1. Relative Tutte Saturation and Minimum Mitigating Matchings -/

section MinimumMitigatingMatching

variable {V : Type*}

/-- **Relative Tutte saturation criterion**: if `G.relOddComponents A S ≤ S.ncard` for every
subset `S : Set V`, then `G` admits a matching `M : G.Subgraph` saturating `A` (`A ⊆ M.verts`). -/
theorem exists_isMatching_saturating_of_relOddComponents_le [Finite V]
    {G : SimpleGraph V} {A : Set V} (h : ∀ S : Set V, G.relOddComponents A S ≤ S.ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ A ⊆ M.verts :=
  SimpleGraph.exists_isMatching_saturating_of_relOddComponents_le h

private lemma maxDegree_pos_of_ne_bot_mm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : 0 < G.maxDegree :=
  Nat.pos_of_ne_zero (maxDegree_eq_zero_iff.not.mpr hG)

private lemma subgraph_matching_to_finset [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {A : Set V} (hA : A ⊆ M.verts) :
    ∃ Mfin : Finset (Sym2 V),
      G.IsMatchingSet (Mfin : Set (Sym2 V)) ∧ A ⊆ (edgeMatchingVerts Mfin : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Mfin : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e ∈ M.edgeSet
  have hcoe : (Mfin : Set (Sym2 V)) = M.edgeSet := by
    ext e
    simp only [Mfin, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
    exact ⟨And.right, fun he ↦ ⟨M.edgeSet_subset he, he⟩⟩
  refine ⟨Mfin, hcoe ▸ hM.isMatchingSet_edgeSet, fun v hv ↦ ?_⟩
  obtain ⟨w, hvw, _⟩ := hM (hA hv)
  exact Finset.mem_coe.mpr (mem_edgeMatchingVerts_iff.mpr
    ⟨s(v, w), Finset.mem_coe.mp (hcoe ▸ show s(v, w) ∈ M.edgeSet from hvw),
      Sym2.mem_mk_left v w⟩)

private lemma isMatchingSet_insert_of_notMem [DecidableEq V] {G : SimpleGraph V}
    {L : Finset (Sym2 V)} (hL : G.IsMatchingSet (L : Set (Sym2 V))) {u v : V}
    (huv : G.Adj u v) (hu : u ∉ edgeMatchingVerts L) (hv : v ∉ edgeMatchingVerts L) :
    G.IsMatchingSet ((insert s(u, v) L : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [Finset.coe_insert, isMatchingSet_iff]
  refine ⟨Set.insert_subset huv hL.1, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  have hdisj : ∀ e ∈ L, Disjoint (s(u, v) : Set V) (e : Set V) := fun e he ↦
    Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ (Sym2.mem_iff.mp hw₁).elim
      (fun h ↦ hu (mem_edgeMatchingVerts_iff.mpr ⟨e, he, h ▸ hw₂⟩))
      (fun h ↦ hv (mem_edgeMatchingVerts_iff.mpr ⟨e, he, h ▸ hw₂⟩))
  rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
  · exact (hne rfl).elim
  · exact hdisj e₂ he₂
  · exact (hdisj e₁ he₁).symm
  · exact hL.2 he₁ he₂ hne

private lemma exists_min_matching_from_single_unmatched [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hM_sat : core G ⊆ edgeMatchingVerts M) :
    ∀ k : ℕ, ∀ (L' : Finset (Sym2 V)) (u : V),
      G.IsMatchingSet (L' : Set (Sym2 V)) →
      L'.card = edgeStability G - 1 →
      u ∈ core G →
      u ∉ edgeMatchingVerts L' →
      core G ⊆ insert u (edgeMatchingVerts L') →
      (M \ L').card ≤ k →
      ∃ L : Finset (Sym2 V),
        IsMitigatingSet G (L : Set (Sym2 V)) ∧
        L.card = edgeStability G ∧
        G.IsMatchingSet (L : Set (Sym2 V)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L' u hL' hL'_card huCore huNot hcov hdiff
    obtain ⟨eM, heMM, hueM⟩ := mem_edgeMatchingVerts_iff.mp (hM_sat huCore)
    obtain ⟨y, hy_eq⟩ := Sym2.mem_iff_exists.mp hueM
    subst hy_eq
    have heM_notL' : s(u, y) ∉ L' := fun h ↦
      huNot (mem_edgeMatchingVerts_iff.mpr ⟨s(u, y), h, Sym2.mem_mk_left u y⟩)
    by_cases hyNot : y ∉ edgeMatchingVerts L'
    · let L : Finset (Sym2 V) := insert s(u, y) L'
      have hL_match : G.IsMatchingSet (L : Set (Sym2 V)) :=
        isMatchingSet_insert_of_notMem hL' (hM.1 heMM) huNot hyNot
      have hL_mit : IsMitigatingSet G (L : Set (Sym2 V)) := by
        rw [isMitigatingSet_iff_exists_incidence hG hL_match.1]
        intro v hv
        rcases Finset.mem_insert.mp (hcov hv) with rfl | hvL'
        · exact ⟨s(v, y), Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩
        · obtain ⟨e, heL', hve⟩ := mem_edgeMatchingVerts_iff.mp hvL'
          exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem heL'), hve⟩
      have hpos : 0 < edgeStability G := edgeStability_pos hG
      refine ⟨L, hL_mit, ?_, hL_match⟩
      rw [Finset.card_insert_of_notMem heM_notL', hL'_card]
      omega
    · rw [not_not] at hyNot
      obtain ⟨e', he'L', hye'⟩ := mem_edgeMatchingVerts_iff.mp hyNot
      obtain ⟨x, hx_eq⟩ := Sym2.mem_iff_exists.mp hye'
      subst hx_eq
      have hne_ux : u ≠ x := fun h ↦ huNot (mem_edgeMatchingVerts_iff.mpr
        ⟨s(y, x), he'L', h ▸ Sym2.mem_mk_right y x⟩)
      have hne_yx : y ≠ x := G.ne_of_adj (hL'.1 he'L')
      have he'_notM : s(y, x) ∉ M := fun h ↦ by
        have heq := hM.eq_of_mem heMM h (Sym2.mem_mk_right u y) (Sym2.mem_mk_left y x)
        rcases Sym2.eq_iff.mp heq with ⟨_, hyx⟩ | ⟨hux, _⟩
        · exact hne_yx hyx
        · exact hne_ux hux
      let L_er : Finset (Sym2 V) := L'.erase s(y, x)
      let L'_new : Finset (Sym2 V) := insert s(u, y) L_er
      have hL_erase_not : ∀ e ∈ L_er, u ∉ e ∧ y ∉ e := fun e he ↦ by
        obtain ⟨hne_e, heL'⟩ := Finset.mem_erase.mp he
        exact ⟨fun hu' ↦ huNot (mem_edgeMatchingVerts_iff.mpr ⟨e, heL', hu'⟩),
               fun hy' ↦ hne_e (hL'.eq_of_mem heL' he'L' hy' (Sym2.mem_mk_left y x))⟩
      have hu_not_er : u ∉ edgeMatchingVerts L_er := fun h ↦
        let ⟨e, he, hue⟩ := mem_edgeMatchingVerts_iff.mp h; (hL_erase_not e he).1 hue
      have hy_not_er : y ∉ edgeMatchingVerts L_er := fun h ↦
        let ⟨e, he, hye⟩ := mem_edgeMatchingVerts_iff.mp h; (hL_erase_not e he).2 hye
      have hL_er_match : G.IsMatchingSet (L_er : Set (Sym2 V)) :=
        hL'.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      have hL_new_match : G.IsMatchingSet (L'_new : Set (Sym2 V)) :=
        isMatchingSet_insert_of_notMem hL_er_match (hM.1 heMM) hu_not_er hy_not_er
      have hL_new_card : L'_new.card = edgeStability G - 1 := by
        have hnotin : s(u, y) ∉ L_er := fun h ↦ (hL_erase_not _ h).1 (Sym2.mem_mk_left u y)
        rw [Finset.card_insert_of_notMem hnotin, Finset.card_erase_of_mem he'L', hL'_card]
        have hpos : 0 < L'.card := Finset.card_pos.mpr ⟨_, he'L'⟩
        omega
      have hxNot : x ∉ edgeMatchingVerts L'_new := by
        intro hmem
        obtain ⟨e, he, hxe⟩ := mem_edgeMatchingVerts_iff.mp hmem
        rcases Finset.mem_insert.mp he with rfl | he''
        · rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact hne_ux rfl
          · exact hne_yx rfl
        · obtain ⟨hne_e, heL'⟩ := Finset.mem_erase.mp he''
          exact hne_e (hL'.eq_of_mem heL' he'L' hxe (Sym2.mem_mk_right y x))
      have hcov_new : core G ⊆ insert x (edgeMatchingVerts L'_new) := by
        intro v hv
        by_cases hvx : v = x
        · exact Finset.mem_insert.mpr (Or.inl hvx)
        · refine Finset.mem_insert_of_mem ?_
          rcases Finset.mem_insert.mp (hcov hv) with hvu | hvL'
          · exact mem_edgeMatchingVerts_iff.mpr
              ⟨s(u, y), Finset.mem_insert_self _ _, hvu ▸ Sym2.mem_mk_left _ _⟩
          · obtain ⟨e, heL', hve⟩ := mem_edgeMatchingVerts_iff.mp hvL'
            by_cases hee' : e = s(y, x)
            · subst hee'
              have hvy : v = y := (Sym2.mem_iff.mp hve).resolve_right hvx
              subst hvy
              exact mem_edgeMatchingVerts_iff.mpr
                ⟨s(u, v), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
            · exact mem_edgeMatchingVerts_iff.mpr ⟨e, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hee', heL'⟩), hve⟩
      have hxCore : x ∈ core G := by
        by_contra hxnot
        have hcov_all : ∀ v ∈ core G, ∃ e ∈ (L'_new : Set (Sym2 V)), v ∈ e := fun v hv ↦ by
          rcases Finset.mem_insert.mp (hcov_new hv) with rfl | hvN
          · exact (hxnot hv).elim
          · obtain ⟨e, he, hve⟩ := mem_edgeMatchingVerts_iff.mp hvN
            exact ⟨e, Finset.mem_coe.mpr he, hve⟩
        have hmit_new : IsMitigatingSet G (L'_new : Set (Sym2 V)) :=
          (isMitigatingSet_iff_exists_incidence hG hL_new_match.1).mpr hcov_all
        have hle := edgeStability_le_card_of_isMitigatingSet hmit_new
        have hpos : 0 < edgeStability G := edgeStability_pos hG
        omega
      have hsub_diff : M \ L'_new ⊆ (M \ L').erase s(u, y) := by
        intro e he
        obtain ⟨heM, henot⟩ := Finset.mem_sdiff.mp he
        refine Finset.mem_erase.mpr ⟨fun h ↦ henot (h ▸ Finset.mem_insert_self _ _),
          Finset.mem_sdiff.mpr ⟨heM, fun heL' ↦ ?_⟩⟩
        by_cases hee' : e = s(y, x)
        · exact he'_notM (hee' ▸ heM)
        · exact henot (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hee', heL'⟩))
      have hlt_diff : (M \ L'_new).card < k := by
        have h1 : s(u, y) ∈ M \ L' := Finset.mem_sdiff.mpr ⟨heMM, heM_notL'⟩
        have h2 : (M \ L'_new).card ≤ ((M \ L').erase s(u, y)).card := Finset.card_le_card hsub_diff
        rw [Finset.card_erase_of_mem h1] at h2
        have hpos : 0 < (M \ L').card := Finset.card_pos.mpr ⟨_, h1⟩
        omega
      exact ih (M \ L'_new).card hlt_diff L'_new x hL_new_match hL_new_card hxCore hxNot
        hcov_new le_rfl

private lemma isMitigatingSet_insert_of_deleteEdges [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hmax : (G.deleteEdges ({e} : Set (Sym2 V))).maxDegree = G.maxDegree)
    {S : Finset (Sym2 V)}
    (hS : IsMitigatingSet (G.deleteEdges ({e} : Set (Sym2 V))) (S : Set (Sym2 V))) :
    IsMitigatingSet G ((insert e S : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [isMitigatingSet_def] at hS ⊢
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset he (hS.1.trans (edgeSet_mono (deleteEdges_le _)))
  · have hdel : (G.deleteEdges ((insert e S : Finset (Sym2 V)) : Set (Sym2 V))).neighborSet v =
        ((G.deleteEdges ({e} : Set (Sym2 V))).deleteEdges (S : Set (Sym2 V))).neighborSet v := by
      ext w
      simp only [mem_neighborSet, deleteEdges_adj, Finset.mem_coe, Finset.mem_insert, not_or,
        Set.mem_singleton_iff]
      tauto
    rw [hdel, ← hmax]
    exact hS.2 v

private lemma exists_min_matching_aux [Fintype V] [DecidableEq V] :
    ∀ k : ℕ, ∀ {G : SimpleGraph V} [DecidableRel G.Adj],
      G ≠ ⊥ →
      edgeStability G ≤ k →
      (∃ M : Finset (Sym2 V),
        G.IsMatchingSet (M : Set (Sym2 V)) ∧ core G ⊆ edgeMatchingVerts M) →
      ∃ L : Finset (Sym2 V),
        IsMitigatingSet G (L : Set (Sym2 V)) ∧
        L.card = edgeStability G ∧
        G.IsMatchingSet (L : Set (Sym2 V)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G _ hG hkle ⟨M, hM, hM_sat⟩
    by_cases h1 : edgeStability G = 1
    · obtain ⟨L, hL, hLcard⟩ := exists_isMitigatingSet_card_eq_edgeStability hG
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (hLcard.trans h1)
      have hL_match : G.IsMatchingSet (({e} : Finset (Sym2 V)) : Set (Sym2 V)) := by
        rw [Finset.coe_singleton, isMatchingSet_iff]
        refine ⟨Set.singleton_subset_iff.mpr (hL.subset_edgeSet (Finset.mem_singleton_self e)),
          fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
        rw [Set.mem_singleton_iff] at he₁ he₂
        exact (hne (he₁.trans he₂.symm)).elim
      exact ⟨{e}, hL, hLcard, hL_match⟩
    · have hpos : 0 < edgeStability G := edgeStability_pos hG
      have hge2 : 2 ≤ edgeStability G := by omega
      obtain ⟨L₀, hL₀, hL₀_card⟩ := exists_isMitigatingSet_card_eq_edgeStability hG
      by_cases hsubM : L₀ ⊆ M
      · exact ⟨L₀, hL₀, hL₀_card, hM.mono (Finset.coe_subset.mpr hsubM)⟩
      · obtain ⟨e, heL₀, heNotM⟩ := Finset.not_subset.mp hsubM
        have heG : e ∈ G.edgeSet := hL₀.subset_edgeSet (Finset.mem_coe.mpr heL₀)
        let G' := G.deleteEdges ({e} : Set (Sym2 V))
        have hG'_ne : G' ≠ ⊥ := by
          intro hbot
          have hmit1 : IsMitigatingSet G (({e} : Finset (Sym2 V)) : Set (Sym2 V)) := by
            rw [isMitigatingSet_def, Finset.coe_singleton]
            refine ⟨Set.singleton_subset_iff.mpr heG, fun v ↦ ?_⟩
            have hem : G'.neighborSet v = ∅ := by rw [hbot]; simp
            change (G'.neighborSet v).ncard + 1 ≤ G.maxDegree
            rw [hem, Set.ncard_empty]
            exact maxDegree_pos_of_ne_bot_mm hG
          have hle1 := edgeStability_le_card_of_isMitigatingSet hmit1
          simp only [Finset.card_singleton] at hle1
          omega
        have hdeg_le : ∀ v, G'.degree v ≤ G.degree v := fun v ↦ by
          rw [← ncard_neighborSet, ← ncard_neighborSet]
          exact Set.ncard_le_ncard fun w hw ↦ (deleteEdges_adj.mp hw).1
        have hG'_max : G'.maxDegree = G.maxDegree := by
          apply le_antisymm
          · exact maxDegree_le_of_forall_degree_le _ _ fun v ↦
              (hdeg_le v).trans (G.degree_le_maxDegree v)
          · by_contra hlt
            have hmit1 : IsMitigatingSet G (({e} : Finset (Sym2 V)) : Set (Sym2 V)) := by
              rw [isMitigatingSet_def, Finset.coe_singleton]
              refine ⟨Set.singleton_subset_iff.mpr heG, fun v ↦ ?_⟩
              have hv_le := G'.degree_le_maxDegree v
              rw [← ncard_neighborSet] at hv_le
              change (G'.neighborSet v).ncard + 1 ≤ G.maxDegree
              omega
            have hle1 := edgeStability_le_card_of_isMitigatingSet hmit1
            simp only [Finset.card_singleton] at hle1
            omega
        have hG'_core : core G' ⊆ core G := fun v hv ↦ by
          rw [mem_core] at hv ⊢
          exact le_antisymm (G.degree_le_maxDegree v) (hG'_max ▸ hv ▸ hdeg_le v)
        have hM_G' : G'.IsMatchingSet (M : Set (Sym2 V)) := by
          refine ⟨fun e' he' ↦ ?_, hM.2⟩
          induction e' using Sym2.ind with | _ a b =>
          exact deleteEdges_adj.mpr ⟨hM.1 he', fun hmem ↦
            heNotM ((Set.mem_singleton_iff.mp hmem) ▸ he')⟩
        have hmit_L₀' : IsMitigatingSet G' ((L₀.erase e : Finset (Sym2 V)) : Set (Sym2 V)) := by
          rw [isMitigatingSet_def]
          refine ⟨fun e' he' ↦ ?_, fun v ↦ ?_⟩
          · obtain ⟨hne_e, he'L₀⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp he')
            induction e' using Sym2.ind with | _ a b =>
            exact deleteEdges_adj.mpr ⟨hL₀.subset_edgeSet he'L₀, fun hmem ↦
              hne_e (Set.mem_singleton_iff.mp hmem)⟩
          · have hdel :
                (G'.deleteEdges ((L₀.erase e : Finset (Sym2 V)) : Set (Sym2 V))).neighborSet v =
                  (G.deleteEdges (L₀ : Set (Sym2 V))).neighborSet v := by
              ext w
              simp only [mem_neighborSet, deleteEdges_adj, G', Finset.mem_coe,
                Set.mem_singleton_iff, Finset.mem_erase, not_and]
              constructor
              · rintro ⟨⟨hadj, hne⟩, hnot⟩
                refine ⟨hadj, fun hw ↦ ?_⟩
                by_cases hwe : s(v, w) = e
                · exact hne hwe
                · exact hnot hwe hw
              · rintro ⟨hadj, hnot⟩
                exact ⟨⟨hadj, fun hwe ↦ hnot (hwe ▸ heL₀)⟩, fun _ hw ↦ hnot hw⟩
            rw [hdel, hG'_max]
            exact hL₀.ncard_neighborSet_add_one_le v
        have hG'_es_le : edgeStability G' ≤ edgeStability G - 1 := by
          have h1 := edgeStability_le_card_of_isMitigatingSet hmit_L₀'
          rwa [Finset.card_erase_of_mem heL₀, hL₀_card] at h1
        have hG'_es_eq : edgeStability G' = edgeStability G - 1 := by
          apply le_antisymm hG'_es_le
          obtain ⟨S', hS', _⟩ := exists_isMitigatingSet_card_eq_edgeStability hG'_ne
          have hle := edgeStability_le_card_of_isMitigatingSet
            (isMitigatingSet_insert_of_deleteEdges heG hG'_max hS')
          have hcard_le := Finset.card_insert_le e S'
          omega
        have hlt_k : edgeStability G' < k := by omega
        obtain ⟨L', hL'_mit, hL'_card, hL'_match⟩ :=
          ih (edgeStability G') hlt_k hG'_ne le_rfl ⟨M, hM_G', hG'_core.trans hM_sat⟩
        have hL'_matchG : G.IsMatchingSet (L' : Set (Sym2 V)) :=
          hL'_match.of_le (deleteEdges_le _)
        have hL'_cardG : L'.card = edgeStability G - 1 := hL'_card.trans hG'_es_eq
        have he_not_L' : e ∉ L' := by
          have hbad : e ∈ G'.edgeSet → False := fun heG' ↦ by
            induction e using Sym2.ind with | _ a b => exact (deleteEdges_adj.mp heG').2 rfl
          exact fun h ↦ hbad (hL'_match.1 h)
        have hcov_L'' : core G ⊆ edgeMatchingVerts (insert e L') := fun v hv ↦ by
          have hmit'' := isMitigatingSet_insert_of_deleteEdges heG hG'_max hL'_mit
          obtain ⟨e', he', hve'⟩ :=
            (isMitigatingSet_iff_exists_incidence hG hmit''.subset_edgeSet).mp hmit'' v hv
          exact mem_edgeMatchingVerts_iff.mpr ⟨e', Finset.mem_coe.mp he', hve'⟩
        induction e using Sym2.ind with | _ u v =>
        have hSingle : ∀ p q : V, s(u, v) = s(p, q) → p ∉ edgeMatchingVerts L' →
            q ∈ edgeMatchingVerts L' → ∃ L : Finset (Sym2 V),
              IsMitigatingSet G (L : Set (Sym2 V)) ∧ L.card = edgeStability G ∧
              G.IsMatchingSet (L : Set (Sym2 V)) := by
          intro p q hpq hpL' hqL'
          have hcov_p : core G ⊆ insert p (edgeMatchingVerts L') := by
            intro w hw
            obtain ⟨e', he', hwe'⟩ := mem_edgeMatchingVerts_iff.mp (hcov_L'' hw)
            rcases Finset.mem_insert.mp he' with rfl | he'L'
            · rw [hpq] at hwe'
              rcases Sym2.mem_iff.mp hwe' with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hqL'
            · exact Finset.mem_insert_of_mem (mem_edgeMatchingVerts_iff.mpr ⟨e', he'L', hwe'⟩)
          have hpCore : p ∈ core G := by
            by_contra hpnot
            have hmit_L' : IsMitigatingSet G (L' : Set (Sym2 V)) := by
              rw [isMitigatingSet_iff_exists_incidence hG hL'_matchG.1]
              intro w hw
              rcases Finset.mem_insert.mp (hcov_p hw) with rfl | hwL'
              · exact (hpnot hw).elim
              · obtain ⟨e', he', hwe'⟩ := mem_edgeMatchingVerts_iff.mp hwL'
                exact ⟨e', Finset.mem_coe.mpr he', hwe'⟩
            have hle := edgeStability_le_card_of_isMitigatingSet hmit_L'
            omega
          exact exists_min_matching_from_single_unmatched hG hM hM_sat (M \ L').card L' p
            hL'_matchG hL'_cardG hpCore hpL' hcov_p le_rfl
        by_cases huL' : u ∈ edgeMatchingVerts L' <;> by_cases hvL' : v ∈ edgeMatchingVerts L'
        · exfalso
          have hmit_L' : IsMitigatingSet G (L' : Set (Sym2 V)) := by
            rw [isMitigatingSet_iff_exists_incidence hG hL'_matchG.1]
            intro w hw
            obtain ⟨e', he', hwe'⟩ := mem_edgeMatchingVerts_iff.mp (hcov_L'' hw)
            rcases Finset.mem_insert.mp he' with rfl | he'L'
            · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
              · obtain ⟨e₁, he₁, hw₁⟩ := mem_edgeMatchingVerts_iff.mp huL'
                exact ⟨e₁, Finset.mem_coe.mpr he₁, hw₁⟩
              · obtain ⟨e₂, he₂, hw₂⟩ := mem_edgeMatchingVerts_iff.mp hvL'
                exact ⟨e₂, Finset.mem_coe.mpr he₂, hw₂⟩
            · exact ⟨e', Finset.mem_coe.mpr he'L', hwe'⟩
          have hle := edgeStability_le_card_of_isMitigatingSet hmit_L'
          omega
        · exact hSingle v u Sym2.eq_swap hvL' huL'
        · exact hSingle u v rfl huL' hvL'
        · let L_ins : Finset (Sym2 V) := insert s(u, v) L'
          have hL_ins_match : G.IsMatchingSet (L_ins : Set (Sym2 V)) :=
            isMatchingSet_insert_of_notMem hL'_matchG heG huL' hvL'
          have hL_ins_mit : IsMitigatingSet G (L_ins : Set (Sym2 V)) := by
            rw [isMitigatingSet_iff_exists_incidence hG hL_ins_match.1]
            intro w hw
            obtain ⟨e', he', hwe'⟩ := mem_edgeMatchingVerts_iff.mp (hcov_L'' hw)
            exact ⟨e', Finset.mem_coe.mpr he', hwe'⟩
          have hL_ins_card : L_ins.card = edgeStability G := by
            rw [Finset.card_insert_of_notMem he_not_L', hL'_cardG]
            omega
          exact ⟨L_ins, hL_ins_mit, hL_ins_card, hL_ins_match⟩

private lemma matching_saturating_core_setClosedNeighborSet_bound [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥)
    (hM : ∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts)
    {S : Set V} [Fintype (G.setClosedNeighborSet S)] (hS : S ⊆ (core G : Set V)) :
    (edgeStability (G.induce (G.setClosedNeighborSet S)) : ℝ) ≤
      (Fintype.card (G.setClosedNeighborSet S) : ℝ) / 2 := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · have hS_eq : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    subst hS_eq
    have hem : G.setClosedNeighborSet (∅ : Set V) = ∅ := G.setClosedNeighborSet_empty
    have hbot_es : edgeStability (G.induce (G.setClosedNeighborSet (∅ : Set V))) = 0 := by
      rw [edgeStability_def]
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le
        ⟨∅, isMitigatingSet_iff.mpr ⟨by simp, fun v ↦ False.elim (by simpa [hem] using v.2)⟩, rfl⟩)
    simp only [hbot_es, Nat.cast_zero]
    positivity
  obtain ⟨Msub, hMsub, hMsat⟩ := hM
  obtain ⟨M, hM_set, hM_sat⟩ := subgraph_matching_to_finset hMsub hMsat
  let H := G.induce (G.setClosedNeighborSet S)
  have hH_max : H.maxDegree = G.maxDegree :=
    maxDegree_induce_setClosedNeighborSet_of_subset_core hS hSne
  have hH_ne : H ≠ ⊥ := maxDegree_eq_zero_iff.not.mp (hH_max ▸ maxDegree_eq_zero_iff.not.mpr hG)
  let M_H : Finset (Sym2 (G.setClosedNeighborSet S)) :=
    H.edgeFinset.filter fun e ↦ e.map Subtype.val ∈ M
  have hM_H_set : H.IsMatchingSet (M_H : Set (Sym2 (G.setClosedNeighborSet S))) := by
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · exact mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
    · have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      have hne' : e₁.map Subtype.val ≠ e₂.map Subtype.val := fun h ↦
        hne (Sym2.map.injective Subtype.val_injective h)
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      exact Set.disjoint_left.mp (hM_set.2 h1.2 h2.2 hne')
        (Sym2.mem_map.mpr ⟨z, hz₁, rfl⟩) (Sym2.mem_map.mpr ⟨z, hz₂, rfl⟩)
  have hM_H_mit : IsMitigatingSet H (M_H : Set (Sym2 (G.setClosedNeighborSet S))) := by
    rw [isMitigatingSet_iff_exists_incidence hH_ne hM_H_set.1]
    intro z hz
    have hdeg_le : H.degree z ≤ G.degree z.1 := by
      rw [← ncard_neighborSet, ← ncard_neighborSet,
        ← Set.ncard_image_of_injective (H.neighborSet z) Subtype.val_injective]
      exact Set.ncard_le_ncard fun w ⟨x, hx, hxw⟩ ↦ hxw ▸ hx
    have hdeg_z : G.degree z.1 = G.maxDegree :=
      le_antisymm (G.degree_le_maxDegree z.1) ((hH_max ▸ mem_core.mp hz) ▸ hdeg_le)
    have hz_core : z.1 ∈ core G := mem_core.mpr hdeg_z
    obtain ⟨e, heM, hze⟩ := mem_edgeMatchingVerts_iff.mp (Finset.mem_coe.mp (hM_sat hz_core))
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hze
    have hadj_zw : G.Adj z.1 w := hM_set.1 heM
    have himg_eq : Subtype.val '' H.neighborSet z = G.neighborSet z.1 := by
      refine Set.eq_of_subset_of_ncard_le (fun u ⟨x, hx, hxu⟩ ↦ hxu ▸ hx) ?_
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, ncard_neighborSet,
        ncard_neighborSet, mem_core.mp hz, hH_max, hdeg_z]
    have hw_img : w ∈ Subtype.val '' H.neighborSet z :=
      himg_eq.symm ▸ (show w ∈ G.neighborSet z.1 from hadj_zw)
    obtain ⟨w', hw'adj, hw'val⟩ := hw_img
    have hw'eq : w'.1 = w := hw'val
    refine ⟨s(z, w'), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hw'adj, ?_⟩),
      Sym2.mem_mk_left _ _⟩
    change s(z.1, w'.1) ∈ M
    rwa [hw'eq]
  have h1 : edgeStability H ≤ M_H.card := edgeStability_le_card_of_isMitigatingSet hM_H_mit
  have h2 : 2 * M_H.card ≤ Fintype.card (G.setClosedNeighborSet S) := hM_H_set.two_mul_card_le_card
  have h3 : (2 : ℝ) * edgeStability H ≤ Fintype.card (G.setClosedNeighborSet S) := by
    exact_mod_cast (by omega : 2 * edgeStability H ≤ Fintype.card (G.setClosedNeighborSet S))
  linarith

private lemma saturating_core_of_forall_setClosedNeighborSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥)
    (hclosed : ∀ (S : Set V) [Fintype (G.setClosedNeighborSet S)], S ⊆ (core G : Set V) →
      (edgeStability (G.induce (G.setClosedNeighborSet S)) : ℝ) ≤
        (Fintype.card (G.setClosedNeighborSet S) : ℝ) / 2) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts := by
  classical
  by_contra hno
  have hnot_tutte : ¬ ∀ S : Set V, G.relOddComponents (core G : Set V) S ≤ S.ncard := fun hle ↦
    hno (exists_isMatching_saturating_of_relOddComponents_le hle)
  push Not at hnot_tutte
  obtain ⟨Sset, hSlt⟩ := hnot_tutte
  let S : Finset V := Sset.toFinset
  have hS_ncard : Sset.ncard = S.card := Set.ncard_eq_toFinset_card' Sset
  let G_S := ((⊤ : G.Subgraph).deleteVerts Sset).coe
  let relSet : Set G_S.ConnectedComponent :=
    G_S.oddComponents ∩ {K | ∀ w ∈ K.supp, w.1 ∈ (core G : Set V)}
  let ℱ : Finset G_S.ConnectedComponent := relSet.toFinset
  have hℱ_card : S.card + 1 ≤ ℱ.card := by
    rw [← Set.ncard_eq_toFinset_card' relSet, ← hS_ncard, ← relOddComponents_def]
    exact hSlt
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  let compVerts : G_S.ConnectedComponent → Finset V := fun K ↦ K.supp.toFinset.image Subtype.val
  let C : Finset V := ℱ.biUnion compVerts
  have hC_sub_core : (C : Set V) ⊆ (core G : Set V) := fun v hv ↦ by
    obtain ⟨K, hKℱ, hvK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    obtain ⟨w, hwK, rfl⟩ := Finset.mem_image.mp hvK
    exact (Set.mem_toFinset.mp hKℱ).2 w (Set.mem_toFinset.mp hwK)
  have hC_ne : C.Nonempty := by
    obtain ⟨K, hKℱ⟩ := hℱ_ne
    obtain ⟨w, hwK⟩ := K.nonempty_supp
    exact ⟨w.1, Finset.mem_biUnion.mpr
      ⟨K, hKℱ, Finset.mem_image.mpr ⟨w, Set.mem_toFinset.mpr hwK, rfl⟩⟩⟩
  have hnbhd_sub : ∀ u : V, u ∈ G.setClosedNeighborSet (C : Set V) → u ∈ C ∪ S := by
    intro u hu
    rw [G.mem_setClosedNeighborSet] at hu
    rcases hu with huC | ⟨v, hvC, hvu⟩
    · exact Finset.mem_union_left S huC
    · by_cases huS : u ∈ S
      · exact Finset.mem_union_right C huS
      · refine Finset.mem_union_left S ?_
        have huSset : u ∉ Sset := fun h ↦ huS (Set.mem_toFinset.mpr h)
        obtain ⟨K, hKℱ, hvK⟩ := Finset.mem_biUnion.mp hvC
        obtain ⟨w, hwK, rfl⟩ := Finset.mem_image.mp hvK
        let u' : ((⊤ : G.Subgraph).deleteVerts Sset).verts := ⟨u, trivial, huSset⟩
        have hadj_GS : G_S.Adj w u' :=
          Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr ⟨trivial, w.2.2, trivial, huSset,
            Subgraph.top_adj.mpr hvu⟩)
        have hu'K : u' ∈ K.supp := (K.mem_supp_congr_adj hadj_GS).mp (Set.mem_toFinset.mp hwK)
        exact Finset.mem_biUnion.mpr ⟨K, hKℱ,
          Finset.mem_image.mpr ⟨u', Set.mem_toFinset.mpr hu'K, rfl⟩⟩
  have hnbhd_card : Fintype.card (G.setClosedNeighborSet (C : Set V)) ≤ C.card + S.card := by
    have hsub : (G.setClosedNeighborSet (C : Set V)).toFinset ⊆ C ∪ S := fun u hu ↦
      hnbhd_sub u (Set.mem_toFinset.mp hu)
    calc Fintype.card (G.setClosedNeighborSet (C : Set V))
        = (G.setClosedNeighborSet (C : Set V)).toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (C ∪ S).card := Finset.card_le_card hsub
      _ ≤ C.card + S.card := Finset.card_union_le C S
  let H := G.induce (G.setClosedNeighborSet (C : Set V))
  have hH_max : H.maxDegree = G.maxDegree :=
    maxDegree_induce_setClosedNeighborSet_of_subset_core
      hC_sub_core (Finset.coe_nonempty.mpr hC_ne)
  have hH_ne : H ≠ ⊥ := maxDegree_eq_zero_iff.not.mp (hH_max ▸ maxDegree_eq_zero_iff.not.mpr hG)
  obtain ⟨L, hL_mit, hL_card⟩ := exists_isMitigatingSet_card_eq_edgeStability hH_ne
  let V_K : G_S.ConnectedComponent → Finset (G.setClosedNeighborSet (C : Set V)) :=
    fun K ↦ Finset.univ.filter fun z ↦ z.1 ∈ compVerts K
  let L_K : G_S.ConnectedComponent →
      Finset (Sym2 (G.setClosedNeighborSet (C : Set V))) :=
    fun K ↦ L.filter fun e ↦ ∃ z ∈ V_K K, z ∈ e
  have hcomp_disj : (ℱ : Set G_S.ConnectedComponent).PairwiseDisjoint compVerts := by
    intro K₁ _ K₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨w₂, hw₂, hw₁₂⟩ := Finset.mem_image.mp hv₂
    exact hne (ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp hw₁)
      (Subtype.ext hw₁₂.symm ▸ Set.mem_toFinset.mp hw₂))
  have hVK_card : ∀ K ∈ ℱ, (V_K K).card = K.supp.ncard := fun K hKℱ ↦ by
    have hmap : (V_K K).image Subtype.val = compVerts K := by
      ext v
      simp only [Finset.mem_image, V_K, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists]
      refine ⟨fun ⟨u, _, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨v, ?_, hv, rfl⟩⟩
      exact (G.mem_setClosedNeighborSet _ _).mpr
        (Or.inl (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨K, hKℱ, hv⟩)))
    rw [← Finset.card_image_of_injective (V_K K) Subtype.val_injective, hmap,
      Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
  have hLK_disj : (ℱ : Set G_S.ConnectedComponent).PairwiseDisjoint L_K := by
    intro K₁ _ K₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨heL, z₁, hz₁, hz₁e⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, z₂, hz₂, hz₂e⟩ := Finset.mem_filter.mp he₂
    have hdisj_VK : Disjoint (compVerts K₁) (compVerts K₂) := hcomp_disj ‹_› ‹_› hne
    have hz₁_mem : z₁.1 ∈ compVerts K₁ := (Finset.mem_filter.mp hz₁).2
    have hz₂_mem : z₂.1 ∈ compVerts K₂ := (Finset.mem_filter.mp hz₂).2
    have hne_z : z₁ ≠ z₂ := fun h ↦
      Finset.disjoint_left.mp hdisj_VK hz₁_mem ((congrArg Subtype.val h) ▸ hz₂_mem)
    have he_eq : e = s(z₁, z₂) := (Sym2.mem_and_mem_iff hne_z).mp ⟨hz₁e, hz₂e⟩
    have hadj_H : H.Adj z₁ z₂ := by
      have heH : e ∈ H.edgeSet := hL_mit.subset_edgeSet (Finset.mem_coe.mpr heL)
      rwa [he_eq] at heH
    obtain ⟨w₁, hw₁, hw₁_eq⟩ := Finset.mem_image.mp hz₁_mem
    obtain ⟨w₂, hw₂, hw₂_eq⟩ := Finset.mem_image.mp hz₂_mem
    have hadj_GS : G_S.Adj w₁ w₂ := Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
      ⟨trivial, w₁.2.2, trivial, w₂.2.2, Subgraph.top_adj.mpr (hw₁_eq ▸ hw₂_eq ▸ hadj_H)⟩)
    exact hne (ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp hw₁)
      ((K₂.mem_supp_congr_adj hadj_GS).mpr (Set.mem_toFinset.mp hw₂)))
  have hLK_cover : ∀ K ∈ ℱ, (V_K K).card + 1 ≤ 2 * (L_K K).card := fun K hKℱ ↦ by
    have hcov_VK : V_K K ⊆ (L_K K).biUnion Sym2.toFinset := by
      intro z hz
      have hzC : z.1 ∈ (C : Set V) := Finset.mem_biUnion.mpr ⟨K, hKℱ, (Finset.mem_filter.mp hz).2⟩
      have hz_deg : H.degree z = G.degree z.1 := degree_induce_setClosedNeighborSet_of_mem hzC
      have hz_core_H : z ∈ core H :=
        mem_core.mpr (by rw [hz_deg, mem_core.mp (hC_sub_core hzC), hH_max])
      obtain ⟨e, heL, hze⟩ := (isMitigatingSet_iff_exists_incidence hH_ne
        hL_mit.subset_edgeSet).mp hL_mit z hz_core_H
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp heL, z, hz, hze⟩,
        Sym2.mem_toFinset.mpr hze⟩
    have hcard_le : (V_K K).card ≤ 2 * (L_K K).card := by
      calc (V_K K).card
          ≤ ((L_K K).biUnion Sym2.toFinset).card := Finset.card_le_card hcov_VK
        _ ≤ ∑ e ∈ L_K K, e.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ L_K K, 2 := Finset.sum_le_sum fun e _ ↦ by
            rw [Sym2.card_toFinset]; split_ifs <;> decide
        _ = 2 * (L_K K).card := by simp [mul_comm]
    have hK_odd : Odd (V_K K).card := (hVK_card K hKℱ).symm ▸ (Set.mem_toFinset.mp hKℱ).1
    obtain ⟨m, hm⟩ := hK_odd
    omega
  have hsum_V : ∑ K ∈ ℱ, (V_K K).card = C.card := by
    have hV_eq : ∀ K ∈ ℱ, (V_K K).card = (compVerts K).card := fun K hKℱ ↦ by
      dsimp only [compVerts]
      rw [hVK_card K hKℱ, Finset.card_image_of_injective _ Subtype.val_injective,
        ← Set.ncard_eq_toFinset_card']
    rw [Finset.sum_congr rfl hV_eq,
      ← Finset.card_biUnion fun K₁ h1 K₂ h2 hne ↦ hcomp_disj h1 h2 hne]
  have hsum_L : ∑ K ∈ ℱ, (L_K K).card ≤ L.card := by
    rw [← Finset.card_biUnion hLK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun K _ ↦ Finset.filter_subset _ L)
  have hsum_ineq : ∑ K ∈ ℱ, ((V_K K).card + 1) ≤ ∑ K ∈ ℱ, (2 * (L_K K).card) :=
    Finset.sum_le_sum hLK_cover
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
    hsum_V] at hsum_ineq
  have h2L : C.card + ℱ.card ≤ 2 * edgeStability H := by omega
  have hbad := hclosed (C : Set V) hC_sub_core
  have hbad' : (2 : ℝ) * edgeStability H ≤ Fintype.card (G.setClosedNeighborSet (C : Set V)) := by
    linarith
  have hbad_nat : 2 * edgeStability H ≤ Fintype.card (G.setClosedNeighborSet (C : Set V)) := by
    exact_mod_cast hbad'
  omega

/-- For any finite simple graph `G ≠ ⊥`, `G` has a matching saturating `core G` if and only if
`G` has a minimum mitigating set that is a matching. -/
theorem exists_isMatching_saturating_core_iff_exists_isMatchingSet_edgeStability [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    (∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts) ↔
      ∃ S : Finset (Sym2 V),
        IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = edgeStability G ∧
        G.IsMatchingSet (S : Set (Sym2 V)) := by
  classical
  constructor
  · rintro ⟨M, hM, hMsat⟩
    obtain ⟨Mfin, hMfin_set, hMfin_sat⟩ := subgraph_matching_to_finset hM hMsat
    exact exists_min_matching_aux (edgeStability G) hG le_rfl
      ⟨Mfin, hMfin_set, fun v hv ↦ Finset.mem_coe.mp (hMfin_sat hv)⟩
  · rintro ⟨S, hS_mit, _, hS_match⟩
    obtain ⟨M, hM, hMedge⟩ := hS_match.exists_subgraph_isMatching
    refine ⟨M, hM, fun v hv ↦ ?_⟩
    obtain ⟨e, heS, hve⟩ := (isMitigatingSet_iff_exists_incidence hG hS_mit.subset_edgeSet).mp
      hS_mit v hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hadj : M.Adj v w := by
      change s(v, w) ∈ M.edgeSet
      rw [hMedge]
      exact heS
    exact M.edge_vert hadj

/-- For any finite simple graph `G ≠ ⊥`, `G` has a matching saturating `core G` if and only if
every `S ⊆ core G` satisfies
`edgeStability (G.induce (G.setClosedNeighborSet S)) ≤ |G.setClosedNeighborSet S| / 2`. -/
theorem exists_isMatching_saturating_core_iff_forall_setClosedNeighborSet [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    (∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts) ↔
      ∀ (S : Set V) [Fintype (G.setClosedNeighborSet S)], S ⊆ (core G : Set V) →
        (edgeStability (G.induce (G.setClosedNeighborSet S)) : ℝ) ≤
          (Fintype.card (G.setClosedNeighborSet S) : ℝ) / 2 :=
  ⟨fun hM _ _ hS ↦ matching_saturating_core_setClosedNeighborSet_bound hG hM hS,
   fun hclosed ↦ saturating_core_of_forall_setClosedNeighborSet hG hclosed⟩

/-- Three-way equivalence (`List.TFAE`) for a finite simple graph `G ≠ ⊥` between:
(1) `G` admits a matching saturating `core G`;
(2) `G` admits a minimum mitigating set that is a matching;
(3) `edgeStability (G.induce (G.setClosedNeighborSet S)) ≤ |G.setClosedNeighborSet S| / 2` for
every `S ⊆ core G`. -/
theorem saturating_core_min_mitigating_tfae [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    List.TFAE [
      ∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts,
      ∃ S : Finset (Sym2 V),
        IsMitigatingSet G (S : Set (Sym2 V)) ∧ S.card = edgeStability G ∧
        G.IsMatchingSet (S : Set (Sym2 V)),
      ∀ (S : Set V) [Fintype (G.setClosedNeighborSet S)], S ⊆ (core G : Set V) →
        (edgeStability (G.induce (G.setClosedNeighborSet S)) : ℝ) ≤
          (Fintype.card (G.setClosedNeighborSet S) : ℝ) / 2
    ] := by
  tfae_have 1 ↔ 2 :=
    exists_isMatching_saturating_core_iff_exists_isMatchingSet_edgeStability hG
  tfae_have 1 ↔ 3 :=
    exists_isMatching_saturating_core_iff_forall_setClosedNeighborSet hG
  tfae_finish

/-- Concrete positive witness on `C₄` (`cycleGraph 4`): all three equivalent conditions hold. -/
theorem saturating_core_min_mitigating_cycleGraph_four :
    (∃ M : (cycleGraph 4).Subgraph, M.IsMatching ∧
      (core (cycleGraph 4) : Set (Fin 4)) ⊆ M.verts) ∧
    (∃ S : Finset (Sym2 (Fin 4)),
      IsMitigatingSet (cycleGraph 4) (S : Set (Sym2 (Fin 4))) ∧
      S.card = edgeStability (cycleGraph 4) ∧
      (cycleGraph 4).IsMatchingSet (S : Set (Sym2 (Fin 4)))) ∧
    (∀ (S : Set (Fin 4)) [Fintype ((cycleGraph 4).setClosedNeighborSet S)],
      S ⊆ (core (cycleGraph 4) : Set (Fin 4)) →
      (edgeStability ((cycleGraph 4).induce ((cycleGraph 4).setClosedNeighborSet S)) : ℝ) ≤
        (Fintype.card ((cycleGraph 4).setClosedNeighborSet S) : ℝ) / 2) := by
  have hne : cycleGraph 4 ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  let M : (cycleGraph 4).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      adj_sub := by
        intro u v huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩ }
  have hM : M.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    fin_cases v
    · exact ⟨1, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
    · exact ⟨0, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
    · exact ⟨3, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
    · exact ⟨2, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
  have h1 : ∃ M' : (cycleGraph 4).Subgraph, M'.IsMatching ∧
      (core (cycleGraph 4) : Set (Fin 4)) ⊆ M'.verts :=
    ⟨M, hM.1, fun _ _ ↦ hM.2 _⟩
  have htfae := saturating_core_min_mitigating_tfae (G := cycleGraph 4) hne
  exact ⟨h1, (htfae.out 1 2).mp h1, (htfae.out 1 3).mp h1⟩

/-- Concrete negative witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): none of the three equivalent
conditions holds. -/
theorem not_exists_isMatching_saturating_core_top_fin_three :
    ¬ (∃ M : (⊤ : SimpleGraph (Fin 3)).Subgraph, M.IsMatching ∧
      (core (⊤ : SimpleGraph (Fin 3)) : Set (Fin 3)) ⊆ M.verts) ∧
    ¬ (∃ S : Finset (Sym2 (Fin 3)),
      IsMitigatingSet (⊤ : SimpleGraph (Fin 3)) (S : Set (Sym2 (Fin 3))) ∧
      S.card = edgeStability (⊤ : SimpleGraph (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 3)).IsMatchingSet (S : Set (Sym2 (Fin 3)))) ∧
    ¬ (∀ (S : Set (Fin 3)) [Fintype ((⊤ : SimpleGraph (Fin 3)).setClosedNeighborSet S)],
      S ⊆ (core (⊤ : SimpleGraph (Fin 3)) : Set (Fin 3)) →
      (edgeStability ((⊤ : SimpleGraph (Fin 3)).induce
        ((⊤ : SimpleGraph (Fin 3)).setClosedNeighborSet S)) : ℝ) ≤
        (Fintype.card ((⊤ : SimpleGraph (Fin 3)).setClosedNeighborSet S) : ℝ) / 2) := by
  have hne : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hnot1 : ¬ ∃ M : (⊤ : SimpleGraph (Fin 3)).Subgraph, M.IsMatching ∧
      (core (⊤ : SimpleGraph (Fin 3)) : Set (Fin 3)) ⊆ M.verts := by
    rintro ⟨M, hM, hsat⟩
    have hcore : core (⊤ : SimpleGraph (Fin 3)) = Finset.univ :=
      core_eq_univ_of_isRegularOfDegree
        (IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree _)
    obtain ⟨Mfin, hMfin_set, hMfin_sat⟩ := subgraph_matching_to_finset hM hsat
    have huniv : edgeMatchingVerts Mfin = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦
      Finset.mem_coe.mp (hMfin_sat (by rw [hcore]; exact Finset.mem_coe.mpr (Finset.mem_univ v)))
    have hcard := hMfin_set.card_edgeMatchingVerts
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have htfae := saturating_core_min_mitigating_tfae (G := (⊤ : SimpleGraph (Fin 3))) hne
  exact ⟨hnot1, (htfae.out 1 2).not.mp hnot1, (htfae.out 1 3).not.mp hnot1⟩

end MinimumMitigatingMatching

end Papers.arxiv_2403_05254
