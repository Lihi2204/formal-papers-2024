module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.ForestDecomposition
public import Papers.arxiv_2404_07881.AsymptoticJointMoments

/-!
# Iterated Double-Edge Reduction for Order-1 Scalar Diagrams

Formalizes the iterated hanging-double-edge and isolated-double-edge reduction for order-1 scalar
diagrams (`app-scalars.tex`, `results-statement.tex:191-193`):

- `ScalarDiagram.exists_hanging_or_isolated_of_orderOne`: every order-1 scalar diagram that is not
  a forest with zero isolated components contains either a hanging double edge or an isolated
  double-edge component.
- `ScalarDiagram.removeHangingDoubleEdge_numComponents` /
  `ScalarDiagram.removeHangingDoubleEdge_numIsolatedComponents`: hanging-double-edge removal
  preserves both $c$ and $c_I$.
- `ScalarDiagram.removeIsolatedDoubleEdge_numComponents` /
  `ScalarDiagram.removeIsolatedDoubleEdge_numIsolatedComponents` /
  `ScalarDiagram.removeIsolatedDoubleEdge_combExponent`: isolated-double-edge removal decrements
  $c$ and $c_I$ by $1$ each and $\text{combExponent}$ by $2$.
- `ScalarDiagram.eqInf_forest_of_orderOne`: every order-1 scalar diagram scaled by
  $n^{-(c + c_I)/2}$ is $\simeq_\infty$-equivalent to $n^{-c'/2} Z_\rho$ for a forest $\rho$ with
  $c' = c - c_I$ tree components.
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators

namespace ScalarDiagram

private lemma compOf_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {E : Multiset (Sym2 V)} {S : Finset V} (hS : S ∈ componentsFinset E) : S.Nonempty := by
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
  exact ⟨w, mem_compOf_self E w⟩

private lemma count_map_eq_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (s : Multiset α) (hf : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y)
    (a : α) (ha : a ∈ s) : (s.map f).count (f a) = s.count a := by
  rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
  congr 1
  exact Multiset.filter_congr fun x hx ↦
    ⟨fun hEq ↦ hf a ha x hx hEq, fun hEq ↦ by subst hEq; rfl⟩

private lemma card_ne_one {m : ℕ} (w : Fin m) :
    Fintype.card { v : Fin m // v ≠ w } = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private noncomputable def delOneEquiv {m : ℕ} (w : Fin m) :
    { v : Fin m // v ≠ w } ≃ Fin (m - 1) :=
  Fintype.equivFinOfCardEq (card_ne_one w)

private lemma card_ne_two {m : ℕ} {u w : Fin m} (huw : u ≠ w) :
    Fintype.card { v : Fin m // v ≠ u ∧ v ≠ w } = m - 2 := by
  classical
  have h1 : Fintype.card { v : Fin m // v ≠ u ∧ v ≠ w } =
      (Finset.univ \ {u, w} : Finset (Fin m)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp [Finset.mem_insert, Finset.mem_singleton, v.2.1, v.2.2]⟩⟩
        invFun := fun v ↦ ⟨v.1, by
          have hv := (Finset.mem_sdiff.mp v.2).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          exact hv⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
    Finset.card_pair huw]

private noncomputable def delTwoEquiv {m : ℕ} {u w : Fin m} (huw : u ≠ w) :
    { v : Fin m // v ≠ u ∧ v ≠ w } ≃ Fin (m - 2) :=
  Fintype.equivFinOfCardEq (card_ne_two huw)

/-! ### Section 1: Existence of a Hanging or Isolated Double Edge in Scalar Diagrams -/

/-- Every order-1 scalar diagram that is not already a forest with zero isolated components has
either a hanging double edge or a 2-vertex isolated double-edge component. -/
theorem exists_hanging_or_isolated_of_orderOne {α : ScalarDiagram}
    (hord : α.IsOrderOneConditions)
    (hnot : ¬ (α.IsForest ∧ α.numIsolatedComponents = 0)) :
    (∃ u w, α.HasHangingDoubleEdge u w) ∨ (∃ u w, α.IsIsolatedDoubleEdge u w) := by
  classical
  obtain ⟨hmult2, hacyc, hmult1, hE2_zero, hnodiag⟩ := hord
  have hE_eq : α.allEdges = α.edges1 := by simp [allEdges_eq, hE2_zero]
  have hex_dbl : ∃ e ∈ α.edges1, α.edges1.count e = 2 := by
    by_contra hall
    push Not at hall
    apply hnot
    have hnd : α.edges1.Nodup := Multiset.nodup_iff_count_le_one.mpr fun e ↦ by
      by_cases he : e ∈ α.edges1
      · have hle := hmult2 e (by rw [hE_eq]; exact he)
        rw [hE_eq] at hle
        have hne2 := hall e he
        omega
      · rw [Multiset.count_eq_zero.mpr he]; omega
    have hfor : α.IsForest :=
      ⟨⟨hE2_zero, hnd, fun e he ↦ hnodiag e (by rw [hE_eq]; exact he)⟩, hacyc⟩
    have hiso0 : α.numIsolatedComponents = 0 := by
      simp only [numIsolatedComponents_eq]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hsub
      obtain ⟨v, hvS⟩ := compOf_nonempty hS
      obtain ⟨e, he, hve⟩ := α.no_isolated v
      have hvI := hsub hvS
      rcases (Finset.mem_filter.mp hvI).2 e he hve with hd | hge
      · exact hnodiag e he hd
      · change e ∈ α.allEdges at he
        rw [hE_eq] at he hge
        have hle := Multiset.nodup_iff_count_le_one.mp hnd e
        omega
    exact ⟨hfor, hiso0⟩
  obtain ⟨e₀, he₀, hcnt₀⟩ := hex_dbl
  induction e₀ using Sym2.ind with | _ a b =>
  have hab : a ≠ b := by
    have hnd := hnodiag s(a, b) (by rw [hE_eq]; exact he₀)
    simpa [Sym2.mk_isDiag_iff] using hnd
  have hadj_ab : α.underlyingGraph.Adj a b := ⟨hab, by rw [hE_eq]; exact he₀⟩
  let S : Finset (Fin α.numVerts) := compOf α.allEdges a
  have haS : a ∈ S := mem_compOf_self α.allEdges a
  have hbS : b ∈ S := mem_compOf_iff.mpr hadj_ab.reachable
  have hS_reach : ∀ x ∈ S, ∀ y ∈ S, α.underlyingGraph.Reachable x y := fun x hx y hy ↦
    (mem_compOf_iff.mp hx).symm.trans (mem_compOf_iff.mp hy)
  have hS_adj_mem : ∀ x ∈ S, ∀ y, α.underlyingGraph.Adj x y → y ∈ S := fun x hx y hxy ↦
    mem_compOf_iff.mpr ((mem_compOf_iff.mp hx).trans hxy.reachable)
  have hhead : ∀ {x y : Fin α.numVerts} (q : α.underlyingGraph.Walk x y),
      q.support.head? = some x := fun q ↦ by cases q <;> rfl
  by_cases hS_iso : S ⊆ α.isolatedSet
  · -- Case A: `S` is an isolated component (every edge in `S` has multiplicity 2).
    let dist (v : Fin α.numVerts) : ℕ :=
      if hv : v ∈ S then graphDist a v (hS_reach a haS v hv) else 0
    have hdist_mem : ∀ (v : Fin α.numVerts) (hv : v ∈ S),
        dist v = graphDist a v (hS_reach a haS v hv) := fun v hv ↦ by
      dsimp only [dist]; simp only [hv, ↓reduceDIte]
    have hS_ne : S.Nonempty := ⟨a, haS⟩
    obtain ⟨w, hwS, hw_max⟩ := Finset.exists_max_image S dist hS_ne
    have hwa : w ≠ a := by
      intro hEq; subst w
      have hda : dist a = 0 := by
        rw [hdist_mem a haS]; exact (graphDist_eq_zero_iff (hS_reach a haS a haS)).mpr rfl
      have hdb_pos : 0 < dist b := by
        rw [hdist_mem b hbS]
        by_contra h0
        have h0' : graphDist a b (hS_reach a haS b hbS) = 0 := by omega
        exact hab ((graphDist_eq_zero_iff (hS_reach a haS b hbS)).mp h0')
      have hle := hw_max b hbS
      omega
    obtain ⟨pw, hpw_len⟩ := graphDist_spec a w (hS_reach a haS w hwS)
    cases hrev : pw.reverse with
    | nil => exact False.elim (hwa rfl)
    | @cons _ u _ hadj_wu q =>
      have huw : u ≠ w := hadj_wu.1.symm
      have hw_leaf : ∀ z, α.underlyingGraph.Adj w z → z = u := by
        intro z hadj_wz
        by_contra hzu
        have hzS : z ∈ S := hS_adj_mem w hwS z hadj_wz
        have hpw_path : pw.IsPath := isPath_of_shortest_walk (hS_reach a haS w hwS) pw hpw_len
        have hz_notin : z ∉ pw.support := by
          intro hmem
          let sub := pw.dropUntil z hmem
          have hsub_path : sub.IsPath := hpw_path.dropUntil hmem
          let p_edge : α.underlyingGraph.Path z w :=
            ⟨SimpleGraph.Walk.cons hadj_wz.symm SimpleGraph.Walk.nil,
              SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj_wz.1.symm])⟩
          have heq_sub : (⟨sub, hsub_path⟩ : α.underlyingGraph.Path z w) = p_edge :=
            (hacyc.subsingleton_path z w).elim _ _
          have hrev_eq : pw.reverse = sub.reverse.append (pw.takeUntil z hmem).reverse := by
            rw [← SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.take_spec]
          have hsub_rev : sub.reverse = SimpleGraph.Walk.cons hadj_wz SimpleGraph.Walk.nil := by
            have h1 : sub = p_edge.1 := congrArg Subtype.val heq_sub
            rw [h1]; rfl
          rw [hsub_rev, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append, hrev] at hrev_eq
          have hsup_eq := congrArg (fun l ↦ l.tail.head?)
            (congrArg SimpleGraph.Walk.support hrev_eq)
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, hhead,
            Option.some.injEq] at hsup_eq
          exact hzu hsup_eq.symm
        have hcat_path : (pw.concat hadj_wz).IsPath :=
          SimpleGraph.Walk.IsPath.concat hpw_path hz_notin hadj_wz
        have hdz : dist z = dist w + 1 := by
          rw [hdist_mem z hzS, hdist_mem w hwS]
          obtain ⟨pz_min, hpz_min⟩ := graphDist_spec a z (hS_reach a haS z hzS)
          have hpz_path : pz_min.IsPath :=
            isPath_of_shortest_walk (hS_reach a haS z hzS) pz_min hpz_min
          have heq_p : (⟨pz_min, hpz_path⟩ : α.underlyingGraph.Path a z) =
              ⟨pw.concat hadj_wz, hcat_path⟩ := (hacyc.subsingleton_path a z).elim _ _
          have hlen := congrArg (fun p : α.underlyingGraph.Path a z ↦ p.1.length) heq_p
          rw [← hpz_min, hlen, SimpleGraph.Walk.length_concat, hpw_len]
        have hle_max := hw_max z hzS
        omega
      have hwI : w ∈ α.isolatedSet := hS_iso hwS
      have hcnt_uw : α.edges1.count s(u, w) = 2 := by
        have hmemE : s(u, w) ∈ α.allEdges := hadj_wu.symm.2
        have hle := hmult2 s(u, w) hmemE
        rcases (Finset.mem_filter.mp hwI).2 s(u, w) hmemE (Sym2.mem_mk_right u w) with hd | hc
        · exact False.elim (huw (Sym2.mk_isDiag_iff.mp hd))
        · rw [hE_eq] at hle hc; omega
      have hw_only : ∀ e ∈ α.edges1, w ∈ e → e = s(u, w) := by
        intro e he1 hwe
        have heA : e ∈ α.allEdges := by rw [hE_eq]; exact he1
        have hnd := hnodiag e heA
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · rw [hw_leaf y ⟨hxy, heA⟩, Sym2.eq_swap]
        · rw [hw_leaf x ⟨hxy.symm, by rwa [Sym2.eq_swap]⟩]
      have hno_e2 : ∀ e ∈ α.edges2, w ∉ e := fun e he2 ↦ by
        rw [hE2_zero] at he2; exact False.elim (Multiset.notMem_zero e he2)
      by_cases hother : ∃ e ∈ α.allEdges, u ∈ e ∧ e ≠ s(u, w)
      · exact Or.inl ⟨u, w, huw, hcnt_uw, hw_only, hno_e2, hother⟩
      · refine Or.inr ⟨u, w, huw, hcnt_uw, ?_, fun e he2 ↦ ?_⟩
        · intro e he1 hmem
          rcases hmem with hu | hw
          · by_contra hne
            exact hother ⟨e, by rw [hE_eq]; exact he1, hu, hne⟩
          · exact hw_only e he1 hw
        · rw [hE2_zero] at he2; exact False.elim (Multiset.notMem_zero e he2)
  · -- Case B: `S` contains a non-isolated vertex `r`.
    have hex_r : ∃ r ∈ S, r ∉ α.isolatedSet := by
      by_contra hall; push Not at hall; exact hS_iso hall
    obtain ⟨r, hrS, hr_notI⟩ := hex_r
    have hnotI_adj : ∀ v, v ∉ α.isolatedSet → ∃ z, α.multOneGraph.Adj v z := by
      intro v hvI
      simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
      push Not at hvI
      obtain ⟨e, he, hve, hnd, hlt2⟩ := hvI
      have hpos : 0 < α.allEdges.count e := Multiset.count_pos.mpr he
      have hcnt1 : α.allEdges.count e = 1 := by omega
      induction e using Sym2.ind with | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, hxy, hcnt1⟩
      · exact ⟨x, hxy.symm, by rwa [Sym2.eq_swap]⟩
    obtain ⟨zr, hzr_adj⟩ := hnotI_adj r hr_notI
    have hnotI_path_mult1 : ∀ v ∈ S, v ∉ α.isolatedSet →
        ∃ p : α.underlyingGraph.Path r v, ∀ e ∈ p.1.edges, α.edges1.count e = 1 := by
      intro v hvS hvI
      obtain ⟨zv, hzv_adj⟩ := hnotI_adj v hvI
      have hM1_reach : α.multOneGraph.Reachable r v :=
        hmult1 r zr v zv (hS_reach r hrS v hvS) hzr_adj hzv_adj
      let pM1 : (multOneGraphOfEdges α.allEdges).Path r v := hM1_reach.some.toPath
      let pG : α.underlyingGraph.Walk r v :=
        pM1.1.map (SimpleGraph.Hom.ofLE (multOneGraphOfEdges_le α.allEdges))
      have hpG_path : pG.IsPath := pM1.2.map Function.injective_id
      refine ⟨⟨pG, hpG_path⟩, fun e' he' ↦ ?_⟩
      have hedg : pG.edges = pM1.1.edges := by
        change (pM1.1.map (SimpleGraph.Hom.ofLE (multOneGraphOfEdges_le α.allEdges))).edges =
          pM1.1.edges
        rw [SimpleGraph.Walk.edges_map]; simp [Sym2.map_id]
      rw [hedg] at he'
      have hc := multOneWalk_edges_count_eq_one pM1.1 e' he'
      rwa [hE_eq] at hc
    let dist (v : Fin α.numVerts) : ℕ :=
      if hv : v ∈ S then graphDist r v (hS_reach r hrS v hv) else 0
    have hdist_mem : ∀ (v : Fin α.numVerts) (hv : v ∈ S),
        dist v = graphDist r v (hS_reach r hrS v hv) := fun v hv ↦ by
      dsimp only [dist]; simp only [hv, ↓reduceDIte]
    have hiso_ne : (S ∩ α.isolatedSet).Nonempty := by
      by_cases hle : dist a ≤ dist b
      · refine ⟨b, Finset.mem_inter.mpr ⟨hbS, ?_⟩⟩
        by_contra hb_notI
        obtain ⟨p₁, hp₁_edg⟩ := hnotI_path_mult1 b hbS hb_notI
        obtain ⟨qa, hqa⟩ := graphDist_spec r a (hS_reach r hrS a haS)
        have hqa_path : qa.IsPath := isPath_of_shortest_walk (hS_reach r hrS a haS) qa hqa
        have hb_notin_qa : b ∉ qa.support := by
          intro hmem
          have hlen_app := congrArg SimpleGraph.Walk.length
            (SimpleGraph.Walk.take_spec qa hmem)
          rw [SimpleGraph.Walk.length_append, hqa] at hlen_app
          have hle_take : dist b ≤ (qa.takeUntil b hmem).length := by
            rw [hdist_mem b hbS]
            exact graphDist_le_length (hS_reach r hrS b hbS) (qa.takeUntil b hmem)
          rw [hdist_mem a haS] at hle
          have hq2_zero : (qa.dropUntil b hmem).length = 0 := by omega
          exact hab (SimpleGraph.Walk.eq_of_length_eq_zero hq2_zero).symm
        have hp₂_path : (qa.concat hadj_ab).IsPath :=
          SimpleGraph.Walk.IsPath.concat hqa_path hb_notin_qa hadj_ab
        have heq_p : p₁ = ⟨qa.concat hadj_ab, hp₂_path⟩ :=
          (hacyc.subsingleton_path r b).elim _ _
        have hmem_edg : s(a, b) ∈ p₁.1.edges := by
          rw [heq_p]; simp [SimpleGraph.Walk.edges_concat]
        have := hp₁_edg s(a, b) hmem_edg
        omega
      · refine ⟨a, Finset.mem_inter.mpr ⟨haS, ?_⟩⟩
        by_contra ha_notI
        obtain ⟨p₁, hp₁_edg⟩ := hnotI_path_mult1 a haS ha_notI
        obtain ⟨qb, hqb⟩ := graphDist_spec r b (hS_reach r hrS b hbS)
        have hqb_path : qb.IsPath := isPath_of_shortest_walk (hS_reach r hrS b hbS) qb hqb
        have ha_notin_qb : a ∉ qb.support := by
          intro hmem
          have hlen_app := congrArg SimpleGraph.Walk.length
            (SimpleGraph.Walk.take_spec qb hmem)
          rw [SimpleGraph.Walk.length_append, hqb] at hlen_app
          have hda_le : dist a ≤ (qb.takeUntil a hmem).length := by
            rw [hdist_mem a haS]
            exact graphDist_le_length (hS_reach r hrS a haS) (qb.takeUntil a hmem)
          rw [hdist_mem b hbS] at hle
          omega
        have hp₂_path : (qb.concat hadj_ab.symm).IsPath :=
          SimpleGraph.Walk.IsPath.concat hqb_path ha_notin_qb hadj_ab.symm
        have heq_p : p₁ = ⟨qb.concat hadj_ab.symm, hp₂_path⟩ :=
          (hacyc.subsingleton_path r a).elim _ _
        have hmem_edg : s(b, a) ∈ p₁.1.edges := by
          rw [heq_p]; simp [SimpleGraph.Walk.edges_concat]
        have := hp₁_edg s(b, a) hmem_edg
        rw [Sym2.eq_swap] at this
        omega
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image (S ∩ α.isolatedSet) dist hiso_ne
    have hwS : w ∈ S := (Finset.mem_inter.mp hw_mem).1
    have hwI : w ∈ α.isolatedSet := (Finset.mem_inter.mp hw_mem).2
    have hwr : w ≠ r := fun hEq ↦ hr_notI (hEq ▸ hwI)
    obtain ⟨pw, hpw_len⟩ := graphDist_spec r w (hS_reach r hrS w hwS)
    cases hrev : pw.reverse with
    | nil => exact False.elim (hwr rfl)
    | @cons _ u _ hadj_wu q =>
      have huw : u ≠ w := hadj_wu.1.symm
      have huS : u ∈ S := hS_adj_mem w hwS u hadj_wu
      have hdu : dist u + 1 = dist w := by
        have hq_len : q.length + 1 = pw.length := by
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
          exact this.symm
        have h1 : dist u ≤ q.length := by
          rw [hdist_mem u huS]
          simpa [SimpleGraph.Walk.length_reverse] using
            graphDist_le_length (hS_reach r hrS u huS) q.reverse
        have h2 : dist w ≤ dist u + 1 := by
          rw [hdist_mem w hwS, hdist_mem u huS]
          obtain ⟨pu, hpu⟩ := graphDist_spec r u (hS_reach r hrS u huS)
          simpa [SimpleGraph.Walk.length_concat, hpu] using
            graphDist_le_length (hS_reach r hrS w hwS) (pu.concat hadj_wu.symm)
        rw [hdist_mem w hwS] at h2 ⊢
        omega
      have hw_leaf : ∀ z, α.underlyingGraph.Adj w z → z = u := by
        intro z hadj_wz
        by_contra hzu
        have hzS : z ∈ S := hS_adj_mem w hwS z hadj_wz
        have hpw_path : pw.IsPath := isPath_of_shortest_walk (hS_reach r hrS w hwS) pw hpw_len
        have hz_notin : z ∉ pw.support := by
          intro hmem
          let sub := pw.dropUntil z hmem
          have hsub_path : sub.IsPath := hpw_path.dropUntil hmem
          let p_edge : α.underlyingGraph.Path z w :=
            ⟨SimpleGraph.Walk.cons hadj_wz.symm SimpleGraph.Walk.nil,
              SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj_wz.1.symm])⟩
          have heq_sub : (⟨sub, hsub_path⟩ : α.underlyingGraph.Path z w) = p_edge :=
            (hacyc.subsingleton_path z w).elim _ _
          have hrev_eq : pw.reverse = sub.reverse.append (pw.takeUntil z hmem).reverse := by
            rw [← SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.take_spec]
          have hsub_rev : sub.reverse = SimpleGraph.Walk.cons hadj_wz SimpleGraph.Walk.nil := by
            have h1 : sub = p_edge.1 := congrArg Subtype.val heq_sub
            rw [h1]; rfl
          rw [hsub_rev, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append, hrev] at hrev_eq
          have hsup_eq := congrArg (fun l ↦ l.tail.head?)
            (congrArg SimpleGraph.Walk.support hrev_eq)
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, hhead,
            Option.some.injEq] at hsup_eq
          exact hzu hsup_eq.symm
        have hcat_path : (pw.concat hadj_wz).IsPath :=
          SimpleGraph.Walk.IsPath.concat hpw_path hz_notin hadj_wz
        have hcnt_wz : α.edges1.count s(w, z) = 2 := by
          have hmemE : s(w, z) ∈ α.allEdges := hadj_wz.2
          have hle := hmult2 s(w, z) hmemE
          rcases (Finset.mem_filter.mp hwI).2 s(w, z) hmemE (Sym2.mem_mk_left w z) with hd | hc
          · exact False.elim (hadj_wz.1 (Sym2.mk_isDiag_iff.mp hd))
          · rw [hE_eq] at hle hc; omega
        have hzI : z ∈ α.isolatedSet := by
          by_contra hz_notI
          obtain ⟨pz, hpz_edg⟩ := hnotI_path_mult1 z hzS hz_notI
          have heq_pz : pz = ⟨pw.concat hadj_wz, hcat_path⟩ :=
            (hacyc.subsingleton_path r z).elim _ _
          have hmem_edg : s(w, z) ∈ pz.1.edges := by
            rw [heq_pz]; simp [SimpleGraph.Walk.edges_concat]
          have := hpz_edg s(w, z) hmem_edg
          omega
        have hdz : dist z = dist w + 1 := by
          rw [hdist_mem z hzS, hdist_mem w hwS]
          obtain ⟨pz_min, hpz_min⟩ := graphDist_spec r z (hS_reach r hrS z hzS)
          have hpz_path : pz_min.IsPath :=
            isPath_of_shortest_walk (hS_reach r hrS z hzS) pz_min hpz_min
          have heq_p : (⟨pz_min, hpz_path⟩ : α.underlyingGraph.Path r z) =
              ⟨pw.concat hadj_wz, hcat_path⟩ := (hacyc.subsingleton_path r z).elim _ _
          have hlen := congrArg (fun p : α.underlyingGraph.Path r z ↦ p.1.length) heq_p
          rw [← hpz_min, hlen, SimpleGraph.Walk.length_concat, hpw_len]
        have hle_max := hw_max z (Finset.mem_inter.mpr ⟨hzS, hzI⟩)
        omega
      have hcnt_uw : α.edges1.count s(u, w) = 2 := by
        have hmemE : s(u, w) ∈ α.allEdges := hadj_wu.symm.2
        have hle := hmult2 s(u, w) hmemE
        rcases (Finset.mem_filter.mp hwI).2 s(u, w) hmemE (Sym2.mem_mk_right u w) with hd | hc
        · exact False.elim (huw (Sym2.mk_isDiag_iff.mp hd))
        · rw [hE_eq] at hle hc; omega
      refine Or.inl ⟨u, w, huw, hcnt_uw, ?_, fun e he2 ↦ ?_, ?_⟩
      · intro e he1 hwe
        have heA : e ∈ α.allEdges := by rw [hE_eq]; exact he1
        have hnd := hnodiag e heA
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · rw [hw_leaf y ⟨hxy, heA⟩, Sym2.eq_swap]
        · rw [hw_leaf x ⟨hxy.symm, by rwa [Sym2.eq_swap]⟩]
      · rw [hE2_zero] at he2; exact False.elim (Multiset.notMem_zero e he2)
      · by_cases hur : u = r
        · subst hur
          have hne_zr : s(u, zr) ≠ s(u, w) := by
            intro hEq
            have hc1 : α.allEdges.count s(u, zr) = 1 := hzr_adj.2
            rw [hEq, hE_eq] at hc1; omega
          exact ⟨s(u, zr), Multiset.count_pos.mp (by rw [hzr_adj.2]; omega),
            Sym2.mem_mk_left u zr, hne_zr⟩
        · obtain ⟨pu, hpu⟩ := graphDist_spec r u (hS_reach r hrS u huS)
          cases hrevu : pu.reverse with
          | nil => exact False.elim (hur rfl)
          | @cons _ p _ hadj_up qu =>
            have hpS : p ∈ S := hS_adj_mem u huS p hadj_up
            have hpu_dist : dist p + 1 = dist u := by
              have hqu_len : qu.length + 1 = pu.length := by
                have := congrArg SimpleGraph.Walk.length hrevu
                simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
                exact this.symm
              have h1 : dist p ≤ qu.length := by
                rw [hdist_mem p hpS]
                simpa [SimpleGraph.Walk.length_reverse] using
                  graphDist_le_length (hS_reach r hrS p hpS) qu.reverse
              have h2 : dist u ≤ dist p + 1 := by
                rw [hdist_mem u huS, hdist_mem p hpS]
                obtain ⟨pp, hpp⟩ := graphDist_spec r p (hS_reach r hrS p hpS)
                simpa [SimpleGraph.Walk.length_concat, hpp] using
                  graphDist_le_length (hS_reach r hrS u huS) (pp.concat hadj_up.symm)
              rw [hdist_mem u huS] at h2 ⊢
              omega
            refine ⟨s(u, p), hadj_up.2, Sym2.mem_mk_left u p, fun hEq ↦ ?_⟩
            rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
            · omega
            · exact huw h1

/-! ### Section 2: Component-Count Preservation under Double-Edge Removals -/

private lemma removeHangingDoubleEdge_walk_avoid {α : ScalarDiagram}
    {u w : Fin α.numVerts} (h : α.HasHangingDoubleEdge u w)
    {a b : Fin α.numVerts} (q : α.underlyingGraph.Walk a b)
    (hqp : q.IsPath) (ha : a ≠ w) (hb : b ≠ w) : w ∉ q.support := by
  induction q with
  | nil => simp [ha.symm]
  | @cons a b c hadj q ih =>
    by_cases hbw : b = w
    · subst hbw
      cases q with
      | nil => exact False.elim (hb rfl)
      | @cons _ d _ hadj2 q2 =>
        have hau : a = u := by
          rcases Multiset.mem_add.mp hadj.2 with h1 | h2
          · have hEq := h.2.2.1 s(a, b) h1 (Sym2.mem_mk_right a b)
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨hab', _⟩
            · rfl
            · exact False.elim (hadj.1 hab')
          · exact False.elim (h.2.2.2.1 s(a, b) h2 (Sym2.mem_mk_right a b))
        have hdu : d = u := by
          rcases Multiset.mem_add.mp hadj2.2 with h1 | h2
          · have hEq := h.2.2.1 s(b, d) h1 (Sym2.mem_mk_left b d)
            rcases Sym2.eq_iff.mp hEq with ⟨hwu, _⟩ | ⟨_, rfl⟩
            · exact False.elim (h.1 hwu.symm)
            · rfl
          · exact False.elim (h.2.2.2.1 s(b, d) h2 (Sym2.mem_mk_left b d))
        have hnd := hqp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact False.elim (hnd.1 (Or.inr (by
          rw [hau, ← hdu]; exact SimpleGraph.Walk.start_mem_support q2)))
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨ha.symm, ih hqp.of_cons hbw hb⟩

private lemma removeHangingDoubleEdge_reach_iff {α : ScalarDiagram}
    {u w : Fin α.numVerts} (h : α.HasHangingDoubleEdge u w)
    (x y : { v : Fin α.numVerts // v ≠ w }) :
    (α.removeHangingDoubleEdge u w h).underlyingGraph.Reachable
      (delOneEquiv w x) (delOneEquiv w y) ↔
    α.underlyingGraph.Reachable x.1 y.1 := by
  let eDel := delOneEquiv w
  have hpos : 0 < α.numVerts - 1 := by
    have : 1 < α.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
    omega
  let mapV : Fin α.numVerts → Fin (α.numVerts - 1) :=
    fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩
  have hmap_ne : ∀ (v : Fin α.numVerts) (hv : v ≠ w), mapV v = eDel ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [mapV]; simp only [hv, ↓reduceDIte]
  have hrem_no_w : ∀ e ∈ (α.edges1.erase s(u, w)).erase s(u, w) + α.edges2, w ∉ e := by
    intro e he hwe
    rcases Multiset.mem_add.mp he with h1 | h2
    · have h1' := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)
      have heq := h.2.2.1 e h1' hwe
      subst heq
      have hc : ((α.edges1.erase s(u, w)).erase s(u, w)).count s(u, w) = 0 := by
        rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
      exact Multiset.count_eq_zero.mp hc h1
    · exact h.2.2.2.1 e h2 hwe
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    have hl : ∀ {a b : Fin (α.numVerts - 1)},
        (α.removeHangingDoubleEdge u w h).underlyingGraph.Walk a b →
        α.underlyingGraph.Reachable (eDel.symm a).1 (eDel.symm b).1 := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        have hadj' : α.underlyingGraph.Adj (eDel.symm a).1 (eDel.symm b).1 := by
          refine ⟨fun hEq ↦ hadj.1 (eDel.symm.injective (Subtype.ext hEq)), ?_⟩
          have hmem : s(a, b) ∈
              (((α.edges1.erase s(u, w)).erase s(u, w)) + α.edges2).map (Sym2.map mapV) := by
            rw [Multiset.map_add]; exact hadj.2
          obtain ⟨e, he, hmap⟩ := Multiset.mem_map.mp hmem
          induction e using Sym2.ind with | _ p₁ p₂ =>
          have hp₁ : p₁ ≠ w := fun hEq ↦ hrem_no_w _ he (hEq ▸ Sym2.mem_mk_left p₁ p₂)
          have hp₂ : p₂ ≠ w := fun hEq ↦ hrem_no_w _ he (hEq ▸ Sym2.mem_mk_right p₁ p₂)
          have heA : s(p₁, p₂) ∈ α.allEdges := by
            rcases Multiset.mem_add.mp he with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl
                (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)))
            · exact Multiset.mem_add.mpr (Or.inr h2)
          rw [Sym2.map_mk, hmap_ne p₁ hp₁, hmap_ne p₂ hp₂] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · have h1 : (eDel.symm a).1 = p₁ := by rw [← ha1, eDel.symm_apply_apply]
            have h2 : (eDel.symm b).1 = p₂ := by rw [← hb1, eDel.symm_apply_apply]
            rw [h1, h2]; exact heA
          · have h1 : (eDel.symm a).1 = p₂ := by rw [← hb1, eDel.symm_apply_apply]
            have h2 : (eDel.symm b).1 = p₁ := by rw [← ha1, eDel.symm_apply_apply]
            rw [h1, h2, Sym2.eq_swap]; exact heA
        exact hadj'.reachable.trans ih
    have hr' := hl p
    rwa [eDel.symm_apply_apply, eDel.symm_apply_apply] at hr'
  · intro hr
    obtain ⟨p⟩ := hr
    let p' := p.toPath
    have hnw : w ∉ p'.1.support :=
      removeHangingDoubleEdge_walk_avoid h p'.1 p'.2 x.2 y.2
    have hmap_w : ∀ {a b : Fin α.numVerts} (q : α.underlyingGraph.Walk a b),
        w ∉ q.support →
        (α.removeHangingDoubleEdge u w h).underlyingGraph.Reachable (mapV a) (mapV b) := by
      intro a b q hq
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        have haw : a ≠ w := fun hEq ↦
          hq (hEq ▸ SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hadj q))
        have hq' : w ∉ q.support := fun hm ↦ hq (by simp [SimpleGraph.Walk.support_cons, hm])
        have hbw : b ≠ w := fun hEq ↦ hq' (hEq ▸ SimpleGraph.Walk.start_mem_support q)
        have hadj' : (α.removeHangingDoubleEdge u w h).underlyingGraph.Adj (mapV a) (mapV b) := by
          refine ⟨fun hEq ↦ ?_, ?_⟩
          · rw [hmap_ne a haw, hmap_ne b hbw] at hEq
            exact hadj.1 (congrArg Subtype.val (eDel.injective hEq))
          · have hne : s(a, b) ≠ s(u, w) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨_, hb'⟩ | ⟨ha', _⟩
              · exact hbw hb'
              · exact haw ha'
            have hmk : s(a, b).map mapV = s(mapV a, mapV b) := rfl
            rw [← hmk]
            rcases Multiset.mem_add.mp hadj.2 with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _
                ((Multiset.mem_erase_of_ne hne).mpr ((Multiset.mem_erase_of_ne hne).mpr h1))))
            · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))
        exact hadj'.reachable.trans (ih hq')
    have hr' := hmap_w p'.1 hnw
    rwa [hmap_ne x.1 x.2, hmap_ne y.1 y.2] at hr'

private lemma removeHangingDoubleEdge_isolatedSet_iff {α : ScalarDiagram}
    {u w : Fin α.numVerts} (h : α.HasHangingDoubleEdge u w)
    (x : { v : Fin α.numVerts // v ≠ w }) :
    delOneEquiv w x ∈ (α.removeHangingDoubleEdge u w h).isolatedSet ↔ x.1 ∈ α.isolatedSet := by
  let eDel := delOneEquiv w
  have hpos : 0 < α.numVerts - 1 := by
    have : 1 < α.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
    omega
  let mapV : Fin α.numVerts → Fin (α.numVerts - 1) :=
    fun v ↦ if hv : v = w then ⟨0, hpos⟩ else eDel ⟨v, hv⟩
  have hmap_ne : ∀ (v : Fin α.numVerts) (hv : v ≠ w), mapV v = eDel ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [mapV]; simp only [hv, ↓reduceDIte]
  let rem := (α.edges1.erase s(u, w)).erase s(u, w) + α.edges2
  have hrem_no_w : ∀ e ∈ rem, w ∉ e := by
    intro e he hwe
    rcases Multiset.mem_add.mp he with h1 | h2
    · have h1' := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)
      have heq := h.2.2.1 e h1' hwe
      subst heq
      have hc : ((α.edges1.erase s(u, w)).erase s(u, w)).count s(u, w) = 0 := by
        rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
      exact Multiset.count_eq_zero.mp hc h1
    · exact h.2.2.2.1 e h2 hwe
  have hmap_inj : ∀ e₁ ∈ rem, ∀ e₂ ∈ rem, e₁.map mapV = e₂.map mapV → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have ha : a ≠ w := fun h1 ↦ hrem_no_w _ he₁ (h1 ▸ Sym2.mem_mk_left a b)
    have hb : b ≠ w := fun h1 ↦ hrem_no_w _ he₁ (h1 ▸ Sym2.mem_mk_right a b)
    have hc : c ≠ w := fun h1 ↦ hrem_no_w _ he₂ (h1 ▸ Sym2.mem_mk_left c d)
    have hd : d ≠ w := fun h1 ↦ hrem_no_w _ he₂ (h1 ▸ Sym2.mem_mk_right c d)
    rw [Sym2.map_mk, Sym2.map_mk, hmap_ne a ha, hmap_ne b hb, hmap_ne c hc, hmap_ne d hd] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Subtype.val (eDel.injective h1)
      have := congrArg Subtype.val (eDel.injective h2)
      subst_vars; rfl
    · have := congrArg Subtype.val (eDel.injective h1)
      have := congrArg Subtype.val (eDel.injective h2)
      subst_vars; exact Sym2.eq_swap
  have hE0 : (α.removeHangingDoubleEdge u w h).allEdges = rem.map (Sym2.map mapV) := by
    dsimp only [allEdges_eq, removeHangingDoubleEdge_edges1, removeHangingDoubleEdge_edges2, rem]
    rw [Multiset.map_add]; rfl
  have hcnt : ∀ e ∈ rem,
      (α.removeHangingDoubleEdge u w h).allEdges.count (e.map mapV) = α.allEdges.count e := by
    intro e he
    rw [hE0, count_map_eq_of_injOn (Sym2.map mapV) rem hmap_inj e he]
    have hne : e ≠ s(u, w) := fun hEq ↦ hrem_no_w e he (hEq ▸ Sym2.mem_mk_right u w)
    dsimp only [rem, allEdges_eq]
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_erase_of_ne hne,
      Multiset.count_erase_of_ne hne]
  have hdiag : ∀ e ∈ rem, (e.map mapV).IsDiag ↔ e.IsDiag := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have ha : a ≠ w := fun h1 ↦ hrem_no_w _ he (h1 ▸ Sym2.mem_mk_left a b)
    have hb : b ≠ w := fun h1 ↦ hrem_no_w _ he (h1 ▸ Sym2.mem_mk_right a b)
    rw [Sym2.map_mk, hmap_ne a ha, hmap_ne b hb, Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff]
    exact ⟨fun hEq ↦ congrArg Subtype.val (eDel.injective hEq), fun hEq ↦ by subst hEq; rfl⟩
  simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx0 e he hxe
    by_cases hEq : e = s(u, w)
    · subst hEq; right
      dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.1]; omega
    · have he_rem : e ∈ rem := by
        rcases Multiset.mem_add.mp he with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl
            ((Multiset.mem_erase_of_ne hEq).mpr ((Multiset.mem_erase_of_ne hEq).mpr h1)))
        · exact Multiset.mem_add.mpr (Or.inr h2)
      have he0 : e.map mapV ∈ (α.removeHangingDoubleEdge u w h).allEdges := by
        rw [hE0]; exact Multiset.mem_map_of_mem _ he_rem
      have hmem0 : eDel x ∈ e.map mapV :=
        Sym2.mem_map.mpr ⟨x.1, hxe, hmap_ne x.1 x.2⟩
      rcases hx0 _ he0 hmem0 with hd | hc
      · exact Or.inl ((hdiag e he_rem).mp hd)
      · right; rwa [hcnt e he_rem] at hc
  · intro hx e0 he0 hxe0
    rw [hE0] at he0
    obtain ⟨e, he_rem, rfl⟩ := Multiset.mem_map.mp he0
    have hxe : x.1 ∈ e := by
      obtain ⟨v, hve, hvmap⟩ := Sym2.mem_map.mp hxe0
      have hv : v ≠ w := fun hEq ↦ hrem_no_w e he_rem (hEq ▸ hve)
      rw [hmap_ne v hv] at hvmap
      have := congrArg Subtype.val (eDel.injective hvmap)
      rwa [← this]
    have heA : e ∈ α.allEdges := by
      rcases Multiset.mem_add.mp he_rem with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)))
      · exact Multiset.mem_add.mpr (Or.inr h2)
    rcases hx e heA hxe with hd | hc
    · exact Or.inl ((hdiag e he_rem).mpr hd)
    · right; rwa [hcnt e he_rem]

private lemma compMap_inj_of_reach_iff {α α₀ : ScalarDiagram}
    {P : Fin α.numVerts → Prop} (eDel : { v : Fin α.numVerts // P v } ≃ Fin α₀.numVerts)
    (hreach : ∀ x y : { v : Fin α.numVerts // P v },
      α₀.underlyingGraph.Reachable (eDel x) (eDel y) ↔ α.underlyingGraph.Reachable x.1 y.1)
    {S₁ S₂ : Finset (Fin α₀.numVerts)}
    (hS₁ : S₁ ∈ componentsFinset α₀.allEdges) (hS₂ : S₂ ∈ componentsFinset α₀.allEdges)
    (hEq : (if hne : S₁.Nonempty then compOf α.allEdges (eDel.symm hne.choose).1 else ∅) =
           (if hne : S₂.Nonempty then compOf α.allEdges (eDel.symm hne.choose).1 else ∅)) :
    S₁ = S₂ := by
  classical
  have hne₁ := compOf_nonempty hS₁
  have hne₂ := compOf_nonempty hS₂
  simp only [hne₁, hne₂, ↓reduceDIte] at hEq
  have hmem : (eDel.symm hne₁.choose).1 ∈ compOf α.allEdges (eDel.symm hne₂.choose).1 := by
    rw [← hEq]; exact mem_compOf_self α.allEdges _
  have hr := mem_compOf_iff.mp hmem
  have hr0 : α₀.underlyingGraph.Reachable hne₂.choose hne₁.choose := by
    have := (hreach (eDel.symm hne₂.choose) (eDel.symm hne₁.choose)).mpr hr
    simpa only [Equiv.apply_symm_apply] using this
  obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hS₁
  obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hS₂
  rw [← compOf_eq_of_mem hne₁.choose_spec, ← compOf_eq_of_mem hne₂.choose_spec]
  ext z; simp only [mem_compOf_iff]
  exact ⟨fun h1 ↦ hr0.trans h1, fun h1 ↦ hr0.symm.trans h1⟩

theorem removeHangingDoubleEdge_numComponents (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).numComponents = α.numComponents := by
  classical
  let eDel := delOneEquiv w
  let α₀ := α.removeHangingDoubleEdge u w h
  have hadj_uw : α.underlyingGraph.Adj u w :=
    ⟨h.1, Multiset.mem_add.mpr (Or.inl (Multiset.count_pos.mp (by rw [h.2.1]; omega)))⟩
  let f : Finset (Fin α₀.numVerts) → Finset (Fin α.numVerts) := fun S ↦
    if hne : S.Nonempty then compOf α.allEdges (eDel.symm hne.choose).1 else ∅
  refine Finset.card_bij (fun S _ ↦ f S) ?_ ?_ ?_
  · intro S hS
    have hne := compOf_nonempty hS
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨(eDel.symm hne.choose).1, Finset.mem_univ _, rfl⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    exact compMap_inj_of_reach_iff eDel (removeHangingDoubleEdge_reach_iff h) hS₁ hS₂ hEq
  · intro T hT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
    have hex_ne : ∃ v' : { x : Fin α.numVerts // x ≠ w },
        compOf α.allEdges v'.1 = compOf α.allEdges v := by
      by_cases hvw : v = w
      · subst hvw
        refine ⟨⟨u, h.1⟩, ?_⟩
        ext z; simp only [mem_compOf_iff]
        exact ⟨fun hz ↦ hadj_uw.symm.reachable.trans hz, fun hz ↦ hadj_uw.reachable.trans hz⟩
      · exact ⟨⟨v, hvw⟩, rfl⟩
    obtain ⟨v', hv'⟩ := hex_ne
    let S := compOf α₀.allEdges (eDel v')
    have hS : S ∈ componentsFinset α₀.allEdges :=
      Finset.mem_image.mpr ⟨eDel v', Finset.mem_univ _, rfl⟩
    refine ⟨S, hS, ?_⟩
    have hne := compOf_nonempty hS
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    have hr0 : α₀.underlyingGraph.Reachable (eDel v') hne.choose :=
      mem_compOf_iff.mp hne.choose_spec
    have hr : α.underlyingGraph.Reachable v'.1 (eDel.symm hne.choose).1 :=
      (removeHangingDoubleEdge_reach_iff h v' (eDel.symm hne.choose)).mp
        (by simpa only [eDel, Equiv.apply_symm_apply] using hr0)
    rw [← hv']
    ext z; simp only [mem_compOf_iff]
    exact ⟨fun hz ↦ hr.trans hz, fun hz ↦ hr.symm.trans hz⟩

theorem removeHangingDoubleEdge_numIsolatedComponents (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).numIsolatedComponents = α.numIsolatedComponents := by
  classical
  let eDel := delOneEquiv w
  let α₀ := α.removeHangingDoubleEdge u w h
  have hadj_uw : α.underlyingGraph.Adj u w :=
    ⟨h.1, Multiset.mem_add.mpr (Or.inl (Multiset.count_pos.mp (by rw [h.2.1]; omega)))⟩
  have hwI : w ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he hwe
    rcases Multiset.mem_add.mp he with h1 | h2
    · rw [h.2.2.1 e h1 hwe]; right; dsimp only [allEdges_eq]; rw [Multiset.count_add, h.2.1]; omega
    · exact False.elim (h.2.2.2.1 e h2 hwe)
  let f : Finset (Fin α₀.numVerts) → Finset (Fin α.numVerts) := fun S ↦
    if hne : S.Nonempty then compOf α.allEdges (eDel.symm hne.choose).1 else ∅
  refine Finset.card_bij (fun S _ ↦ f S) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSc, hSsub⟩ := Finset.mem_filter.mp hS
    have hne := compOf_nonempty hSc
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(eDel.symm hne.choose).1, Finset.mem_univ _, rfl⟩, ?_⟩
    intro v hv
    by_cases hvw : v = w
    · exact hvw ▸ hwI
    · have hr := mem_compOf_iff.mp hv
      have hr0 : α₀.underlyingGraph.Reachable hne.choose (eDel ⟨v, hvw⟩) := by
        have := (removeHangingDoubleEdge_reach_iff h (eDel.symm hne.choose) ⟨v, hvw⟩).mpr hr
        simpa only [eDel, Equiv.apply_symm_apply] using this
      obtain ⟨w₀, _, hw₀⟩ := Finset.mem_image.mp hSc
      have hchw : hne.choose ∈ compOf α₀.allEdges w₀ := hw₀.symm ▸ hne.choose_spec
      have hvS : eDel ⟨v, hvw⟩ ∈ S := by
        rw [← hw₀, ← compOf_eq_of_mem hchw]; exact mem_compOf_iff.mpr hr0
      exact (removeHangingDoubleEdge_isolatedSet_iff h ⟨v, hvw⟩).mp (hSsub hvS)
  · intro S₁ hS₁ S₂ hS₂ hEq
    exact compMap_inj_of_reach_iff eDel (removeHangingDoubleEdge_reach_iff h)
      (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hEq
  · intro T hT
    obtain ⟨hTc, hTsub⟩ := Finset.mem_filter.mp hT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hTc
    have hex_ne : ∃ v' : { x : Fin α.numVerts // x ≠ w },
        compOf α.allEdges v'.1 = compOf α.allEdges v := by
      by_cases hvw : v = w
      · subst hvw
        refine ⟨⟨u, h.1⟩, ?_⟩
        ext z; simp only [mem_compOf_iff]
        exact ⟨fun hz ↦ hadj_uw.symm.reachable.trans hz, fun hz ↦ hadj_uw.reachable.trans hz⟩
      · exact ⟨⟨v, hvw⟩, rfl⟩
    obtain ⟨v', hv'⟩ := hex_ne
    let S := compOf α₀.allEdges (eDel v')
    have hSc : S ∈ componentsFinset α₀.allEdges :=
      Finset.mem_image.mpr ⟨eDel v', Finset.mem_univ _, rfl⟩
    have hSsub : S ⊆ α₀.isolatedSet := by
      intro x hx
      have hr0 : α₀.underlyingGraph.Reachable (eDel v') x := mem_compOf_iff.mp hx
      have hr : α.underlyingGraph.Reachable v'.1 (eDel.symm x).1 :=
        (removeHangingDoubleEdge_reach_iff h v' (eDel.symm x)).mp
          (by simpa only [eDel, Equiv.apply_symm_apply] using hr0)
      have hmemT : (eDel.symm x).1 ∈ compOf α.allEdges v := by
        rw [← hv']; exact mem_compOf_iff.mpr hr
      have hxI := (removeHangingDoubleEdge_isolatedSet_iff h (eDel.symm x)).mpr (hTsub hmemT)
      simpa only [eDel, Equiv.apply_symm_apply] using hxI
    refine ⟨S, Finset.mem_filter.mpr ⟨hSc, hSsub⟩, ?_⟩
    have hne := compOf_nonempty hSc
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    have hr0 : α₀.underlyingGraph.Reachable (eDel v') hne.choose :=
      mem_compOf_iff.mp hne.choose_spec
    have hr : α.underlyingGraph.Reachable v'.1 (eDel.symm hne.choose).1 :=
      (removeHangingDoubleEdge_reach_iff h v' (eDel.symm hne.choose)).mp
        (by simpa only [eDel, Equiv.apply_symm_apply] using hr0)
    rw [← hv']
    ext z; simp only [mem_compOf_iff]
    exact ⟨fun hz ↦ hr.trans hz, fun hz ↦ hr.symm.trans hz⟩

private lemma removeIsolatedDoubleEdge_reach_iff {α : ScalarDiagram}
    {u w : Fin α.numVerts} (h : α.IsIsolatedDoubleEdge u w)
    (x y : { v : Fin α.numVerts // v ≠ u ∧ v ≠ w }) :
    (α.removeIsolatedDoubleEdge u w h).underlyingGraph.Reachable
      (delTwoEquiv h.1 x) (delTwoEquiv h.1 y) ↔
    α.underlyingGraph.Reachable x.1 y.1 := by
  let eDel := delTwoEquiv h.1
  have hne : 0 < α.numVerts - 2 := Nat.lt_of_le_of_lt (Nat.zero_le (eDel x).1) (eDel x).2
  let mapV : Fin α.numVerts → Fin (α.numVerts - 2) :=
    fun v ↦ if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
  have hmap_ne : ∀ (v : Fin α.numVerts) (hv : v ≠ u ∧ v ≠ w), mapV v = eDel ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [mapV]; rw [dite_eq_left hv]
  let rem := (α.edges1.erase s(u, w)).erase s(u, w) + α.edges2
  have hrem_no : ∀ e ∈ rem, u ∉ e ∧ w ∉ e := by
    intro e he
    rcases Multiset.mem_add.mp he with h1 | h2
    · have h1' := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)
      have he_ne : e ≠ s(u, w) := by
        intro hEq; subst hEq
        have hc : ((α.edges1.erase s(u, w)).erase s(u, w)).count s(u, w) = 0 := by
          rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
        exact Multiset.count_eq_zero.mp hc h1
      exact ⟨fun hu ↦ he_ne (h.2.2.1 e h1' (Or.inl hu)),
        fun hw ↦ he_ne (h.2.2.1 e h1' (Or.inr hw))⟩
    · exact h.2.2.2 e h2
  have hE0 : (α.removeIsolatedDoubleEdge u w h).allEdges = rem.map (Sym2.map mapV) := by
    dsimp only [allEdges_eq, removeIsolatedDoubleEdge_edges1,
      removeIsolatedDoubleEdge_edges2, rem]
    simp only [hne, ↓reduceDIte]
    rw [Multiset.map_add]; rfl
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    have hl : ∀ {a b : Fin (α.numVerts - 2)},
        (α.removeIsolatedDoubleEdge u w h).underlyingGraph.Walk a b →
        α.underlyingGraph.Reachable (eDel.symm a).1 (eDel.symm b).1 := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        have hadj' : α.underlyingGraph.Adj (eDel.symm a).1 (eDel.symm b).1 := by
          refine ⟨fun hEq ↦ hadj.1 (eDel.symm.injective (Subtype.ext hEq)), ?_⟩
          have hmem : s(a, b) ∈ rem.map (Sym2.map mapV) := by rw [← hE0]; exact hadj.2
          obtain ⟨e, he, hmap⟩ := Multiset.mem_map.mp hmem
          induction e using Sym2.ind with | _ p₁ p₂ =>
          have hp₁ : p₁ ≠ u ∧ p₁ ≠ w :=
            ⟨fun h1 ↦ (hrem_no _ he).1 (h1 ▸ Sym2.mem_mk_left p₁ p₂),
             fun h1 ↦ (hrem_no _ he).2 (h1 ▸ Sym2.mem_mk_left p₁ p₂)⟩
          have hp₂ : p₂ ≠ u ∧ p₂ ≠ w :=
            ⟨fun h1 ↦ (hrem_no _ he).1 (h1 ▸ Sym2.mem_mk_right p₁ p₂),
             fun h1 ↦ (hrem_no _ he).2 (h1 ▸ Sym2.mem_mk_right p₁ p₂)⟩
          have heA : s(p₁, p₂) ∈ α.allEdges := by
            rcases Multiset.mem_add.mp he with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl
                (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)))
            · exact Multiset.mem_add.mpr (Or.inr h2)
          rw [Sym2.map_mk, hmap_ne p₁ hp₁, hmap_ne p₂ hp₂] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · have h1 : (eDel.symm a).1 = p₁ := by rw [← ha1, eDel.symm_apply_apply]
            have h2 : (eDel.symm b).1 = p₂ := by rw [← hb1, eDel.symm_apply_apply]
            rw [h1, h2]; exact heA
          · have h1 : (eDel.symm a).1 = p₂ := by rw [← hb1, eDel.symm_apply_apply]
            have h2 : (eDel.symm b).1 = p₁ := by rw [← ha1, eDel.symm_apply_apply]
            rw [h1, h2, Sym2.eq_swap]; exact heA
        exact hadj'.reachable.trans ih
    have hr' := hl p
    rwa [eDel.symm_apply_apply, eDel.symm_apply_apply] at hr'
  · intro hr
    obtain ⟨p⟩ := hr
    have hmap_w : ∀ {a b : Fin α.numVerts} (q : α.underlyingGraph.Walk a b),
        (a ≠ u ∧ a ≠ w) →
        (α.removeIsolatedDoubleEdge u w h).underlyingGraph.Reachable (mapV a) (mapV b) := by
      intro a b q ha
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        have hne_uw : s(a, b) ≠ s(u, w) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨hau, _⟩ | ⟨haw, _⟩
          · exact ha.1 hau
          · exact ha.2 haw
        have hb : b ≠ u ∧ b ≠ w := by
          rcases Multiset.mem_add.mp hadj.2 with h1 | h2
          · exact ⟨fun hbu ↦ hne_uw (h.2.2.1 s(a, b) h1 (Or.inl (hbu ▸ Sym2.mem_mk_right a b))),
              fun hbw ↦ hne_uw (h.2.2.1 s(a, b) h1 (Or.inr (hbw ▸ Sym2.mem_mk_right a b)))⟩
          · exact ⟨fun hbu ↦ (h.2.2.2 s(a, b) h2).1 (hbu ▸ Sym2.mem_mk_right a b),
              fun hbw ↦ (h.2.2.2 s(a, b) h2).2 (hbw ▸ Sym2.mem_mk_right a b)⟩
        have hadj' : (α.removeIsolatedDoubleEdge u w h).underlyingGraph.Adj (mapV a) (mapV b) := by
          refine ⟨fun hEq ↦ ?_, ?_⟩
          · rw [hmap_ne a ha, hmap_ne b hb] at hEq
            exact hadj.1 (congrArg Subtype.val (eDel.injective hEq))
          · rw [hE0]
            have hmk : s(a, b).map mapV = s(mapV a, mapV b) := rfl
            rw [← hmk]
            refine Multiset.mem_map_of_mem _ ?_
            rcases Multiset.mem_add.mp hadj.2 with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl
                ((Multiset.mem_erase_of_ne hne_uw).mpr ((Multiset.mem_erase_of_ne hne_uw).mpr h1)))
            · exact Multiset.mem_add.mpr (Or.inr h2)
        exact hadj'.reachable.trans (ih hb)
    have hr' := hmap_w p x.2
    rwa [hmap_ne x.1 x.2, hmap_ne y.1 y.2] at hr'

private lemma removeIsolatedDoubleEdge_isolatedSet_iff {α : ScalarDiagram}
    {u w : Fin α.numVerts} (h : α.IsIsolatedDoubleEdge u w)
    (x : { v : Fin α.numVerts // v ≠ u ∧ v ≠ w }) :
    delTwoEquiv h.1 x ∈ (α.removeIsolatedDoubleEdge u w h).isolatedSet ↔ x.1 ∈ α.isolatedSet := by
  let eDel := delTwoEquiv h.1
  have hne : 0 < α.numVerts - 2 := Nat.lt_of_le_of_lt (Nat.zero_le (eDel x).1) (eDel x).2
  let mapV : Fin α.numVerts → Fin (α.numVerts - 2) :=
    fun v ↦ if hv : v ≠ u ∧ v ≠ w then eDel ⟨v, hv⟩ else ⟨0, hne⟩
  have hmap_ne : ∀ (v : Fin α.numVerts) (hv : v ≠ u ∧ v ≠ w), mapV v = eDel ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [mapV]; rw [dite_eq_left hv]
  let rem := (α.edges1.erase s(u, w)).erase s(u, w) + α.edges2
  have hrem_no : ∀ e ∈ rem, u ∉ e ∧ w ∉ e := by
    intro e he
    rcases Multiset.mem_add.mp he with h1 | h2
    · have h1' := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)
      have he_ne : e ≠ s(u, w) := by
        intro hEq; subst hEq
        have hc : ((α.edges1.erase s(u, w)).erase s(u, w)).count s(u, w) = 0 := by
          rw [Multiset.count_erase_self, Multiset.count_erase_self, h.2.1]
        exact Multiset.count_eq_zero.mp hc h1
      exact ⟨fun hu ↦ he_ne (h.2.2.1 e h1' (Or.inl hu)),
        fun hw ↦ he_ne (h.2.2.1 e h1' (Or.inr hw))⟩
    · exact h.2.2.2 e h2
  have hE0 : (α.removeIsolatedDoubleEdge u w h).allEdges = rem.map (Sym2.map mapV) := by
    dsimp only [allEdges_eq, removeIsolatedDoubleEdge_edges1,
      removeIsolatedDoubleEdge_edges2, rem]
    simp only [hne, ↓reduceDIte]
    rw [Multiset.map_add]; rfl
  have hmap_inj : ∀ e₁ ∈ rem, ∀ e₂ ∈ rem, e₁.map mapV = e₂.map mapV → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have ha : a ≠ u ∧ a ≠ w := ⟨fun h1 ↦ (hrem_no _ he₁).1 (h1 ▸ Sym2.mem_mk_left a b),
      fun h1 ↦ (hrem_no _ he₁).2 (h1 ▸ Sym2.mem_mk_left a b)⟩
    have hb : b ≠ u ∧ b ≠ w := ⟨fun h1 ↦ (hrem_no _ he₁).1 (h1 ▸ Sym2.mem_mk_right a b),
      fun h1 ↦ (hrem_no _ he₁).2 (h1 ▸ Sym2.mem_mk_right a b)⟩
    have hc : c ≠ u ∧ c ≠ w := ⟨fun h1 ↦ (hrem_no _ he₂).1 (h1 ▸ Sym2.mem_mk_left c d),
      fun h1 ↦ (hrem_no _ he₂).2 (h1 ▸ Sym2.mem_mk_left c d)⟩
    have hd : d ≠ u ∧ d ≠ w := ⟨fun h1 ↦ (hrem_no _ he₂).1 (h1 ▸ Sym2.mem_mk_right c d),
      fun h1 ↦ (hrem_no _ he₂).2 (h1 ▸ Sym2.mem_mk_right c d)⟩
    rw [Sym2.map_mk, Sym2.map_mk, hmap_ne a ha, hmap_ne b hb, hmap_ne c hc, hmap_ne d hd] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Subtype.val (eDel.injective h1)
      have := congrArg Subtype.val (eDel.injective h2)
      subst_vars; rfl
    · have := congrArg Subtype.val (eDel.injective h1)
      have := congrArg Subtype.val (eDel.injective h2)
      subst_vars; exact Sym2.eq_swap
  have hcnt : ∀ e ∈ rem,
      (α.removeIsolatedDoubleEdge u w h).allEdges.count (e.map mapV) = α.allEdges.count e := by
    intro e he
    rw [hE0, count_map_eq_of_injOn (Sym2.map mapV) rem hmap_inj e he]
    have hne_uw : e ≠ s(u, w) := fun hEq ↦ (hrem_no e he).1 (hEq ▸ Sym2.mem_mk_left u w)
    dsimp only [rem, allEdges_eq]
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_erase_of_ne hne_uw,
      Multiset.count_erase_of_ne hne_uw]
  have hdiag : ∀ e ∈ rem, (e.map mapV).IsDiag ↔ e.IsDiag := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have ha : a ≠ u ∧ a ≠ w := ⟨fun h1 ↦ (hrem_no _ he).1 (h1 ▸ Sym2.mem_mk_left a b),
      fun h1 ↦ (hrem_no _ he).2 (h1 ▸ Sym2.mem_mk_left a b)⟩
    have hb : b ≠ u ∧ b ≠ w := ⟨fun h1 ↦ (hrem_no _ he).1 (h1 ▸ Sym2.mem_mk_right a b),
      fun h1 ↦ (hrem_no _ he).2 (h1 ▸ Sym2.mem_mk_right a b)⟩
    rw [Sym2.map_mk, hmap_ne a ha, hmap_ne b hb, Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff]
    exact ⟨fun hEq ↦ congrArg Subtype.val (eDel.injective hEq), fun hEq ↦ by subst hEq; rfl⟩
  simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx0 e he hxe
    have hne_uw : e ≠ s(u, w) := by
      intro hEq; subst hEq
      rcases Sym2.mem_iff.mp hxe with h1 | h1
      · exact x.2.1 h1
      · exact x.2.2 h1
    have he_rem : e ∈ rem := by
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl
          ((Multiset.mem_erase_of_ne hne_uw).mpr ((Multiset.mem_erase_of_ne hne_uw).mpr h1)))
      · exact Multiset.mem_add.mpr (Or.inr h2)
    have he0 : e.map mapV ∈ (α.removeIsolatedDoubleEdge u w h).allEdges := by
      rw [hE0]; exact Multiset.mem_map_of_mem _ he_rem
    have hmem0 : eDel x ∈ e.map mapV := Sym2.mem_map.mpr ⟨x.1, hxe, hmap_ne x.1 x.2⟩
    rcases hx0 _ he0 hmem0 with hd | hc
    · exact Or.inl ((hdiag e he_rem).mp hd)
    · right; rwa [hcnt e he_rem] at hc
  · intro hx e0 he0 hxe0
    rw [hE0] at he0
    obtain ⟨e, he_rem, rfl⟩ := Multiset.mem_map.mp he0
    have hxe : x.1 ∈ e := by
      obtain ⟨v, hve, hvmap⟩ := Sym2.mem_map.mp hxe0
      have hv : v ≠ u ∧ v ≠ w :=
        ⟨fun hEq ↦ (hrem_no e he_rem).1 (hEq ▸ hve),
         fun hEq ↦ (hrem_no e he_rem).2 (hEq ▸ hve)⟩
      rw [hmap_ne v hv] at hvmap
      have := congrArg Subtype.val (eDel.injective hvmap)
      rwa [← this]
    have heA : e ∈ α.allEdges := by
      rcases Multiset.mem_add.mp he_rem with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl
          (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1)))
      · exact Multiset.mem_add.mpr (Or.inr h2)
    rcases hx e heA hxe with hd | hc
    · exact Or.inl ((hdiag e he_rem).mpr hd)
    · right; rwa [hcnt e he_rem]

private lemma compOf_isolatedDoubleEdge {α : ScalarDiagram}
    {u w : Fin α.numVerts} (h : α.IsIsolatedDoubleEdge u w) :
    compOf α.allEdges u = {u, w} ∧ compOf α.allEdges w = {u, w} := by
  have hadj_uw : α.underlyingGraph.Adj u w :=
    ⟨h.1, Multiset.mem_add.mpr (Or.inl (Multiset.count_pos.mp (by rw [h.2.1]; omega)))⟩
  have hstep : ∀ v, (v = u ∨ v = w) → ∀ z, α.underlyingGraph.Adj v z → z = u ∨ z = w := by
    intro v hv z hadj
    rcases Multiset.mem_add.mp hadj.2 with h1 | h2
    · have hmem : u ∈ s(v, z) ∨ w ∈ s(v, z) := by
        rcases hv with hvu | hvw
        · exact Or.inl (hvu ▸ Sym2.mem_mk_left _ _)
        · exact Or.inr (hvw ▸ Sym2.mem_mk_left _ _)
      have hEq := h.2.2.1 s(v, z) h1 hmem
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases hv with hvu | hvw
      · exact False.elim ((h.2.2.2 s(v, z) h2).1 (hvu ▸ Sym2.mem_mk_left _ _))
      · exact False.elim ((h.2.2.2 s(v, z) h2).2 (hvw ▸ Sym2.mem_mk_left _ _))
  have hwalk : ∀ {a b : Fin α.numVerts}, α.underlyingGraph.Walk a b →
      (a = u ∨ a = w) → (b = u ∨ b = w) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons a b c hadj q ih => exact ih (hstep a ha b hadj)
  have hu_eq : compOf α.allEdges u = {u, w} := by
    ext z
    simp only [mem_compOf_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hr; obtain ⟨q⟩ := hr; exact hwalk q (Or.inl rfl)
    · rintro (rfl | rfl)
      · exact SimpleGraph.Reachable.refl _
      · exact hadj_uw.reachable
  have hw_eq : compOf α.allEdges w = {u, w} := by
    rw [← hu_eq]
    ext z; simp only [mem_compOf_iff]
    exact ⟨fun hr ↦ hadj_uw.reachable.trans hr, fun hr ↦ hadj_uw.symm.reachable.trans hr⟩
  exact ⟨hu_eq, hw_eq⟩

theorem removeIsolatedDoubleEdge_numComponents (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.IsIsolatedDoubleEdge u w) :
    (α.removeIsolatedDoubleEdge u w h).numComponents + 1 = α.numComponents := by
  classical
  let eDel := delTwoEquiv h.1
  let α₀ := α.removeIsolatedDoubleEdge u w h
  have huw_comp := compOf_isolatedDoubleEdge h
  have hmem_uw : ({u, w} : Finset (Fin α.numVerts)) ∈ componentsFinset α.allEdges := by
    rw [← huw_comp.1]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  dsimp only [numComponents]
  rw [← Finset.card_erase_add_one hmem_uw]
  congr 1
  let f : Finset (Fin α₀.numVerts) → Finset (Fin α.numVerts) := fun S ↦
    if hne : S.Nonempty then compOf α.allEdges (eDel.symm hne.choose).1 else ∅
  refine Finset.card_bij (fun S _ ↦ f S) ?_ ?_ ?_
  · intro S hS
    have hne := compOf_nonempty hS
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    refine Finset.mem_erase.mpr ⟨?_,
      Finset.mem_image.mpr ⟨(eDel.symm hne.choose).1, Finset.mem_univ _, rfl⟩⟩
    intro hEq
    have hm : (eDel.symm hne.choose).1 ∈ ({u, w} : Finset (Fin α.numVerts)) := by
      rw [← hEq]; exact mem_compOf_self α.allEdges _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1
    · exact (eDel.symm hne.choose).2.1 h1
    · exact (eDel.symm hne.choose).2.2 h1
  · intro S₁ hS₁ S₂ hS₂ hEq
    exact compMap_inj_of_reach_iff eDel (removeIsolatedDoubleEdge_reach_iff h) hS₁ hS₂ hEq
  · intro T hT
    obtain ⟨hTne, hTc⟩ := Finset.mem_erase.mp hT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hTc
    have hv : v ≠ u ∧ v ≠ w :=
      ⟨fun h1 ↦ hTne (h1 ▸ huw_comp.1), fun h1 ↦ hTne (h1 ▸ huw_comp.2)⟩
    let S := compOf α₀.allEdges (eDel ⟨v, hv⟩)
    have hS : S ∈ componentsFinset α₀.allEdges :=
      Finset.mem_image.mpr ⟨eDel ⟨v, hv⟩, Finset.mem_univ _, rfl⟩
    refine ⟨S, hS, ?_⟩
    have hne := compOf_nonempty hS
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    have hr0 : α₀.underlyingGraph.Reachable (eDel ⟨v, hv⟩) hne.choose :=
      mem_compOf_iff.mp hne.choose_spec
    have hr : α.underlyingGraph.Reachable v (eDel.symm hne.choose).1 :=
      (removeIsolatedDoubleEdge_reach_iff h ⟨v, hv⟩ (eDel.symm hne.choose)).mp
        (by simpa only [eDel, Equiv.apply_symm_apply] using hr0)
    ext z; simp only [mem_compOf_iff]
    exact ⟨fun hz ↦ hr.trans hz, fun hz ↦ hr.symm.trans hz⟩

theorem removeIsolatedDoubleEdge_numIsolatedComponents (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.IsIsolatedDoubleEdge u w) :
    (α.removeIsolatedDoubleEdge u w h).numIsolatedComponents + 1 = α.numIsolatedComponents := by
  classical
  let eDel := delTwoEquiv h.1
  let α₀ := α.removeIsolatedDoubleEdge u w h
  have huw_comp := compOf_isolatedDoubleEdge h
  have huI : u ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he hue
    rcases Multiset.mem_add.mp he with h1 | h2
    · rw [h.2.2.1 e h1 (Or.inl hue)]; right; dsimp only [allEdges_eq]
      rw [Multiset.count_add, h.2.1]; omega
    · exact False.elim ((h.2.2.2 e h2).1 hue)
  have hwI : w ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he hwe
    rcases Multiset.mem_add.mp he with h1 | h2
    · rw [h.2.2.1 e h1 (Or.inr hwe)]; right; dsimp only [allEdges_eq]
      rw [Multiset.count_add, h.2.1]; omega
    · exact False.elim ((h.2.2.2 e h2).2 hwe)
  have hmem_uw : ({u, w} : Finset (Fin α.numVerts)) ∈
      (componentsFinset α.allEdges).filter (fun S ↦ S ⊆ α.isolatedSet) := by
    refine Finset.mem_filter.mpr ⟨?_, fun v hv ↦ ?_⟩
    · rw [← huw_comp.1]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact huI
      · exact hwI
  dsimp only [numIsolatedComponents_eq]
  rw [← Finset.card_erase_add_one hmem_uw]
  congr 1
  let f : Finset (Fin α₀.numVerts) → Finset (Fin α.numVerts) := fun S ↦
    if hne : S.Nonempty then compOf α.allEdges (eDel.symm hne.choose).1 else ∅
  refine Finset.card_bij (fun S _ ↦ f S) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSc, hSsub⟩ := Finset.mem_filter.mp hS
    have hne := compOf_nonempty hSc
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(eDel.symm hne.choose).1, Finset.mem_univ _, rfl⟩, ?_⟩⟩
    · intro hEq
      have hm : (eDel.symm hne.choose).1 ∈ ({u, w} : Finset (Fin α.numVerts)) := by
        rw [← hEq]; exact mem_compOf_self α.allEdges _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1
      · exact (eDel.symm hne.choose).2.1 h1
      · exact (eDel.symm hne.choose).2.2 h1
    · intro v hv
      have hvn : v ≠ u ∧ v ≠ w := by
        refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
        · have hmem : (eDel.symm hne.choose).1 ∈ compOf α.allEdges u :=
            mem_compOf_iff.mpr (h1 ▸ (mem_compOf_iff.mp hv).symm)
          rw [huw_comp.1] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h2 | h2
          · exact (eDel.symm hne.choose).2.1 h2
          · exact (eDel.symm hne.choose).2.2 h2
        · have hmem : (eDel.symm hne.choose).1 ∈ compOf α.allEdges w :=
            mem_compOf_iff.mpr (h1 ▸ (mem_compOf_iff.mp hv).symm)
          rw [huw_comp.2] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h2 | h2
          · exact (eDel.symm hne.choose).2.1 h2
          · exact (eDel.symm hne.choose).2.2 h2
      have hr := mem_compOf_iff.mp hv
      have hr0 : α₀.underlyingGraph.Reachable hne.choose (eDel ⟨v, hvn⟩) := by
        have := (removeIsolatedDoubleEdge_reach_iff h (eDel.symm hne.choose) ⟨v, hvn⟩).mpr hr
        simpa only [eDel, Equiv.apply_symm_apply] using this
      have hvS : eDel ⟨v, hvn⟩ ∈ S := by
        obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hSc
        have hchw : hne.choose ∈ compOf α₀.allEdges v₀ := hv₀.symm ▸ hne.choose_spec
        rw [← hv₀, ← compOf_eq_of_mem hchw]; exact mem_compOf_iff.mpr hr0
      exact (removeIsolatedDoubleEdge_isolatedSet_iff h ⟨v, hvn⟩).mp (hSsub hvS)
  · intro S₁ hS₁ S₂ hS₂ hEq
    exact compMap_inj_of_reach_iff eDel (removeIsolatedDoubleEdge_reach_iff h)
      (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hEq
  · intro T hT
    obtain ⟨hTne, hTf⟩ := Finset.mem_erase.mp hT
    obtain ⟨hTc, hTsub⟩ := Finset.mem_filter.mp hTf
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hTc
    have hv : v ≠ u ∧ v ≠ w :=
      ⟨fun h1 ↦ hTne (h1 ▸ huw_comp.1), fun h1 ↦ hTne (h1 ▸ huw_comp.2)⟩
    let S := compOf α₀.allEdges (eDel ⟨v, hv⟩)
    have hSc : S ∈ componentsFinset α₀.allEdges :=
      Finset.mem_image.mpr ⟨eDel ⟨v, hv⟩, Finset.mem_univ _, rfl⟩
    have hSsub : S ⊆ α₀.isolatedSet := by
      intro x hx
      have hr0 : α₀.underlyingGraph.Reachable (eDel ⟨v, hv⟩) x := mem_compOf_iff.mp hx
      have hr : α.underlyingGraph.Reachable v (eDel.symm x).1 :=
        (removeIsolatedDoubleEdge_reach_iff h ⟨v, hv⟩ (eDel.symm x)).mp
          (by simpa only [eDel, Equiv.apply_symm_apply] using hr0)
      have hxI := (removeIsolatedDoubleEdge_isolatedSet_iff h (eDel.symm x)).mpr
        (hTsub (mem_compOf_iff.mpr hr))
      simpa only [eDel, Equiv.apply_symm_apply] using hxI
    refine ⟨S, Finset.mem_filter.mpr ⟨hSc, hSsub⟩, ?_⟩
    have hne := compOf_nonempty hSc
    dsimp only [f]; simp only [hne, ↓reduceDIte]
    have hr0 : α₀.underlyingGraph.Reachable (eDel ⟨v, hv⟩) hne.choose :=
      mem_compOf_iff.mp hne.choose_spec
    have hr : α.underlyingGraph.Reachable v (eDel.symm hne.choose).1 :=
      (removeIsolatedDoubleEdge_reach_iff h ⟨v, hv⟩ (eDel.symm hne.choose)).mp
        (by simpa only [eDel, Equiv.apply_symm_apply] using hr0)
    ext z; simp only [mem_compOf_iff]
    exact ⟨fun hz ↦ hr.trans hz, fun hz ↦ hr.symm.trans hz⟩

theorem removeIsolatedDoubleEdge_combExponent (α : ScalarDiagram) {u w : Fin α.numVerts}
    (h : α.IsIsolatedDoubleEdge u w) :
    (α.removeIsolatedDoubleEdge u w h).combExponent = α.combExponent - 2 := by
  classical
  have h2le : 2 ≤ α.numVerts := by
    have : 1 < α.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, h.1⟩
    omega
  have hmem1 : s(u, w) ∈ α.edges1 := Multiset.count_pos.mp (by rw [h.2.1]; omega)
  have hmem2 : s(u, w) ∈ α.edges1.erase s(u, w) := by
    rw [← Multiset.count_pos, Multiset.count_erase_self, h.2.1]; omega
  have h1_split : α.edges1 = s(u, w) ::ₘ s(u, w) ::ₘ ((α.edges1.erase s(u, w)).erase s(u, w)) :=
    calc α.edges1 = s(u, w) ::ₘ α.edges1.erase s(u, w) := (Multiset.cons_erase hmem1).symm
      _ = s(u, w) ::ₘ s(u, w) ::ₘ ((α.edges1.erase s(u, w)).erase s(u, w)) :=
          congrArg (Multiset.cons s(u, w)) (Multiset.cons_erase hmem2).symm
  have huI : u ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he hue
    rcases Multiset.mem_add.mp he with h1 | h2
    · rw [h.2.2.1 e h1 (Or.inl hue)]; right; dsimp only [allEdges_eq]
      rw [Multiset.count_add, h.2.1]; omega
    · exact False.elim ((h.2.2.2 e h2).1 hue)
  have hwI : w ∈ α.isolatedSet := by
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he hwe
    rcases Multiset.mem_add.mp he with h1 | h2
    · rw [h.2.2.1 e h1 (Or.inr hwe)]; right; dsimp only [allEdges_eq]
      rw [Multiset.count_add, h.2.1]; omega
    · exact False.elim ((h.2.2.2 e h2).2 hwe)
  let α₀ := α.removeIsolatedDoubleEdge u w h
  have hV : α₀.numVerts + 2 = α.numVerts := by dsimp only [α₀]; omega
  by_cases hne : 0 < α.numVerts - 2
  · have hE : α₀.edgeWeight + 2 = α.edgeWeight := by
      dsimp only [edgeWeight_eq, α₀, removeIsolatedDoubleEdge_edges1,
        removeIsolatedDoubleEdge_edges2]
      simp only [hne, ↓reduceDIte, Multiset.card_map]
      conv_rhs => rw [h1_split]
      simp only [Multiset.card_cons]; omega
    let eDel := delTwoEquiv h.1
    have hI : α₀.isolatedSet.card + 2 = α.isolatedSet.card := by
      have hbij : α₀.isolatedSet.card = ((α.isolatedSet.erase u).erase w).card := by
        refine Finset.card_bij (fun x _ ↦ (eDel.symm x).1) ?_ ?_ ?_
        · intro x hx
          have hx' : (eDel.symm x).1 ∈ α.isolatedSet :=
            (removeIsolatedDoubleEdge_isolatedSet_iff h (eDel.symm x)).mp
              (by simpa only [eDel, Equiv.apply_symm_apply] using hx)
          exact Finset.mem_erase.mpr ⟨(eDel.symm x).2.2,
            Finset.mem_erase.mpr ⟨(eDel.symm x).2.1, hx'⟩⟩
        · intro x₁ _ x₂ _ hEq
          exact eDel.symm.injective (Subtype.ext hEq)
        · intro v hv
          obtain ⟨hvw, hv1⟩ := Finset.mem_erase.mp hv
          obtain ⟨hvu, hvI⟩ := Finset.mem_erase.mp hv1
          refine ⟨eDel ⟨v, ⟨hvu, hvw⟩⟩,
            (removeIsolatedDoubleEdge_isolatedSet_iff h ⟨v, ⟨hvu, hvw⟩⟩).mpr hvI, ?_⟩
          simp
      rw [hbij]
      have hw_er : w ∈ α.isolatedSet.erase u := Finset.mem_erase.mpr ⟨h.1.symm, hwI⟩
      rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem huI]
      have : 2 ≤ α.isolatedSet.card := Finset.one_lt_card.mpr ⟨u, huI, w, hwI, h.1⟩
      omega
    change (α₀.numVerts : ℤ) - (α₀.edgeWeight : ℤ) + (α₀.isolatedSet.card : ℤ) =
      (α.numVerts : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ) - 2
    omega
  · have hV2 : α.numVerts = 2 := by omega
    have hall_uw : ∀ v : Fin α.numVerts, v = u ∨ v = w := by
      intro v
      have hcard_pair : ({u, w} : Finset (Fin α.numVerts)).card =
          Fintype.card (Fin α.numVerts) := by
        rw [Finset.card_pair h.1, Fintype.card_fin, hV2]
      have hmem : v ∈ ({u, w} : Finset (Fin α.numVerts)) := by
        rw [Finset.eq_univ_of_card _ hcard_pair]; exact Finset.mem_univ v
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hrem1_zero : (α.edges1.erase s(u, w)).erase s(u, w) = 0 := by
      ext e
      rw [Multiset.count_zero]
      by_contra hpos
      have he1 : e ∈ α.edges1 :=
        Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos)))
      induction e using Sym2.ind with | _ a b =>
      have hEq : s(a, b) = s(u, w) := by
        rcases hall_uw a with rfl | rfl
        · exact h.2.2.1 _ he1 (Or.inl (Sym2.mem_mk_left _ _))
        · exact h.2.2.1 _ he1 (Or.inr (Sym2.mem_mk_left _ _))
      rw [hEq, Multiset.count_erase_self, Multiset.count_erase_self, h.2.1] at hpos
      exact hpos rfl
    have he2_zero : α.edges2 = 0 := by
      ext e
      rw [Multiset.count_zero]
      by_contra hpos
      have he2 : e ∈ α.edges2 := Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos)
      induction e using Sym2.ind with | _ a b =>
      rcases hall_uw a with rfl | rfl
      · exact (h.2.2.2 _ he2).1 (Sym2.mem_mk_left _ _)
      · exact (h.2.2.2 _ he2).2 (Sym2.mem_mk_left _ _)
    have hI2 : α.isolatedSet.card = 2 := by
      have : α.isolatedSet = {u, w} := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun _ ↦ hall_uw v, fun hv ↦ by rcases hv with rfl | rfl <;> assumption⟩
      rw [this, Finset.card_pair h.1]
    have hE2 : α.edgeWeight = 2 := by
      dsimp only [edgeWeight_eq]; rw [h1_split, hrem1_zero, he2_zero]; simp
    have h0_V : α₀.numVerts = 0 := by dsimp only [α₀]; omega
    have h0_E : α₀.edgeWeight = 0 := by
      dsimp only [edgeWeight_eq, α₀, removeIsolatedDoubleEdge_edges1,
        removeIsolatedDoubleEdge_edges2]
      simp [hne]
    have h0_I : α₀.isolatedSet.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x; exfalso; have := x.2; omega
    change (α₀.numVerts : ℤ) - (α₀.edgeWeight : ℤ) + (α₀.isolatedSet.card : ℤ) =
      (α.numVerts : ℤ) - (α.edgeWeight : ℤ) + (α.isolatedSet.card : ℤ) - 2
    omega

/-! ### Section 3: Iterated Reduction of Order-1 Scalar Diagrams to Forests -/

/-- **Iterated double-edge reduction for order-1 scalar diagrams**
(`app-scalars.tex`, `results-statement.tex:191-193`): every order-1 scalar diagram $\alpha$ with
$c$ connected components ($c_I$ of which are isolated) scaled by $n^{-(c + c_I)/2}$ is
$\simeq_\infty$-equivalent to $n^{-c'/2} Z_\rho$ for a forest $\rho$ with $c' = c - c_I$ tree
components (and zero isolated components). -/
theorem eqInf_forest_of_orderOne (α : ScalarDiagram)
    (hord : α.combExponent = (α.numComponents + α.numIsolatedComponents : ℤ)) :
    ∃ ρ : ScalarDiagram, ρ.IsForest ∧
      ρ.numComponents = α.numComponents - α.numIsolatedComponents ∧
      ScalarDiagramEqInf
        (fun n A ↦ (n : ℝ) ^ (-((α.numComponents + α.numIsolatedComponents : ℕ) : ℝ) / 2) *
          α.evalScalar A)
        (fun n A ↦ (n : ℝ) ^ (-(ρ.numComponents : ℝ) / 2) * ρ.evalScalar A) := by
  suffices h : ∀ k : ℕ, ∀ β : ScalarDiagram, β.numVerts = k →
      β.combExponent = (β.numComponents + β.numIsolatedComponents : ℤ) →
      ∃ ρ : ScalarDiagram, ρ.IsForest ∧
        ρ.numComponents = β.numComponents - β.numIsolatedComponents ∧
        ScalarDiagramEqInf
          (fun n A ↦ (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
            β.evalScalar A)
          (fun n A ↦ (n : ℝ) ^ (-(ρ.numComponents : ℝ) / 2) * ρ.evalScalar A) from
    h α.numVerts α rfl hord
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hk hβ_exp
    by_cases hbase : β.IsForest ∧ β.numIsolatedComponents = 0
    · refine ⟨β, hbase.1, by omega, ?_⟩
      simp only [hbase.2, add_zero]
      exact ScalarDiagramEqInf.refl _
    · have hcond : β.IsOrderOneConditions :=
        (ScalarDiagram.combExponent_eq_components_iff β).mp hβ_exp
      rcases exists_hanging_or_isolated_of_orderOne hcond hbase with
        ⟨u, w, hhang⟩ | ⟨u, w, hiso⟩
      · let β₀ := β.removeHangingDoubleEdge u w hhang
        have hnum : β₀.numVerts < k := by
          have h1 := β.removeHangingDoubleEdge_numVerts hhang
          have hpos : 0 < β.numVerts := by
            have : 1 < β.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, hhang.1⟩
            omega
          dsimp only [β₀] at h1 ⊢; omega
        have hc : β₀.numComponents = β.numComponents :=
          β.removeHangingDoubleEdge_numComponents hhang
        have hcI : β₀.numIsolatedComponents = β.numIsolatedComponents :=
          β.removeHangingDoubleEdge_numIsolatedComponents hhang
        have hβ₀_exp : β₀.combExponent = (β₀.numComponents + β₀.numIsolatedComponents : ℤ) := by
          dsimp only [combExponent_eq, β₀] at *
          have hV := β.removeHangingDoubleEdge_numVerts hhang
          have hE := β.removeHangingDoubleEdge_edgeWeight hhang
          have hI := β.removeHangingDoubleEdge_isolatedSet_card hhang
          omega
        obtain ⟨ρ, hρ_for, hρ_c, hρ_eq⟩ := ih β₀.numVerts hnum β₀ rfl hβ₀_exp
        refine ⟨ρ, hρ_for, by omega, ?_⟩
        have hstep : ScalarDiagramEqInf
            (fun n A ↦ (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β.evalScalar A)
            (fun n A ↦ (n : ℝ) ^ (-((β₀.numComponents + β₀.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β₀.evalScalar A) := by
          rw [hc, hcI]
          have hord1 : IsCombOrderAtMostOneScalarTerm
              (fun n ↦ (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2))
              β :=
            ⟨β.numComponents + β.numIsolatedComponents,
              coeffDecayHalf_pow_neg_half _, by omega⟩
          exact β.remove_double_edge_eqInf hord1 hhang
        exact ScalarDiagramEqInf.trans hstep hρ_eq
      · let β₀ := β.removeIsolatedDoubleEdge u w hiso
        have h2le : 2 ≤ β.numVerts := by
          have : 1 < β.numVerts := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, w, hiso.1⟩
          omega
        have hnum : β₀.numVerts < k := by dsimp only [β₀]; omega
        have hc : β₀.numComponents + 1 = β.numComponents :=
          β.removeIsolatedDoubleEdge_numComponents hiso
        have hcI : β₀.numIsolatedComponents + 1 = β.numIsolatedComponents :=
          β.removeIsolatedDoubleEdge_numIsolatedComponents hiso
        have hβ₀_exp : β₀.combExponent = (β₀.numComponents + β₀.numIsolatedComponents : ℤ) := by
          have hexp := β.removeIsolatedDoubleEdge_combExponent hiso
          change β₀.combExponent = β.combExponent - 2 at hexp
          omega
        obtain ⟨ρ, hρ_for, hρ_c, hρ_eq⟩ := ih β₀.numVerts hnum β₀ rfl hβ₀_exp
        refine ⟨ρ, hρ_for, by omega, ?_⟩
        let m₀ : ℕ := β₀.numComponents + β₀.numIsolatedComponents
        have hm_eq : β.numComponents + β.numIsolatedComponents = m₀ + 2 := by
          dsimp only [m₀]; omega
        have hstep_raw : ScalarDiagramEqInf
            (fun n A ↦ ((n : ℝ) ^ (-(m₀ : ℝ) / 2) * (n : ℝ)⁻¹) * β.evalScalar A)
            (fun n A ↦ (n : ℝ) ^ (-(m₀ : ℝ) / 2) * β₀.evalScalar A) :=
          β.remove_isolated_double_edge_eqInf
            ⟨m₀, coeffDecayHalf_pow_neg_half m₀, by omega⟩ hiso
        have hstep : ScalarDiagramEqInf
            (fun n A ↦ (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β.evalScalar A)
            (fun n A ↦ (n : ℝ) ^ (-((β₀.numComponents + β₀.numIsolatedComponents : ℕ) : ℝ) / 2) *
              β₀.evalScalar A) := by
          obtain ⟨L, hL, heq⟩ := hstep_raw
          refine ⟨L, hL, fun n hn A hA ↦ ?_⟩
          dsimp only
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hpow : (n : ℝ) ^ (-((β.numComponents + β.numIsolatedComponents : ℕ) : ℝ) / 2) =
              (n : ℝ) ^ (-(m₀ : ℝ) / 2) * (n : ℝ)⁻¹ := by
            rw [hm_eq, Nat.cast_add, Nat.cast_ofNat]
            have hexp : (-((m₀ : ℝ) + 2) / 2) = (-(m₀ : ℝ) / 2) + (-1 : ℝ) := by ring
            rw [hexp, Real.rpow_add hpos, Real.rpow_neg_one]
          rw [hpow]
          exact heq n hn A hA
        exact ScalarDiagramEqInf.trans hstep hρ_eq

end ScalarDiagram

end Papers.arxiv_2404_07881
