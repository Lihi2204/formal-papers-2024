module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.ElementarySubhypergraphDefs
public import Papers.arxiv_2411_07214.ElementarySubhypergraphErrata

/-!
# Elementary $q$-Subhypergraphs, Determinant, and Spectral Girth

Formalizes Lemma 6.1 and Theorems 6.1--6.3 of Section 6 in R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), over
`MultiHypergraph V E`, re-exporting `ElementarySubhypergraphDefs` and
`ElementarySubhypergraphErrata`:

- **Lemma 6.1**: `sachsElemSubgraphsEquivElementarySubhypergraphs` (`t : ℕ`, bijection from
  `SimpleGraph.SachsSubgraph (assocGraph H) t` to sharp elementary `t`-subhypergraphs, preserving
  cycle count and edge count).
- **Theorems 6.1--6.2**: `det_unifiedMatrix_eq_sum_elementarySubhypergraphs`,
  `unifiedCharpolyCoeff_eq_sum_elementarySubhypergraphs`, `unifiedCharpolyCoeff_one_eq_zero`.
- **Theorem 6.3(i)--(ii)**: `oddExactGirth_eq_iInf_unifiedCharpolyCoeff_ne_zero`,
  `card_exactCyclesOfLength_oddExactGirth_eq_neg_coeff_div_two`,
  `evenPartitionSubhypergraphCount`, `exactCycleGap`,
  `exactCycleGap_eq_sachsCycleGap_assocGraph`, `exactGirth_eq_iInf_exactCycleGap_ne_zero`,
  `card_exactCyclesOfLength_exactGirth_eq_neg_gap_div_two`.

All results are proved under standard Lean axioms (`Part1.tex`, lines 483--585; see
`ElementarySubhypergraphErrata.lean` for Section 6 source discrepancies).
-/

public section

open scoped Finset BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_07214

/-! ### 3. Lemma 6.1: Bijection Between Elementary Subgraphs of $G_H$ and Elementary
$q$-Subhypergraphs of $H$ -/

section Lemma6_1

variable {V E : Type*}

private lemma biUnion_toFinset_image_sym2_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (c : Finset (Sym2 α)) :
    (c.image (Sym2.map f)).biUnion Sym2.toFinset = (c.biUnion Sym2.toFinset).image f := by
  ext b; simp only [Finset.mem_biUnion, Finset.mem_image, Sym2.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hbp⟩
    induction p using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hbp
      exact hbp.elim (fun h ↦ ⟨x, ⟨s(x, y), hp, Sym2.mem_mk_left x y⟩, h.symm⟩)
        (fun h ↦ ⟨y, ⟨s(x, y), hp, Sym2.mem_mk_right x y⟩, h.symm⟩)
  · rintro ⟨a, ⟨p, hp, hap⟩, rfl⟩
    refine ⟨Sym2.map f p, ⟨p, hp, rfl⟩, ?_⟩
    induction p using Sym2.ind with | _ x y =>
      simp only [Sym2.mem_iff] at hap; rcases hap with rfl | rfl <;> simp

private noncomputable def liftCycleEdgeSet {H : MultiHypergraph V E}
    (c : Finset (Sym2 (unifiedIndex H))) : Finset (Sym2 (Finset V)) :=
  @Finset.image (Sym2 (unifiedIndex H)) (Sym2 (Finset V)) (Classical.decEq _)
    (Sym2.map Subtype.val) c

private lemma liftCycleEdgeSet_def {H : MultiHypergraph V E}
    (c : Finset (Sym2 (unifiedIndex H))) :
    liftCycleEdgeSet c = @Finset.image (Sym2 (unifiedIndex H)) (Sym2 (Finset V))
      (Classical.decEq _) (Sym2.map Subtype.val) c := by rfl

private lemma liftCycleEdgeSet_inj {H : MultiHypergraph V E} :
    Function.Injective (liftCycleEdgeSet (H := H)) := by
  classical
  intro c₁ c₂ heq
  rw [liftCycleEdgeSet_def, liftCycleEdgeSet_def,
    Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance] at heq
  exact Finset.image_injective (Sym2.map.injective Subtype.coe_injective) heq

private noncomputable def liftEdgePart {H : MultiHypergraph V E}
    (p : Sym2 (unifiedIndex H)) : Finset (Finset V) :=
  let _ := Classical.decEq (Finset V); (p.map Subtype.val).toFinset

private lemma mem_liftEdgePart_iff {H : MultiHypergraph V E} {p : Sym2 (unifiedIndex H)}
    {S : Finset V} : S ∈ liftEdgePart p ↔ ∃ A ∈ p, A.1 = S := by
  classical
  rw [liftEdgePart, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance, Sym2.mem_toFinset]
  exact p.ind (fun A B ↦ by simp [Sym2.mem_iff, eq_comm])

private lemma liftEdgePart_pair {H : MultiHypergraph V E} (A B : unifiedIndex H) :
    let _ := Classical.decEq (Finset V); liftEdgePart s(A, B) = {A.1, B.1} := by
  classical
  rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  ext S; rw [mem_liftEdgePart_iff]; simp [Sym2.mem_iff, eq_comm]

private lemma liftEdgePart_injOn_not_isDiag {H : MultiHypergraph V E} :
    Set.InjOn (liftEdgePart (H := H)) {p : Sym2 (unifiedIndex H) | ¬ p.IsDiag} := by
  classical
  intro p₁ hp₁ p₂ hp₂ heq
  induction p₁ using Sym2.ind with | _ A₁ B₁ =>
  induction p₂ using Sym2.ind with | _ A₂ B₂ =>
  rw [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff] at hp₁ hp₂
  have hm : ∀ (X : unifiedIndex H), X.1 ∈ liftEdgePart s(A₂, B₂) → X = A₂ ∨ X = B₂ :=
    fun X hx ↦ let ⟨_, hX, hEq⟩ := mem_liftEdgePart_iff.mp hx
      (Sym2.mem_iff.mp hX).elim (fun h ↦ Or.inl (Subtype.ext (h ▸ hEq).symm))
        (fun h ↦ Or.inr (Subtype.ext (h ▸ hEq).symm))
  rcases hm A₁ (heq ▸ mem_liftEdgePart_iff.mpr ⟨A₁, Sym2.mem_mk_left A₁ B₁, rfl⟩) with rfl | rfl <;>
    rcases hm B₁ (heq ▸ mem_liftEdgePart_iff.mpr ⟨B₁, Sym2.mem_mk_right A₁ B₁, rfl⟩) with
      rfl | rfl <;> first | rfl | exact Sym2.eq_swap | exact (hp₁ rfl).elim

private lemma mem_liftCycleEdgeSet_biUnion_toFinset_iff {H : MultiHypergraph V E}
    [DecidableEq (Finset V)] [DecidableEq (unifiedIndex H)]
    {c : Finset (Sym2 (unifiedIndex H))} {S : Finset V} :
    S ∈ (liftCycleEdgeSet c).biUnion Sym2.toFinset ↔
      ∃ A ∈ c.biUnion Sym2.toFinset, A.1 = S := by
  rw [liftCycleEdgeSet_def,
    Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
    biUnion_toFinset_image_sym2_map, Finset.mem_image]

private lemma exists_liftEdgePart_of_mem_edgeParts {H : MultiHypergraph V E} {q : ℕ}
    {X : ElementarySubhypergraph V E} (hX : IsElementarySubhypergraph H q X)
    {T : Finset (Finset V)} (hT : T ∈ X.edgeParts) :
    ∃ p : Sym2 (unifiedIndex H), ¬ p.IsDiag ∧ liftEdgePart p = T := by
  classical
  have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
  have hsub' := isSubhypergraph_iff.mp hl.1
  obtain ⟨e, he, hTp⟩ := hl.2.2.2.1 T hT
  rcases mem_twoPartitions_iff.mp hTp with ⟨A, B, hAne, hBne, hd, hu, rfl⟩
  rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hu
  have heH : e ∈ H.edges := hsub'.2.1 he; rw [hsub'.2.2 _ he] at hu
  have hsub : ∀ {P Q : Finset V}, Q.Nonempty → Disjoint P Q → P ∪ Q = H.inc e → P ⊂ H.inc e :=
    fun {P Q} ⟨x, hx⟩ hd' hu' ↦ Finset.ssubset_iff_subset_ne.mpr ⟨hu' ▸ Finset.subset_union_left,
      fun heq ↦ Finset.disjoint_left.mp hd'
        (by rw [heq, ← hu']; exact Finset.subset_union_right hx) hx⟩
  let A' : unifiedIndex H := ⟨A, mem_unifiedIndex_iff.mpr (Or.inr ⟨e, heH, hAne, hsub hBne hd hu⟩)⟩
  let B' : unifiedIndex H := ⟨B, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e, heH, hBne, hsub hAne hd.symm (Finset.union_comm A B ▸ hu)⟩)⟩
  have hne : A' ≠ B' := fun h ↦ let ⟨a, ha⟩ := hAne
    have hAB : A = B := congrArg Subtype.val h
    Finset.disjoint_left.mp hd ha (hAB ▸ ha)
  refine ⟨s(A', B'), Sym2.mk_isDiag_iff.not.mpr hne, ?_⟩
  rw [liftEdgePart_pair A' B', Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]

private noncomputable def realizedHyperedges (H : MultiHypergraph V E)
    [DecidableEq (unifiedIndex H)] {t : ℕ}
    (U : SimpleGraph.SachsSubgraph (assocGraph H) t) : Finset E :=
  let _ := Classical.decEq V
  @Finset.filter E (fun e ↦
    (∃ p ∈ U.edges, ∃ A B : unifiedIndex H, p = s(A, B) ∧ A.1 ∪ B.1 = H.inc e) ∨
      (∃ γ ∈ U.cycles, ∃ p ∈ γ.edges,
        ∃ A B : unifiedIndex H, p = s(A, B) ∧ A.1 ∪ B.1 = H.inc e))
    (Classical.decPred _) H.edges

private lemma mem_realizedHyperedges_iff [DecidableEq V] {H : MultiHypergraph V E}
    [DecidableEq (unifiedIndex H)] {t : ℕ}
    {U : SimpleGraph.SachsSubgraph (assocGraph H) t} {e : E} :
    e ∈ realizedHyperedges H U ↔ e ∈ H.edges ∧
      ((∃ p ∈ U.edges, ∃ A B : unifiedIndex H, p = s(A, B) ∧ A.1 ∪ B.1 = H.inc e) ∨
        (∃ γ ∈ U.cycles, ∃ p ∈ γ.edges,
          ∃ A B : unifiedIndex H, p = s(A, B) ∧ A.1 ∪ B.1 = H.inc e)) := by
  classical
  rw [realizedHyperedges, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_filter]

private noncomputable def sachsToElem (H : MultiHypergraph V E)
    [DecidableEq (unifiedIndex H)] {t : ℕ}
    (U : SimpleGraph.SachsSubgraph (assocGraph H) t) : ElementarySubhypergraph V E :=
  let _ := Classical.decEq (Sym2 (Finset V))
  let _ := Classical.decEq (Finset (Sym2 (Finset V))); let _ := Classical.decEq (Finset (Finset V))
  ⟨edgeRestrict H (realizedHyperedges H U),
    U.cycles.image (fun γ ↦ liftCycleEdgeSet γ.edges),
    U.edges.image liftEdgePart⟩

private noncomputable def elemToEdges (H : MultiHypergraph V E)
    (X : ElementarySubhypergraph V E) : Finset (Sym2 (unifiedIndex H)) :=
  @Finset.filter _ (fun p ↦ ¬ p.IsDiag ∧ liftEdgePart p ∈ X.edgeParts)
    (Classical.decPred _) Finset.univ

private noncomputable def elemToCycles (H : MultiHypergraph V E)
    (X : ElementarySubhypergraph V E) : Finset (SimpleGraph.SimpleCycle (assocGraph H)) :=
  @Finset.filter _ (fun γ : SimpleGraph.SimpleCycle (assocGraph H) ↦
      liftCycleEdgeSet γ.edges ∈ X.cycles)
    (Classical.decPred _) (assocGraph H).allSimpleCycles

private lemma mem_elemToEdges_iff {H : MultiHypergraph V E}
    {X : ElementarySubhypergraph V E} {p : Sym2 (unifiedIndex H)} :
    p ∈ elemToEdges H X ↔ ¬ p.IsDiag ∧ liftEdgePart p ∈ X.edgeParts := by
  classical
  change p ∈ @Finset.filter _ _ (Classical.decPred _) Finset.univ ↔ _
  rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private lemma mem_elemToCycles_iff {H : MultiHypergraph V E}
    {X : ElementarySubhypergraph V E} {γ : SimpleGraph.SimpleCycle (assocGraph H)} :
    γ ∈ elemToCycles H X ↔ liftCycleEdgeSet γ.edges ∈ X.cycles := by
  classical
  change γ ∈ @Finset.filter _ _ (Classical.decPred _) (assocGraph H).allSimpleCycles ↔ _
  rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨SimpleGraph.mem_allSimpleCycles _ _, h⟩⟩

private lemma walk_lift_exactWalk {H H' : MultiHypergraph V E} (c : Finset (Sym2 (unifiedIndex H)))
    (hstep : ∀ {A B : unifiedIndex H}, (assocGraph H).Adj A B → s(A, B) ∈ c →
      ∃ (A' B' : unifiedIndex H') (e : E) (_ : e ∈ H'.edges) (_ : Disjoint A'.1 B'.1),
        A'.1 = A.1 ∧ B'.1 = B.1 ∧ (let _ := Classical.decEq V; A'.1 ∪ B'.1) = H'.inc e) :
    ∀ {A B : unifiedIndex H} (q : (assocGraph H).Walk A B), (∀ p ∈ q.edges, p ∈ c) →
      ∀ (A' B' : unifiedIndex H'), A'.1 = A.1 → B'.1 = B.1 →
      ∃ w' : ExactWalk H' A' B', w'.parts.map Subtype.val = q.support.map Subtype.val ∧
          w'.partPairs.map (Sym2.map Subtype.val) = q.edges.map (Sym2.map Subtype.val) := by
  intro A B q; induction q with
  | nil =>
    intro _ A' B' hA hB; have hAB : A' = B' := Subtype.ext (hA.trans hB.symm)
    subst hAB; exact ⟨.nil, by simp [hA], rfl⟩
  | @cons A X B hadj rest ih =>
    intro hq A' B' hA hB
    obtain ⟨A₁, X₁, e, heH', hd, hA₁, hX₁, hu⟩ := hstep hadj (hq _ List.mem_cons_self)
    have hAA : A' = A₁ := Subtype.ext (hA.trans hA₁.symm); subst hAA
    obtain ⟨rest', hsup, hedg⟩ := ih (fun p hp ↦ hq p (List.mem_cons_of_mem _ hp)) X₁ B' hX₁ hB
    exact ⟨ExactWalk.cons e heH' hd hu rest',
      by simpa [ExactWalk.parts_cons, hA₁] using hsup,
      by simpa [ExactWalk.partPairs_cons, hA₁, hX₁] using hedg⟩

private lemma cycle_lift_isExactCycleSet {H H' : MultiHypergraph V E}
    {c : Finset (Sym2 (unifiedIndex H))} (hc : (assocGraph H).IsSimpleCycleEdgeSet c)
    (hstep : ∀ {A B : unifiedIndex H}, (assocGraph H).Adj A B → s(A, B) ∈ c →
      ∃ (A' B' : unifiedIndex H') (e : E) (_ : e ∈ H'.edges) (_ : Disjoint A'.1 B'.1),
        A'.1 = A.1 ∧ B'.1 = B.1 ∧ (let _ := Classical.decEq V; A'.1 ∪ B'.1) = H'.inc e) :
    IsExactCycleSet H' (liftCycleEdgeSet c) := by
  classical
  obtain ⟨S₀, wG, hwG, hmemG⟩ := hc
  have hex_S₀ : S₀.1 ∈ unifiedIndex H' := match wG with
    | .nil => absurd hwG.ne_nil (by simp)
    | .cons hadj₀ _ =>
      let ⟨A', _, _, _, _, hA', _⟩ := hstep hadj₀ ((hmemG _).mpr List.mem_cons_self)
      hA' ▸ A'.2
  let S₀' : unifiedIndex H' := ⟨S₀.1, hex_S₀⟩
  obtain ⟨w', hsup', hedg'⟩ :=
    walk_lift_exactWalk c hstep wG (fun p hp ↦ (hmemG p).mpr hp) S₀' S₀' rfl rfl
  have hw'_cyc : w'.IsExactCycle := by
    rw [ExactWalk.isExactCycle_iff_three_le_length_and_nodup_tail]
    refine ⟨?_, ?_⟩
    · have hlen : w'.length = wG.length := by simpa using congrArg List.length hedg'
      exact hlen ▸ hwG.three_le_length
    · have hmap_tail : w'.parts.tail.map Subtype.val = wG.support.tail.map Subtype.val := by
        rw [List.map_tail, hsup', List.map_tail]
      exact List.Nodup.of_map Subtype.val (hmap_tail ▸ hwG.support_nodup.map Subtype.coe_injective)
  let γ' : ExactCycle H' := ⟨w'.partPairs.toFinset, S₀', w', hw'_cyc, fun _ ↦ List.mem_toFinset⟩
  rw [isExactCycleSet_def]
  refine ⟨γ', ?_⟩
  rw [liftCycleEdgeSet_def, Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance]
  ext p; rw [Finset.mem_image, Finset.mem_image]
  have hmem_pair : ∀ q : Sym2 (Finset V), q ∈ w'.partPairs.map (Sym2.map Subtype.val) ↔
      q ∈ wG.edges.map (Sym2.map Subtype.val) := fun _ ↦ by rw [hedg']
  rw [ExactCycle.partPairSet_def]
  simp only [γ', List.mem_toFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact List.mem_map.mp ((hmem_pair _).mpr (List.mem_map.mpr ⟨x, (hmemG x).mp hx, rfl⟩))
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp ((hmem_pair _).mp (List.mem_map.mpr ⟨y, hy, rfl⟩))
    exact ⟨x, (hmemG x).mpr hx, hxEq⟩

private lemma isElementarySubhypergraph_sachsToElem {H : MultiHypergraph V E}
    [DecidableEq (unifiedIndex H)] {t : ℕ}
    (U : SimpleGraph.SachsSubgraph (assocGraph H) t) :
    IsElementarySubhypergraph H t (sachsToElem H U) := by
  classical
  let E' := realizedHyperedges H U; let H' := edgeRestrict H E'
  have hadj_mem : ∀ {p : Sym2 (unifiedIndex H)}, (p ∈ U.edges ∨ ∃ γ ∈ U.cycles, p ∈ γ.edges) →
      ∃ A B : unifiedIndex H, p = s(A, B) ∧ Disjoint A.1 B.1 ∧
        ∃ e ∈ H'.edges, A.1 ∪ B.1 = H'.inc e := fun {p} hp ↦ by
    have hadj_p := hp.elim (fun hpe ↦ U.mem_edgeSet hpe)
      (fun ⟨γ, _, hpc⟩ ↦ γ.edges_subset_edgeSet hpc)
    induction p using Sym2.ind with | _ A B =>
      have hadj' : (assocGraph H).Adj A B := hadj_p
      rw [assocGraph_adj_iff, partAdj_iff,
        Subsingleton.elim (Classical.decEq V) inferInstance] at hadj'
      obtain ⟨e, he, hinc⟩ := mem_distinctEdges_iff.mp
        (mem_distinctEdges_iff_edgeMult_pos.mpr hadj'.2.2.2)
      have heH' : e ∈ H'.edges := mem_edgeRestrict_edges_iff.mpr ⟨mem_realizedHyperedges_iff.mpr
        ⟨he, hp.elim (fun hpe ↦ Or.inl ⟨s(A, B), hpe, A, B, rfl, hinc.symm⟩)
          (fun ⟨γ, hγ, hpc⟩ ↦ Or.inr ⟨γ, hγ, s(A, B), hpc, A, B, rfl, hinc.symm⟩)⟩, he⟩
      exact ⟨A, B, rfl, hadj'.2.2.1, e, heH', by rw [edgeRestrict_inc_of_mem heH', hinc]⟩
  have hstep_cycle : ∀ γ ∈ U.cycles, ∀ {A B : unifiedIndex H}, (assocGraph H).Adj A B →
      s(A, B) ∈ γ.edges → ∃ (A' B' : unifiedIndex H') (e : E) (_ : e ∈ H'.edges)
        (_ : Disjoint A'.1 B'.1), A'.1 = A.1 ∧ B'.1 = B.1 ∧
          (let _ := Classical.decEq V; A'.1 ∪ B'.1) = H'.inc e := fun γ hγ A B _ hmem ↦ by
    obtain ⟨X, Y, hXY, hd, e, heH', hinc⟩ := hadj_mem (Or.inr ⟨γ, hγ, hmem⟩)
    have hSneA := nonempty_of_mem_unifiedIndex A.2
    have hSneB := nonempty_of_mem_unifiedIndex B.2
    have hAB_eq : A.1 ∪ B.1 = H'.inc e ∧ Disjoint A.1 B.1 :=
      (Sym2.eq_iff.mp hXY).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨hinc, hd⟩)
        (fun ⟨h1, h2⟩ ↦ by subst h1 h2; rw [Finset.union_comm]; exact ⟨hinc, hd.symm⟩)
    have hsub : ∀ {P Q : Finset V}, Q.Nonempty → Disjoint P Q → P ∪ Q = H'.inc e → P ⊂ H'.inc e :=
      fun {P Q} ⟨x, hx⟩ hd' hu' ↦ Finset.ssubset_iff_subset_ne.mpr ⟨hu' ▸ Finset.subset_union_left,
        fun heq ↦ Finset.disjoint_left.mp hd'
          (by rw [heq, ← hu']; exact Finset.subset_union_right hx) hx⟩
    refine ⟨⟨A.1, mem_unifiedIndex_iff.mpr (Or.inr ⟨e, heH', hSneA,
        hsub hSneB hAB_eq.2 hAB_eq.1⟩)⟩,
      ⟨B.1, mem_unifiedIndex_iff.mpr (Or.inr ⟨e, heH', hSneB,
        hsub hSneA hAB_eq.2.symm (Finset.union_comm A.1 B.1 ▸ hAB_eq.1)⟩)⟩,
      e, heH', hAB_eq.2, rfl, rfl, ?_⟩
    rw [Subsingleton.elim (Classical.decEq V) inferInstance]; exact hAB_eq.1
  have hcyc_eq : (sachsToElem H U).cycles =
      U.cycles.image (fun γ ↦ liftCycleEdgeSet γ.edges) := by
    change @Finset.image _ _ (Classical.decEq _) (fun γ ↦ liftCycleEdgeSet γ.edges) U.cycles = _
    rw [Subsingleton.elim (Classical.decEq (Finset (Sym2 (Finset V)))) inferInstance]
  have hedge_eq : (sachsToElem H U).edgeParts = U.edges.image liftEdgePart := by
    change @Finset.image _ _ (Classical.decEq _) liftEdgePart U.edges = _
    rw [Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance]
  rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
  refine ⟨⟨isSubhypergraph_edgeRestrict H E', fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_,
      fun T hT ↦ ?_, ?_, fun T hT ↦ ?_, fun T₁ hT₁ T₂ hT₂ hne ↦ ?_⟩,
    fun e he ↦ ?_, edgeRestrict_verts_eq_biUnion_inc H E'⟩
  · rcases Finset.mem_image.mp (hcyc_eq ▸ hC) with ⟨γ, hγ, rfl⟩
    exact cycle_lift_isExactCycleSet γ.isSimpleCycleEdgeSet (hstep_cycle γ hγ)
  · rcases Finset.mem_image.mp (hcyc_eq ▸ hC₁) with ⟨γ₁, hγ₁, rfl⟩
    rcases Finset.mem_image.mp (hcyc_eq ▸ hC₂) with ⟨γ₂, hγ₂, rfl⟩
    rw [Finset.disjoint_left]; intro S hS₁ hS₂
    rw [mem_liftCycleEdgeSet_biUnion_toFinset_iff] at hS₁ hS₂
    rcases hS₁ with ⟨A₁, hA₁, rfl⟩; rcases hS₂ with ⟨A₂, hA₂, hAeq⟩
    have hdisj := U.disjoint_cycles hγ₁ hγ₂ (fun h ↦ hne (h ▸ rfl))
    rw [SimpleGraph.SimpleCycle.verts_def, SimpleGraph.SimpleCycle.verts_def] at hdisj
    exact Finset.disjoint_left.mp hdisj hA₁ (Subtype.ext hAeq.symm ▸ hA₂)
  · rcases Finset.mem_image.mp (hedge_eq ▸ hT) with ⟨p, hp, rfl⟩
    obtain ⟨A, B, rfl, hd, e, heH', hu⟩ := hadj_mem (Or.inl hp)
    rw [liftEdgePart_pair, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
    exact ⟨e, heH', mem_twoPartitions_iff_disjoint_union.mpr
      ⟨nonempty_of_mem_unifiedIndex A.2, nonempty_of_mem_unifiedIndex B.2, hd, hu⟩⟩
  · rw [hcyc_eq, hedge_eq, Finset.sum_image (fun γ₁ _ γ₂ _ h ↦
      SimpleGraph.SimpleCycle.ext (liftCycleEdgeSet_inj h))]
    have hsumC : ∑ γ ∈ U.cycles, #(liftCycleEdgeSet γ.edges) = ∑ γ ∈ U.cycles, γ.length :=
      Finset.sum_congr rfl fun γ _ ↦ by
        rw [liftCycleEdgeSet_def,
          Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
          Finset.card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective),
          SimpleGraph.SimpleCycle.length_def]
    have hcardE : #(U.edges.image liftEdgePart) = #U.edges :=
      Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ ↦ liftEdgePart_injOn_not_isDiag
        ((assocGraph H).not_isDiag_of_mem_edgeSet (U.mem_edgeSet hp₁))
        ((assocGraph H).not_isDiag_of_mem_edgeSet (U.mem_edgeSet hp₂))
    rw [hsumC, hcardE, add_comm]; exact U.card_verts_eq
  · rcases Finset.mem_image.mp (hedge_eq ▸ hT) with ⟨p, hp, rfl⟩
    rw [Finset.disjoint_left]; intro S hSc hSp
    rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff, hcyc_eq] at hSc
    rcases hSc with ⟨C, hC, q, hq, hSq⟩; rcases Finset.mem_image.mp hC with ⟨γ, hγ, rfl⟩
    rw [liftCycleEdgeSet_def, Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
      Finset.mem_image] at hq
    rcases hq with ⟨q', hq', rfl⟩; rcases mem_liftEdgePart_iff.mp hSp with ⟨A, hAp, rfl⟩
    have hAq' : A ∈ q' := q'.ind (fun X Y h ↦ by
      simp only [Sym2.map_mk, Sym2.mem_iff] at h
      exact h.elim (fun e ↦ (Subtype.ext e) ▸ Sym2.mem_mk_left X Y)
        (fun e ↦ (Subtype.ext e) ▸ Sym2.mem_mk_right X Y)) hSq
    have hdisj := U.disjoint_edges_cycles hp hγ
    rw [SimpleGraph.SimpleCycle.verts_def] at hdisj
    exact Finset.disjoint_left.mp hdisj
      (Sym2.mem_toFinset.mpr hAp) (Finset.mem_biUnion.mpr ⟨q', hq', Sym2.mem_toFinset.mpr hAq'⟩)
  · rcases Finset.mem_image.mp (hedge_eq ▸ hT₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (hedge_eq ▸ hT₂) with ⟨p₂, hp₂, rfl⟩
    rw [Finset.disjoint_left]; intro S hS₁ hS₂
    rcases mem_liftEdgePart_iff.mp hS₁ with ⟨A₁, hA₁, rfl⟩
    rcases mem_liftEdgePart_iff.mp hS₂ with ⟨A₂, hA₂, hAeq⟩
    exact Finset.disjoint_left.mp (U.disjoint_edges hp₁ hp₂ (fun h ↦ hne (h ▸ rfl)))
      (Sym2.mem_toFinset.mpr hA₁) (Sym2.mem_toFinset.mpr (Subtype.ext hAeq.symm ▸ hA₂))
  · change e ∈ H'.edges at he
    have he' := mem_realizedHyperedges_iff.mp (mem_edgeRestrict_edges_iff.mp he).1
    rw [show (sachsToElem H U).sub.inc e = H.inc e from edgeRestrict_inc_of_mem he]
    rcases he'.2 with ⟨p, hp, A, B, rfl, hinc⟩ | ⟨γ, hγ, p, hp, A, B, rfl, hinc⟩
    · right; refine ⟨liftEdgePart s(A, B), hedge_eq ▸ Finset.mem_image_of_mem _ hp, ?_⟩
      rw [liftEdgePart_pair, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
      have hadj : (assocGraph H).Adj A B := U.mem_edgeSet hp
      rw [assocGraph_adj_iff, partAdj_iff,
        Subsingleton.elim (Classical.decEq V) inferInstance] at hadj
      exact mem_twoPartitions_iff_disjoint_union.mpr
        ⟨nonempty_of_mem_unifiedIndex A.2, nonempty_of_mem_unifiedIndex B.2, hadj.2.2.1, hinc⟩
    · left; refine ⟨liftCycleEdgeSet γ.edges, hcyc_eq ▸ Finset.mem_image_of_mem _ hγ,
        Sym2.map Subtype.val s(A, B), ?_, ?_⟩
      · rw [liftCycleEdgeSet_def,
          Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance]
        exact Finset.mem_image_of_mem _ hp
      · have hto : (Sym2.map Subtype.val s(A, B)).toFinset = {A.1, B.1} := by
          ext S; simp [Sym2.mem_iff]
        rw [hto]; ext v; simp [← hinc]

private noncomputable def elemToSachs (H : MultiHypergraph V E)
    [instDec : DecidableEq (unifiedIndex H)] {t : ℕ} {X : ElementarySubhypergraph V E}
    (hX : IsElementarySubhypergraph H t X) : SimpleGraph.SachsSubgraph (assocGraph H) t where
  edges := elemToEdges H X
  cycles := elemToCycles H X
  mem_edgeSet := fun p hp ↦ by
    classical
    have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
    have hsub' := isSubhypergraph_iff.mp hl.1
    obtain ⟨e, he, hTp⟩ := hl.2.2.2.1 (liftEdgePart p) (mem_elemToEdges_iff.mp hp).2
    exact p.ind (fun A B hTp' ↦ by
      rw [liftEdgePart_pair, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance] at hTp'
      rcases mem_twoPartitions_iff_disjoint_union.mp hTp' with ⟨_, _, hd, hu⟩
      rw [hsub'.2.2 _ he] at hu
      exact assocGraph_adj_of_step (hsub'.2.1 he) hd
        (by rw [Subsingleton.elim (Classical.decEq V) inferInstance]; exact hu)) hTp
  disjoint_edges := fun p₁ hp₁ p₂ hp₂ hne ↦ by
    classical
    have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
    obtain ⟨hnd₁, hm₁⟩ := mem_elemToEdges_iff.mp hp₁
    obtain ⟨hnd₂, hm₂⟩ := mem_elemToEdges_iff.mp hp₂
    rw [Finset.disjoint_left]; intro A hA₁ hA₂
    exact Finset.disjoint_left.mp
      (hl.2.2.2.2.2.2 hm₁ hm₂ (fun h ↦ hne (liftEdgePart_injOn_not_isDiag hnd₁ hnd₂ h)))
      (mem_liftEdgePart_iff.mpr ⟨A, Sym2.mem_toFinset.mp hA₁, rfl⟩)
      (mem_liftEdgePart_iff.mpr ⟨A, Sym2.mem_toFinset.mp hA₂, rfl⟩)
  disjoint_cycles := fun γ₁ hγ₁ γ₂ hγ₂ hne ↦ by
    classical
    have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
    have h₁ := mem_elemToCycles_iff.mp hγ₁; have h₂ := mem_elemToCycles_iff.mp hγ₂
    rw [SimpleGraph.SimpleCycle.verts_def, SimpleGraph.SimpleCycle.verts_def, Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [Subsingleton.elim instDec (Classical.decEq _)] at hA₁ hA₂
    exact Finset.disjoint_left.mp (hl.2.2.1 h₁ h₂ (fun h ↦
        hne (SimpleGraph.SimpleCycle.ext (liftCycleEdgeSet_inj h))))
      ((@mem_liftCycleEdgeSet_biUnion_toFinset_iff _ _ H _
        (Classical.decEq _) _ _).mpr ⟨A, hA₁, rfl⟩)
      ((@mem_liftCycleEdgeSet_biUnion_toFinset_iff _ _ H _
        (Classical.decEq _) _ _).mpr ⟨A, hA₂, rfl⟩)
  disjoint_edges_cycles := fun p hp γ hγ ↦ by
    classical
    have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
    have hm := (mem_elemToEdges_iff.mp hp).2; have hC := mem_elemToCycles_iff.mp hγ
    rw [SimpleGraph.SimpleCycle.verts_def, Finset.disjoint_left]; intro A hAp hAc
    rw [Subsingleton.elim instDec (Classical.decEq _)] at hAc
    rcases Finset.mem_biUnion.mp ((@mem_liftCycleEdgeSet_biUnion_toFinset_iff _ _ H _
        (Classical.decEq _) _ _).mpr ⟨A, hAc, rfl⟩) with ⟨q, hq, hAq⟩
    exact Finset.disjoint_left.mp (hl.2.2.2.2.2.1 _ hm)
      (ElementarySubhypergraph.mem_cycleCoverUnion_iff.mpr
        ⟨liftCycleEdgeSet γ.edges, hC, q, hq, Sym2.mem_toFinset.mp hAq⟩)
      (mem_liftEdgePart_iff.mpr ⟨A, Sym2.mem_toFinset.mp hAp, rfl⟩)
  card_verts_eq := by
    classical
    have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
    have hC_surj : ∀ C ∈ X.cycles, ∃ γ : SimpleGraph.SimpleCycle (assocGraph H),
        liftCycleEdgeSet γ.edges = C := fun C hC ↦
      let ⟨c, hc, hCeq⟩ := (isExactCycleSet_iff_exists_simpleCycle H C).mp
        (IsExactCycleSet.of_isSubhypergraph hl.1 (hl.2.1 C hC))
      ⟨⟨c, hc⟩, hCeq.symm⟩
    have hbijC : ∑ γ ∈ elemToCycles H X, γ.length = ∑ C ∈ X.cycles, #C :=
      Finset.sum_nbij (fun γ ↦ liftCycleEdgeSet γ.edges)
        (fun γ hγ ↦ mem_elemToCycles_iff.mp hγ)
        (fun γ₁ _ γ₂ _ h ↦ SimpleGraph.SimpleCycle.ext (liftCycleEdgeSet_inj h))
        (fun C hC ↦ let ⟨γ, hγ⟩ := hC_surj C hC
          ⟨γ, Finset.mem_coe.mpr (mem_elemToCycles_iff.mpr (hγ.symm ▸ hC)), hγ⟩)
        fun γ _ ↦ by
          rw [liftCycleEdgeSet_def,
            Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
            Finset.card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective),
            SimpleGraph.SimpleCycle.length_def]
    have hcardE : #(elemToEdges H X) = #X.edgeParts :=
      Finset.card_nbij liftEdgePart (fun p hp ↦ (mem_elemToEdges_iff.mp hp).2)
        (fun p₁ hp₁ p₂ hp₂ ↦ liftEdgePart_injOn_not_isDiag
          (mem_elemToEdges_iff.mp hp₁).1 (mem_elemToEdges_iff.mp hp₂).1)
        (fun T hT ↦ let ⟨p, hnd, hp⟩ := exists_liftEdgePart_of_mem_edgeParts hX hT
          ⟨p, Finset.mem_coe.mpr (mem_elemToEdges_iff.mpr ⟨hnd, hp.symm ▸ hT⟩), hp⟩)
    rw [hbijC, hcardE, add_comm]; exact hl.2.2.2.2.1

/-- **Lemma 6.1 (`Part1.tex:483--523`)**: for a simple hypergraph `H` and any `t : ℕ`,
`t`-vertex Sachs subgraphs of `assocGraph H` are in canonical bijection with sharp elementary
`t`-subhypergraphs of `H`, preserving cycle count and edge count. -/
noncomputable def sachsElemSubgraphsEquivElementarySubhypergraphs {H : MultiHypergraph V E}
    (hH : IsSimple H) [DecidableEq (unifiedIndex H)] (t : ℕ) :
    SimpleGraph.SachsSubgraph (assocGraph H) t ≃
      {X : ElementarySubhypergraph V E // IsElementarySubhypergraph H t X} where
  toFun U := ⟨sachsToElem H U, isElementarySubhypergraph_sachsToElem U⟩
  invFun X := elemToSachs H X.2
  left_inv U := by
    classical
    apply SimpleGraph.SachsSubgraph.ext
    · ext p; change p ∈ elemToEdges H (sachsToElem H U) ↔ p ∈ U.edges
      rw [mem_elemToEdges_iff]
      change ¬p.IsDiag ∧
        liftEdgePart p ∈ @Finset.image _ _ (Classical.decEq _) liftEdgePart U.edges ↔ p ∈ U.edges
      rw [Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance, Finset.mem_image]
      exact ⟨fun ⟨hnd, q, hq, hEq⟩ ↦ (liftEdgePart_injOn_not_isDiag
          ((assocGraph H).not_isDiag_of_mem_edgeSet (U.mem_edgeSet hq)) hnd hEq) ▸ hq,
        fun hp ↦ ⟨(assocGraph H).not_isDiag_of_mem_edgeSet (U.mem_edgeSet hp), p, hp, rfl⟩⟩
    · ext γ; change γ ∈ elemToCycles H (sachsToElem H U) ↔ γ ∈ U.cycles
      rw [mem_elemToCycles_iff]
      change liftCycleEdgeSet γ.edges ∈
          @Finset.image _ _ (Classical.decEq _) (fun γ' ↦ liftCycleEdgeSet γ'.edges) U.cycles ↔
        γ ∈ U.cycles
      rw [Subsingleton.elim (Classical.decEq (Finset (Sym2 (Finset V)))) inferInstance,
        Finset.mem_image]
      exact ⟨fun ⟨γ', hγ', hEq⟩ ↦ SimpleGraph.SimpleCycle.ext (liftCycleEdgeSet_inj hEq) ▸ hγ',
        fun hγ ↦ ⟨γ, hγ, rfl⟩⟩
  right_inv := fun ⟨X, hX⟩ ↦ by
    classical
    apply Subtype.ext
    refine IsElementarySubhypergraph.sub_eq_of_cycles_eq_of_edgeParts_eq hH
      (isElementarySubhypergraph_sachsToElem (elemToSachs H hX)) hX ?_ ?_
    · change @Finset.image _ _ (Classical.decEq _) (fun γ ↦ liftCycleEdgeSet γ.edges)
          (elemToCycles H X) = X.cycles
      rw [Subsingleton.elim (Classical.decEq (Finset (Sym2 (Finset V)))) inferInstance]
      ext C; simp only [Finset.mem_image, mem_elemToCycles_iff]
      refine ⟨fun ⟨γ, hγ, hEq⟩ ↦ hEq ▸ hγ, fun hC ↦ ?_⟩
      have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
      obtain ⟨c, hc_cyc, hc⟩ := (isExactCycleSet_iff_exists_simpleCycle H C).mp
        (IsExactCycleSet.of_isSubhypergraph hl.1 (hl.2.1 C hC))
      rw [Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance] at hc
      have hc' : liftCycleEdgeSet c = C := by
        rw [liftCycleEdgeSet_def,
          Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance]
        exact hc.symm
      exact ⟨⟨c, hc_cyc⟩, hc'.symm ▸ hC, hc'⟩
    · change @Finset.image _ _ (Classical.decEq _) liftEdgePart (elemToEdges H X) =
        X.edgeParts
      rw [Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance]
      ext T; simp only [Finset.mem_image, mem_elemToEdges_iff]
      exact ⟨fun ⟨p, ⟨_, hp⟩, hEq⟩ ↦ hEq ▸ hp, fun hT ↦
        let ⟨p, hnd, hp⟩ := exists_liftEdgePart_of_mem_edgeParts hX hT
        ⟨p, ⟨hnd, hp.symm ▸ hT⟩, hp⟩⟩

lemma mem_cycles_sachsElemSubgraphsEquiv_iff {H : MultiHypergraph V E} (hH : IsSimple H)
    [DecidableEq (unifiedIndex H)] (t : ℕ)
    (U : SimpleGraph.SachsSubgraph (assocGraph H) t) {C : Finset (Sym2 (Finset V))} :
    C ∈ (sachsElemSubgraphsEquivElementarySubhypergraphs hH t U).1.cycles ↔
      ∃ γ ∈ U.cycles,
        C = @Finset.image _ _ (Classical.decEq _) (Sym2.map Subtype.val) γ.edges := by
  classical
  change C ∈ @Finset.image _ _ (Classical.decEq _) (fun γ ↦ liftCycleEdgeSet γ.edges) U.cycles ↔ _
  rw [Subsingleton.elim (Classical.decEq (Finset (Sym2 (Finset V)))) inferInstance,
    Finset.mem_image]
  exact exists_congr fun γ ↦ and_congr_right fun _ ↦ eq_comm

lemma mem_edgeParts_sachsElemSubgraphsEquiv_iff {H : MultiHypergraph V E} (hH : IsSimple H)
    [DecidableEq (unifiedIndex H)] (t : ℕ)
    (U : SimpleGraph.SachsSubgraph (assocGraph H) t) {T : Finset (Finset V)} :
    T ∈ (sachsElemSubgraphsEquivElementarySubhypergraphs hH t U).1.edgeParts ↔
      ∃ p ∈ U.edges,
        T = (let _ := Classical.decEq (Finset V); (p.map Subtype.val).toFinset) := by
  classical
  change T ∈ @Finset.image _ _ (Classical.decEq _) liftEdgePart U.edges ↔ _
  rw [Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance, Finset.mem_image]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ eq_comm

lemma cycleCount_sachsElemSubgraphsEquiv {H : MultiHypergraph V E} (hH : IsSimple H)
    [DecidableEq (unifiedIndex H)] (t : ℕ)
    (U : SimpleGraph.SachsSubgraph (assocGraph H) t) :
    (sachsElemSubgraphsEquivElementarySubhypergraphs hH t U).1.cycleCount =
      U.cycleComponentCount := by
  classical
  rw [ElementarySubhypergraph.cycleCount_def, SimpleGraph.SachsSubgraph.cycleComponentCount_def]
  change #(@Finset.image _ _ (Classical.decEq _) (fun γ ↦ liftCycleEdgeSet γ.edges) U.cycles) =
    #U.cycles
  rw [Subsingleton.elim (Classical.decEq (Finset (Sym2 (Finset V)))) inferInstance]
  exact Finset.card_image_of_injective _ fun _ _ h ↦
    SimpleGraph.SimpleCycle.ext (liftCycleEdgeSet_inj h)

lemma edgeCount_sachsElemSubgraphsEquiv {H : MultiHypergraph V E} (hH : IsSimple H)
    [DecidableEq (unifiedIndex H)] (t : ℕ)
    (U : SimpleGraph.SachsSubgraph (assocGraph H) t) :
    (sachsElemSubgraphsEquivElementarySubhypergraphs hH t U).1.edgeCount = #U.edges := by
  classical
  rw [ElementarySubhypergraph.edgeCount_def]
  change #(@Finset.image _ _ (Classical.decEq _) liftEdgePart U.edges) = #U.edges
  rw [Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance]
  exact Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ ↦
    liftEdgePart_injOn_not_isDiag
      ((assocGraph H).not_isDiag_of_mem_edgeSet (U.mem_edgeSet hp₁))
      ((assocGraph H).not_isDiag_of_mem_edgeSet (U.mem_edgeSet hp₂))

end Lemma6_1

/-! ### 4. Theorems 6.1, 6.2, and 6.3: Determinant, Characteristic Coefficients,
and Spectral Girth -/

section Theorems6_1To6_3

variable {V E : Type*}

private lemma sum_sachsSubgraphs_eq_sum_elementarySubhypergraphs {R : Type*} [AddCommMonoid R]
    {H : MultiHypergraph V E} (hH : IsSimple H) [DecidableEq (unifiedIndex H)] (t : ℕ)
    (f : ℕ → ℕ → R) :
    ∑ U ∈ (assocGraph H).sachsSubgraphs t, f U.cycleComponentCount #U.edges =
      ∑ X ∈ elementarySubhypergraphs H t, f X.cycleCount X.edgeCount :=
  Finset.sum_bij (fun U _ ↦ (sachsElemSubgraphsEquivElementarySubhypergraphs hH t U).1)
    (fun U _ ↦ mem_elementarySubhypergraphs_iff.mpr
      (sachsElemSubgraphsEquivElementarySubhypergraphs hH t U).2)
    (fun _ _ _ _ hEq ↦
      (sachsElemSubgraphsEquivElementarySubhypergraphs hH t).injective (Subtype.ext hEq))
    (fun X hX ↦ let Y := ⟨X, mem_elementarySubhypergraphs_iff.mp hX⟩
      ⟨(sachsElemSubgraphsEquivElementarySubhypergraphs hH t).symm Y,
        SimpleGraph.mem_sachsSubgraphs _,
        congrArg Subtype.val
          ((sachsElemSubgraphsEquivElementarySubhypergraphs hH t).apply_symm_apply Y)⟩)
    (fun U _ ↦ by
      rw [cycleCount_sachsElemSubgraphsEquiv hH t U,
        edgeCount_sachsElemSubgraphsEquiv hH t U])

/-- **Theorem 6.1 (`Part1.tex:531--541`)**: for any simple hypergraph `H` with `eIndex H = k`,
`det(U(H)) = \sum_{X} (-1)^{k - c(X) - e(X)} 2^{c(X)}` over all elementary `k`-subhypergraphs `X`
of `H`. -/
theorem det_unifiedMatrix_eq_sum_elementarySubhypergraphs (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) [DecidableEq (unifiedIndex H)] :
    (unifiedMatrix R H).det =
      ∑ X ∈ elementarySubhypergraphs H (eIndex H),
        (-1 : R) ^ (eIndex H - X.cycleCount - X.edgeCount) * (2 : R) ^ X.cycleCount := by
  classical
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  rw [← adjMatrix_assocGraph_eq_unifiedMatrix R hH,
    SimpleGraph.det_adjMatrix_eq_sum_sachs,
    show Fintype.card (unifiedIndex H) = eIndex H by rw [Fintype.card_coe, eIndex_def]]
  have hrew : ∑ U ∈ (assocGraph H).sachsSubgraphs (eIndex H),
      (-1 : R) ^ (eIndex H - U.componentCount) * (2 : R) ^ U.cycleComponentCount =
      ∑ U ∈ (assocGraph H).sachsSubgraphs (eIndex H),
        (-1 : R) ^ (eIndex H - U.cycleComponentCount - #U.edges) *
          (2 : R) ^ U.cycleComponentCount := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [SimpleGraph.SachsSubgraph.componentCount_def,
      SimpleGraph.SachsSubgraph.cycleComponentCount_def,
      add_comm, Nat.sub_add_eq]
  rw [hrew]
  exact sum_sachsSubgraphs_eq_sum_elementarySubhypergraphs hH (eIndex H) fun c e ↦
    (-1 : R) ^ (eIndex H - c - e) * (2 : R) ^ c

/-- **Theorem 6.2 (`Part1.tex:559--566`)**: for any simple hypergraph `H` and `t : ℕ`, the `t`-th
reversed characteristic polynomial coefficient `c_t` of `U(H)` equals
`\sum_{X} (-1)^{c(X) + e(X)} 2^{c(X)}` over all elementary `t`-subhypergraphs `X` of `H`. -/
theorem unifiedCharpolyCoeff_eq_sum_elementarySubhypergraphs (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) (t : ℕ) :
    unifiedCharpolyCoeff R H t =
      ∑ X ∈ elementarySubhypergraphs H t,
        (-1 : R) ^ (X.cycleCount + X.edgeCount) * (2 : R) ^ X.cycleCount := by
  classical
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  rw [unifiedCharpolyCoeff_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    ← adjMatrix_assocGraph_eq_unifiedMatrix R hH,
    SimpleGraph.coeff_charpolyRev_adjMatrix_eq_sum_sachs]
  have hrew : ∑ U ∈ (assocGraph H).sachsSubgraphs t,
      (-1 : R) ^ U.componentCount * (2 : R) ^ U.cycleComponentCount =
      ∑ U ∈ (assocGraph H).sachsSubgraphs t,
        (-1 : R) ^ (U.cycleComponentCount + #U.edges) * (2 : R) ^ U.cycleComponentCount := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [SimpleGraph.SachsSubgraph.componentCount_def,
      SimpleGraph.SachsSubgraph.cycleComponentCount_def,
      add_comm]
  rw [hrew]
  exact sum_sachsSubgraphs_eq_sum_elementarySubhypergraphs hH t fun c e ↦
    (-1 : R) ^ (c + e) * (2 : R) ^ c

/-- **Theorem 6.2 (`c₁ = 0`, `Part1.tex:565`)**: for any loopless hypergraph `H`, `c₁ = 0`. -/
@[simp, grind =]
theorem unifiedCharpolyCoeff_one_eq_zero (R : Type*) [CommRing R] {H : MultiHypergraph V E}
    (hH : IsLoopless H) : unifiedCharpolyCoeff R H 1 = 0 := by
  classical
  rw [unifiedCharpolyCoeff_eq_neg_one_pow_mul_principalMinorSum,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    Matrix.principalMinorSum_one, trace_unifiedMatrix_of_isLoopless R hH, mul_zero]

/-- Vanishing of odd characteristic coefficients below `oddExactGirth H`. -/
theorem unifiedCharpolyCoeff_eq_zero_of_odd_lt_oddExactGirth (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) {d : ℕ} (hd : Odd d)
    (hlt : (d : ℕ∞) < oddExactGirth H) : unifiedCharpolyCoeff R H d = 0 := by
  classical
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  rw [unifiedCharpolyCoeff_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    ← adjMatrix_assocGraph_eq_unifiedMatrix R hH]
  exact SimpleGraph.coeff_charpolyRev_adjMatrix_eq_zero_of_odd_lt_eoddGirth (assocGraph H) R hd
    (oddExactGirth_eq_eoddGirth_assocGraph H ▸ hlt)

/-- **Theorem 6.3(i) (`Part1.tex:570`)**: `oddExactGirth H` equals the infimum of all odd `d`
with `unifiedCharpolyCoeff ℝ H d ≠ 0`. -/
theorem oddExactGirth_eq_iInf_unifiedCharpolyCoeff_ne_zero {H : MultiHypergraph V E}
    (hH : IsSimple H) :
    oddExactGirth H =
      ⨅ (d : ℕ) (_ : Odd d) (_ : unifiedCharpolyCoeff ℝ H d ≠ 0), (d : ℕ∞) := by
  classical
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  rw [oddExactGirth_eq_eoddGirth_assocGraph,
    SimpleGraph.eoddGirth_eq_iInf_coeff_charpolyRev_ne_zero (assocGraph H)]
  have hc : ∀ d : ℕ, ((assocGraph H).adjMatrix ℝ).charpolyRev.coeff d =
      unifiedCharpolyCoeff ℝ H d := fun d ↦ by
    rw [unifiedCharpolyCoeff_def,
      Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
      ← adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH]
  simp_rw [hc]

/-- **Theorem 6.3(i) (`Part1.tex:570`)**: when `H` has a finite odd exact girth
(`oddExactGirth H ≠ ⊤`), the number of exact cycles of length `d = (oddExactGirth H).toNat` equals
`-c_d / 2`. -/
theorem card_exactCyclesOfLength_oddExactGirth_eq_neg_coeff_div_two {H : MultiHypergraph V E}
    (hH : IsSimple H) (hfin : oddExactGirth H ≠ ⊤) :
    (#(exactCyclesOfLength H (oddExactGirth H).toNat) : ℝ) =
      -unifiedCharpolyCoeff ℝ H (oddExactGirth H).toNat / 2 := by
  classical
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  have hnb : ¬ (assocGraph H).IsBipartite := by
    rw [← SimpleGraph.eoddGirth_ne_top, ← oddExactGirth_eq_eoddGirth_assocGraph]; exact hfin
  have hg : (oddExactGirth H).toNat = (assocGraph H).oddGirth := by
    rw [oddExactGirth_eq_eoddGirth_assocGraph, SimpleGraph.oddGirth_def]
  rw [hg, card_exactCyclesOfLength_eq_cycleCount hH, unifiedCharpolyCoeff_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    ← adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH]
  exact SimpleGraph.cycleCount_oddGirth_eq_neg_coeff_div_two hnb

/-- The count `\omega_i(H)` of elementary `i`-subhypergraphs of `H` having no exact cycles
(`X.cycles = ∅`). -/
noncomputable def evenPartitionSubhypergraphCount (H : MultiHypergraph V E) (i : ℕ) : ℕ :=
  #(@Finset.filter _ (fun X : ElementarySubhypergraph V E ↦ X.cycles = ∅)
    (Classical.decPred _) (elementarySubhypergraphs H i))

lemma evenPartitionSubhypergraphCount_def (H : MultiHypergraph V E) (i : ℕ) :
    evenPartitionSubhypergraphCount H i =
      #(@Finset.filter _ (fun X : ElementarySubhypergraph V E ↦ X.cycles = ∅)
        (Classical.decPred _) (elementarySubhypergraphs H i)) := by rfl

lemma evenPartitionSubhypergraphCount_eq_evenMatchingCount_assocGraph {H : MultiHypergraph V E}
    (hH : IsSimple H) [DecidableEq (unifiedIndex H)] (i : ℕ) :
    evenPartitionSubhypergraphCount H i = (assocGraph H).evenMatchingCount i := by
  classical
  rw [evenPartitionSubhypergraphCount_def, SimpleGraph.evenMatchingCount_def,
    Subsingleton.elim (Classical.decPred _) inferInstance]; symm
  refine Finset.card_bij (fun U _ ↦ (sachsElemSubgraphsEquivElementarySubhypergraphs hH i U).1)
    (fun U hU ↦ by
      rcases Finset.mem_filter.mp hU with ⟨_, hc⟩
      refine Finset.mem_filter.mpr ⟨mem_elementarySubhypergraphs_iff.mpr
        (sachsElemSubgraphsEquivElementarySubhypergraphs hH i U).2, ?_⟩
      have hcc := cycleCount_sachsElemSubgraphsEquiv hH i U
      rwa [ElementarySubhypergraph.cycleCount_def,
        SimpleGraph.SachsSubgraph.cycleComponentCount_def,
        hc, Finset.card_empty, Finset.card_eq_zero] at hcc)
    (fun _ _ _ _ hEq ↦
      (sachsElemSubgraphsEquivElementarySubhypergraphs hH i).injective (Subtype.ext hEq))
    (fun X hX ↦ by
      rcases Finset.mem_filter.mp hX with ⟨hXm, hc⟩
      let Y : {X : ElementarySubhypergraph V E // IsElementarySubhypergraph H i X} :=
        ⟨X, mem_elementarySubhypergraphs_iff.mp hXm⟩
      let U := (sachsElemSubgraphsEquivElementarySubhypergraphs hH i).symm Y
      have hU_eq : (sachsElemSubgraphsEquivElementarySubhypergraphs hH i U).1 = X :=
        congrArg Subtype.val
          ((sachsElemSubgraphsEquivElementarySubhypergraphs hH i).apply_symm_apply Y)
      have hcc := cycleCount_sachsElemSubgraphsEquiv hH i U
      rw [ElementarySubhypergraph.cycleCount_def, SimpleGraph.SachsSubgraph.cycleComponentCount_def,
        hU_eq, hc, Finset.card_empty, eq_comm, Finset.card_eq_zero] at hcc
      exact ⟨U, Finset.mem_filter.mpr ⟨SimpleGraph.mem_sachsSubgraphs _, hcc⟩, hU_eq⟩)

/-- The cycle-gap invariant `\gamma_i(H)` from Theorem 6.3(ii) (`Part1.tex:572--579`) over a
commutative ring `R`: `c_i - (-1)^{i/2} \omega_i` when `i` is even, and `c_i` when `i` is odd. -/
noncomputable def exactCycleGap (R : Type*) [CommRing R] (H : MultiHypergraph V E) (i : ℕ) : R :=
  if Even i then
    unifiedCharpolyCoeff R H i - (-1 : R) ^ (i / 2) * (evenPartitionSubhypergraphCount H i : R)
  else unifiedCharpolyCoeff R H i

lemma exactCycleGap_def (R : Type*) [CommRing R] (H : MultiHypergraph V E) (i : ℕ) :
    exactCycleGap R H i =
      if Even i then
        unifiedCharpolyCoeff R H i - (-1 : R) ^ (i / 2) * (evenPartitionSubhypergraphCount H i : R)
      else unifiedCharpolyCoeff R H i := by rfl

@[simp, grind =]
lemma exactCycleGap_of_even (R : Type*) [CommRing R] (H : MultiHypergraph V E) {i : ℕ}
    (hi : Even i) :
    exactCycleGap R H i =
      unifiedCharpolyCoeff R H i - (-1 : R) ^ (i / 2) * (evenPartitionSubhypergraphCount H i : R) :=
  by rw [exactCycleGap_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim

@[simp, grind =]
lemma exactCycleGap_of_odd (R : Type*) [CommRing R] (H : MultiHypergraph V E) {i : ℕ}
    (hi : Odd i) : exactCycleGap R H i = unifiedCharpolyCoeff R H i := by
  rw [exactCycleGap_def]; exact ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hi h).elim

/-- For any simple hypergraph `H`, `exactCycleGap R H i` agrees with
`(assocGraph H).sachsCycleGap R i`. -/
theorem exactCycleGap_eq_sachsCycleGap_assocGraph (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) [DecidableEq (unifiedIndex H)]
    [DecidableRel (assocGraph H).Adj] (i : ℕ) :
    exactCycleGap R H i = (assocGraph H).sachsCycleGap R i := by
  classical
  rw [exactCycleGap_def, SimpleGraph.sachsCycleGap_def,
    evenPartitionSubhypergraphCount_eq_evenMatchingCount_assocGraph hH,
    unifiedCharpolyCoeff_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    ← adjMatrix_assocGraph_eq_unifiedMatrix R hH]

/-- Vanishing of `exactCycleGap R H i` below `exactGirth H`. -/
theorem exactCycleGap_eq_zero_of_lt_exactGirth (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) {i : ℕ} (hlt : (i : ℕ∞) < exactGirth H) :
    exactCycleGap R H i = 0 := by
  classical
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  rw [exactCycleGap_eq_sachsCycleGap_assocGraph R hH]
  exact SimpleGraph.sachsCycleGap_eq_zero_of_lt_egirth (assocGraph H) R
    (exactGirth_eq_egirth_assocGraph H ▸ hlt)

/-- **Theorem 6.3(ii) (`Part1.tex:572`)**: `exactGirth H` equals the infimum of all `i ≥ 1` at
which `exactCycleGap ℝ H i ≠ 0`. -/
theorem exactGirth_eq_iInf_exactCycleGap_ne_zero {H : MultiHypergraph V E} (hH : IsSimple H) :
    exactGirth H =
      ⨅ (i : ℕ) (_ : 1 ≤ i) (_ : exactCycleGap ℝ H i ≠ 0), (i : ℕ∞) := by
  classical
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  rw [exactGirth_eq_egirth_assocGraph,
    SimpleGraph.egirth_eq_iInf_sachsCycleGap_ne_zero (assocGraph H)]
  have hgap : ∀ i : ℕ, (assocGraph H).sachsCycleGap ℝ i = exactCycleGap ℝ H i := fun i ↦
    (exactCycleGap_eq_sachsCycleGap_assocGraph ℝ hH i).symm
  simp_rw [hgap]

/-- **Theorem 6.3(ii) (`Part1.tex:580`)**: when `H` has a finite exact girth
(`exactGirth H ≠ ⊤`), the number of exact cycles of length `t = (exactGirth H).toNat` equals
`-\gamma_t / 2`. -/
theorem card_exactCyclesOfLength_exactGirth_eq_neg_gap_div_two {H : MultiHypergraph V E}
    (hH : IsSimple H) (hfin : exactGirth H ≠ ⊤) :
    (#(exactCyclesOfLength H (exactGirth H).toNat) : ℝ) =
      -exactCycleGap ℝ H (exactGirth H).toNat / 2 := by
  classical
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq _
  let _ : DecidableRel (assocGraph H).Adj := Classical.decRel _
  have hna : ¬ (assocGraph H).IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top, ← exactGirth_eq_egirth_assocGraph]; exact hfin
  have hg : (exactGirth H).toNat = (assocGraph H).girth := by
    obtain ⟨_, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hna
    have heg : ((assocGraph H).girth : ℕ∞) = (assocGraph H).egirth :=
      le_antisymm SimpleGraph.natCast_girth_le_egirth (by rw [hlen]; exact hw.egirth_le_length)
    rw [exactGirth_eq_egirth_assocGraph, ← heg, ENat.toNat_natCast]
  rw [hg, card_exactCyclesOfLength_eq_cycleCount hH,
    exactCycleGap_eq_sachsCycleGap_assocGraph ℝ hH]
  exact SimpleGraph.cycleCount_girth_eq_neg_sachsCycleGap_div_two (assocGraph H)

end Theorems6_1To6_3

end Papers.arxiv_2411_07214
