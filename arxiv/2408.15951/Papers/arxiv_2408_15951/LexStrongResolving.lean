module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, Sandi Klavžar, Dorota
   Kuziak, Jing Tian, "General position problems in strong and lexicographic products of
   graphs", arXiv:2408.15951v1, https://arxiv.org/abs/2408.15951v1, DOI:
   https://doi.org/10.1007/s40314-025-03547-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15951.Defs

/-!
# Strong Resolving Structure of `twoCompl` and Lexicographic Products

This module establishes the graph-structural foundations for outer general position in
lexicographic products (`arXiv:2408.15951v1`, Section 5.1):

- **Proposition 5.3**: exact `≃g` and `cliqueNum` identities relating `twoCompl G`,
  `((⊤ : SimpleGraph Unit).join G).strongResolvingGraph`, `strongResolvingNonIsoGraph G`, and
  `G.indepNum`.
- **Proposition 5.4**: full characterization of MMD pairs in `G.lexProd H` and all four canonical
  graph isomorphisms for `strongResolvingNonIsoGraph (G.lexProd H)`.
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph

/-! ### 2. True Twins, Joins, and Clique Numbers of `twoCompl` -/

section TwoComplAndStrongResolving

variable {V : Type*}

/-- Adjacent vertices are mutually maximally distant if and only if they are true twins. -/
theorem adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin (G : SimpleGraph V) {u v : V} :
    G.Adj u v ∧ G.IsMutuallyMaximallyDistant u v ↔ G.IsTrueTwin u v := by
  constructor
  · rintro ⟨hadj, hm⟩
    refine isTrueTwin_iff.mpr ⟨hadj, fun w hwu hwv ↦ ?_⟩
    have huv1 : G.edist u v = 1 := edist_eq_one_iff_adj.mpr hadj
    refine ⟨fun huw ↦ ?_, fun hvw ↦ ?_⟩
    · have hle : G.edist v w ≤ 1 := huv1 ▸ hm.1 w ((mem_neighborSet G u w).mpr huw)
      exact (edist_le_one_iff_adj_or_eq.mp hle).resolve_right hwv.symm
    · have hle : G.edist u w ≤ 1 := by
        simpa only [SimpleGraph.edist_comm (u := v) (v := u), huv1] using
          hm.2 w ((mem_neighborSet G v w).mpr hvw)
      exact (edist_le_one_iff_adj_or_eq.mp hle).resolve_right hwu.symm
  · intro ht
    refine ⟨ht.adj, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [mem_neighborSet] at hw
      rw [edist_eq_one_iff_adj.mpr ht.adj]
      by_cases hwv : w = v
      · subst hwv; simp
      · exact (edist_eq_one_iff_adj.mpr ((ht.adj_iff hw.ne' hwv).mp hw)).le
    · rw [mem_neighborSet] at hw
      rw [edist_eq_one_iff_adj.mpr ht.adj.symm]
      by_cases hwu : w = u
      · subst hwu; simp
      · exact (edist_eq_one_iff_adj.mpr ((ht.adj_iff hwu hw.ne').mpr hw)).le

private lemma connected_top_unit_join [Nonempty V] (G : SimpleGraph V) :
    ((⊤ : SimpleGraph Unit).join G).Connected := by
  have hr : ∀ x : Unit ⊕ V, ((⊤ : SimpleGraph Unit).join G).Reachable x (.inl ())
    | .inl () => Reachable.refl _
    | .inr v => (join_adj_inr_inl v ()).reachable
  exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩

private lemma edist_top_unit_join_le_two (G : SimpleGraph V) (x y : Unit ⊕ V) :
    ((⊤ : SimpleGraph Unit).join G).edist x y ≤ 2 := by
  have h1l : ∀ u : V, ((⊤ : SimpleGraph Unit).join G).edist (.inl ()) (.inr u) = 1 :=
    fun u ↦ edist_eq_one_iff_adj.mpr (join_adj_inl_inr () u)
  have h1r : ∀ u : V, ((⊤ : SimpleGraph Unit).join G).edist (.inr u) (.inl ()) = 1 :=
    fun u ↦ edist_eq_one_iff_adj.mpr (join_adj_inr_inl u ())
  rcases x with ⟨⟩ | a <;> rcases y with ⟨⟩ | b
  · simp
  · rw [h1l b]; decide
  · rw [h1r a]; decide
  · calc ((⊤ : SimpleGraph Unit).join G).edist (.inr a) (.inr b)
        ≤ ((⊤ : SimpleGraph Unit).join G).edist (.inr a) (.inl ()) +
            ((⊤ : SimpleGraph Unit).join G).edist (.inl ()) (.inr b) :=
          ((⊤ : SimpleGraph Unit).join G).edist_triangle
      _ = 1 + 1 := by rw [h1r a, h1l b]
      _ = 2 := one_add_one_eq_two

private lemma edist_top_unit_join_inr_of_not_adj {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ((⊤ : SimpleGraph Unit).join G).edist (.inr a) (.inr b) = 2 := by
  refine le_antisymm (edist_top_unit_join_le_two G (.inr a) (.inr b)) ?_
  have hgt : (1 : ℕ∞) < ((⊤ : SimpleGraph Unit).join G).edist (.inr a) (.inr b) := by
    refine lt_of_le_of_ne
      (Order.one_le_iff_pos.mpr (edist_pos_of_ne (Sum.inr_injective.ne hne))) ?_
    exact fun h1 ↦ hnadj (join_adj_inr.mp (edist_eq_one_iff_adj.mp h1.symm))
  rw [← one_add_one_eq_two]
  exact Order.add_one_le_of_lt hgt

private lemma strongResolvingGraph_top_unit_join_adj {G : SimpleGraph V}
    (hnu : ∀ v : V, ¬ G.IsUniversal v) (x y : Unit ⊕ V) :
    ((⊤ : SimpleGraph Unit).join G).strongResolvingGraph.Adj x y ↔
      ∃ a b : V, x = .inr a ∧ y = .inr b ∧ (twoCompl G).Adj a b := by
  let J := (⊤ : SimpleGraph Unit).join G
  have hnot_inl : ∀ v : V, ¬ J.IsMaximallyDistant (.inl ()) (.inr v) := by
    intro v hm
    have hnuv := hnu v
    rw [IsUniversal] at hnuv; push Not at hnuv
    obtain ⟨w, hvw, hnadj⟩ := hnuv
    have hle := hm (.inr w) ((mem_neighborSet J (.inl ()) (.inr w)).mpr (join_adj_inl_inr () w))
    rw [edist_eq_one_iff_adj.mpr (join_adj_inl_inr () v),
      edist_top_unit_join_inr_of_not_adj hvw hnadj] at hle
    exact absurd hle (by decide)
  rw [strongResolvingGraph_adj]
  rcases x with ⟨⟩ | a <;> rcases y with ⟨⟩ | b
  · simp
  · exact ⟨fun ⟨_, hm⟩ ↦ (hnot_inl b hm.1).elim, by rintro ⟨_, _, h, _⟩; cases h⟩
  · exact ⟨fun ⟨_, hm⟩ ↦ (hnot_inl a hm.2).elim, by rintro ⟨_, _, _, h, _⟩; cases h⟩
  · refine ⟨fun ⟨hne, hm⟩ ↦ ⟨a, b, rfl, rfl, (twoCompl_adj G a b).mpr
        ⟨fun h ↦ hne (congrArg Sum.inr h), ?_⟩⟩, ?_⟩
    · by_cases hadj : G.Adj a b
      · have htt := (adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin J).mp
          ⟨join_adj_inr.mpr hadj, hm⟩
        refine Or.inr (isTrueTwin_iff.mpr ⟨hadj, fun c hca hcb ↦ ?_⟩)
        simpa only [J, join_adj_inr] using
          htt.adj_iff (Sum.inr_injective.ne hca) (Sum.inr_injective.ne hcb)
      · exact Or.inl hadj
    · rintro ⟨a', b', ha, hb, hadj2⟩
      have ha' : a' = a := Sum.inr_injective ha.symm
      have hb' : b' = b := Sum.inr_injective hb.symm
      subst a' b'
      rw [twoCompl_adj] at hadj2
      refine ⟨Sum.inr_injective.ne hadj2.1, ?_⟩
      rcases hadj2.2 with hnadj | ht
      · have h2 := edist_top_unit_join_inr_of_not_adj hadj2.1 hnadj
        refine ⟨fun z _ ↦ h2 ▸ edist_top_unit_join_le_two G (Sum.inr b) z, fun z _ ↦ ?_⟩
        rw [SimpleGraph.edist_comm (u := Sum.inr b) (v := Sum.inr a), h2]
        exact edist_top_unit_join_le_two G (Sum.inr a) z
      · have htt : J.IsTrueTwin (.inr a) (.inr b) := by
          refine isTrueTwin_iff.mpr ⟨join_adj_inr.mpr ht.adj, ?_⟩
          rintro (⟨⟩ | c) hca hcb
          · simp [J]
          · exact join_adj_inr.trans <| (ht.adj_iff (Sum.inr_injective.ne_iff.mp hca)
              (Sum.inr_injective.ne_iff.mp hcb)).trans join_adj_inr.symm
        exact ((adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin J).mpr htt).2

private lemma mem_nonIsolatedSet_top_unit_join_iff {G : SimpleGraph V}
    (hnu : ∀ v : V, ¬ G.IsUniversal v) (x : Unit ⊕ V) :
    x ∈ ((⊤ : SimpleGraph Unit).join G).strongResolvingGraph.nonIsolatedSet ↔
      ∃ a : V, x = .inr a := by
  rw [mem_nonIsolatedSet]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, _, hx, _, _⟩ := (strongResolvingGraph_top_unit_join_adj hnu x y).mp hy
    exact ⟨a, hx⟩
  · rintro ⟨a, rfl⟩
    have ha : a ∈ (twoCompl G).nonIsolatedSet := by
      rw [nonIsolatedSet_twoCompl_eq_univ hnu]; exact Set.mem_univ a
    obtain ⟨b, hab⟩ := (mem_nonIsolatedSet (twoCompl G) a).mp ha
    exact ⟨.inr b, (strongResolvingGraph_top_unit_join_adj hnu (.inr a) (.inr b)).mpr
      ⟨a, b, rfl, rfl, hab⟩⟩

private lemma not_mem_top_unit_join_inl {G : SimpleGraph V} (hnu : ∀ v : V, ¬ G.IsUniversal v) :
    Sum.inl () ∉ ((⊤ : SimpleGraph Unit).join G).strongResolvingGraph.nonIsolatedSet := by
  intro h
  obtain ⟨_, ha⟩ := (mem_nonIsolatedSet_top_unit_join_iff hnu _).mp h
  cases ha

/-- When `G` has no universal vertex, `deleteIsolated ((⊤ : SimpleGraph Unit).join
G).strongResolvingGraph ≃g twoCompl G`. -/
def deleteIsolatedTopUnitJoinIsoTwoCompl (G : SimpleGraph V) (hnu : ∀ v : V, ¬ G.IsUniversal v) :
    deleteIsolated ((⊤ : SimpleGraph Unit).join G).strongResolvingGraph ≃g twoCompl G where
  toFun
    | ⟨.inl (), h⟩ => absurd h (not_mem_top_unit_join_inl hnu)
    | ⟨.inr a, _⟩ => a
  invFun a := ⟨.inr a, (mem_nonIsolatedSet_top_unit_join_iff hnu (.inr a)).mpr ⟨a, rfl⟩⟩
  left_inv
    | ⟨.inl (), h⟩ => absurd h (not_mem_top_unit_join_inl hnu)
    | ⟨.inr _, _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨⟩ | a, ha⟩
    · exact absurd ha (not_mem_top_unit_join_inl hnu)
    · rcases y with ⟨⟨⟩ | b, hb⟩
      · exact absurd hb (not_mem_top_unit_join_inl hnu)
      · change (twoCompl G).Adj a b ↔
          (deleteIsolated ((⊤ : SimpleGraph Unit).join G).strongResolvingGraph).Adj
            ⟨.inr a, ha⟩ ⟨.inr b, hb⟩
        rw [deleteIsolated_adj, strongResolvingGraph_top_unit_join_adj hnu]
        refine ⟨fun hadj ↦ ⟨a, b, rfl, rfl, hadj⟩, fun ⟨a', b', ha', hb', hadj⟩ ↦ ?_⟩
        have ha1 : a' = a := Sum.inr_injective ha'.symm
        have hb1 : b' = b := Sum.inr_injective hb'.symm
        subst a' b'; exact hadj

@[simp]
theorem deleteIsolatedTopUnitJoinIsoTwoCompl_symm_apply (G : SimpleGraph V)
    (hnu : ∀ v : V, ¬ G.IsUniversal v) (a : V) :
    ((deleteIsolatedTopUnitJoinIsoTwoCompl G hnu).symm a).1 = Sum.inr a := by
  rw [deleteIsolatedTopUnitJoinIsoTwoCompl]; rfl

@[simp]
theorem deleteIsolatedTopUnitJoinIsoTwoCompl_apply_inr (G : SimpleGraph V)
    (hnu : ∀ v : V, ¬ G.IsUniversal v) (a : V)
    (ha : Sum.inr a ∈ ((⊤ : SimpleGraph Unit).join G).strongResolvingGraph.nonIsolatedSet) :
    deleteIsolatedTopUnitJoinIsoTwoCompl G hnu ⟨Sum.inr a, ha⟩ = a := by
  rw [deleteIsolatedTopUnitJoinIsoTwoCompl]; rfl

/-- When `G` has no universal vertex,
`(twoCompl G).cliqueNum = (strongResolvingNonIsoGraph ((⊤ : SimpleGraph Unit).join G)).cliqueNum`.
-/
theorem cliqueNum_twoCompl_eq_cliqueNum_strongResolvingNonIsoGraph_join (G : SimpleGraph V)
    (hnu : ∀ v : V, ¬ G.IsUniversal v) :
    (twoCompl G).cliqueNum =
      (strongResolvingNonIsoGraph ((⊤ : SimpleGraph Unit).join G)).cliqueNum := by
  rw [strongResolvingNonIsoGraph_def]
  exact (cliqueNum_eq_of_iso (deleteIsolatedTopUnitJoinIsoTwoCompl G hnu)).symm

/-- On a finite nonempty vertex type without universal vertices,
`(twoCompl G).cliqueNum = ((⊤ : SimpleGraph Unit).join G).outerGeneralPositionNumber`. -/
theorem cliqueNum_twoCompl_eq_outerGeneralPositionNumber_join [Finite V] [Nonempty V]
    (G : SimpleGraph V) (hnu : ∀ v : V, ¬ G.IsUniversal v) :
    (twoCompl G).cliqueNum = ((⊤ : SimpleGraph Unit).join G).outerGeneralPositionNumber := by
  have hconn : ((⊤ : SimpleGraph Unit).join G).Connected := connected_top_unit_join G
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have _ : Nontrivial (Unit ⊕ V) := ⟨⟨.inl (), .inr v₀, by simp⟩⟩
  rw [cliqueNum_twoCompl_eq_cliqueNum_strongResolvingNonIsoGraph_join G hnu,
    cliqueNum_strongResolvingNonIsoGraph hconn,
    hconn.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph]

/-- For any finite connected graph on a nontrivial vertex type with `G.diam ≤ 2`,
`twoCompl G = G.strongResolvingGraph`. -/
theorem twoCompl_eq_strongResolvingGraph_of_diam_le_two [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    twoCompl G = G.strongResolvingGraph := by
  have hed : G.ediam ≤ 2 := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG)]
    exact Nat.cast_le.mpr hdiam
  ext u v
  rw [twoCompl_adj, strongResolvingGraph_adj, and_congr_right_iff]
  intro huv
  by_cases hadj : G.Adj u v
  · exact ⟨fun h ↦ ((adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin G).mpr
        (h.resolve_left (fun hn ↦ hn hadj))).2,
      fun hm ↦ Or.inr ((adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin G).mp ⟨hadj, hm⟩)⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl hadj⟩
    have hed2 : G.edist u v = 2 := by
      refine le_antisymm (edist_le_ediam.trans hed) ?_
      have hgt : (1 : ℕ∞) < G.edist u v := lt_of_le_of_ne
        (Order.one_le_iff_pos.mpr (G.edist_pos_of_ne huv))
        (fun h1 ↦ hadj (edist_eq_one_iff_adj.mp h1.symm))
      rw [← one_add_one_eq_two]; exact Order.add_one_le_of_lt hgt
    refine ⟨fun w _ ↦ hed2 ▸ edist_le_ediam.trans hed, fun w _ ↦ ?_⟩
    rw [SimpleGraph.edist_comm (u := v) (v := u), hed2]
    exact edist_le_ediam.trans hed

/-- When `G` is finite, connected, nontrivial, and has `G.diam ≤ 2`,
`deleteIsolated (twoCompl G) ≃g strongResolvingNonIsoGraph G`. -/
def deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    deleteIsolated (twoCompl G) ≃g strongResolvingNonIsoGraph G where
  toFun x := ⟨x.1, by rw [← twoCompl_eq_strongResolvingGraph_of_diam_le_two hG hdiam]; exact x.2⟩
  invFun x := ⟨x.1, by rw [twoCompl_eq_strongResolvingGraph_of_diam_le_two hG hdiam]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have hEq := twoCompl_eq_strongResolvingGraph_of_diam_le_two hG hdiam
    have hadj : (twoCompl G).Adj x.1 y.1 ↔ G.strongResolvingGraph.Adj x.1 y.1 :=
      iff_of_eq (congrArg (fun H : SimpleGraph V ↦ H.Adj x.1 y.1) hEq)
    rw [strongResolvingNonIsoGraph_adj, deleteIsolated_adj, hadj, strongResolvingGraph_adj]
    simp [Subtype.ext_iff]

@[simp]
theorem deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph_apply [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam ≤ 2)
    (x : (twoCompl G).nonIsolatedSet) :
    (deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph hG hdiam x).1 = x.1 := by
  rw [deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph]; rfl

@[simp]
theorem deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph_symm_apply [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam ≤ 2)
    (x : G.strongResolvingGraph.nonIsolatedSet) :
    ((deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph hG hdiam).symm x).1 = x.1 := by
  rw [deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph]; rfl

/-- When `G` is finite, connected, nontrivial, and has `G.diam ≤ 2`,
`(deleteIsolated (twoCompl G)).cliqueNum = (strongResolvingNonIsoGraph G).cliqueNum`. -/
theorem cliqueNum_deleteIsolated_twoCompl_eq_cliqueNum_strongResolvingNonIsoGraph
    [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    (deleteIsolated (twoCompl G)).cliqueNum = (strongResolvingNonIsoGraph G).cliqueNum :=
  cliqueNum_eq_of_iso (deleteIsolatedTwoComplIsoStrongResolvingNonIsoGraph hG hdiam)

/-- When `G` is finite, connected, nontrivial, and has `G.diam ≤ 2`,
`(deleteIsolated (twoCompl G)).cliqueNum = G.outerGeneralPositionNumber`. -/
theorem cliqueNum_deleteIsolated_twoCompl_eq_outerGeneralPositionNumber
    [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    (deleteIsolated (twoCompl G)).cliqueNum = G.outerGeneralPositionNumber := by
  rw [cliqueNum_deleteIsolated_twoCompl_eq_cliqueNum_strongResolvingNonIsoGraph hG hdiam,
    cliqueNum_strongResolvingNonIsoGraph hG,
    ← hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph]

/-- When `G` is finite, connected, nontrivial, and has `G.diam ≤ 2`,
`(twoCompl G).cliqueNum = G.outerGeneralPositionNumber`. -/
theorem cliqueNum_twoCompl_eq_outerGeneralPositionNumber_of_diam_le_two
    [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hdiam : G.diam ≤ 2) :
    (twoCompl G).cliqueNum = G.outerGeneralPositionNumber := by
  rw [twoCompl_eq_strongResolvingGraph_of_diam_le_two hG hdiam,
    ← hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph]

/-- When `G` has no true twins, `(twoCompl G).cliqueNum = G.indepNum`. -/
theorem cliqueNum_twoCompl_eq_indepNum {G : SimpleGraph V}
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) :
    (twoCompl G).cliqueNum = G.indepNum := by
  rw [twoCompl_eq_compl_trueTwinReduced, trueTwinReduced_eq_self htw, cliqueNum_compl]

end TwoComplAndStrongResolving

/-! ### 3. Strong Resolving Graphs of Lexicographic Products -/

section LexProdStrongResolving

variable {V W : Type*}

/-- Within a fixed fiber `{u} × W` of `G.lexProd H`, `(u, a)` and `(u, b)` are MMD iff
`(twoCompl H).Adj a b`. -/
theorem isMutuallyMaximallyDistant_lexProd_same_fst_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) (u : V) (a b : W) :
    (G.lexProd H).IsMutuallyMaximallyDistant (u, a) (u, b) ↔ (twoCompl H).Adj a b := by
  have hni : ¬ G.IsIsolated u := hG.preconnected.not_isIsolated u
  constructor
  · intro hm
    have hab : a ≠ b := by
      rintro rfl
      obtain ⟨v, huv⟩ := exists_adj_iff_not_isIsolated.mpr hni
      exact not_isMaximallyDistant_self_of_nonempty_neighborSet
        ⟨(v, a), (mem_neighborSet (G.lexProd H) _ _).mpr (lexProd_adj.mpr (Or.inl huv))⟩ hm.1
    rw [twoCompl_adj]
    refine ⟨hab, ?_⟩
    by_cases hadj : H.Adj a b
    · refine Or.inr (isTrueTwin_iff.mpr ⟨hadj, fun c hca hcb ↦ ?_⟩)
      have hside : ∀ {x y : W}, H.Adj x y → (G.lexProd H).IsMaximallyDistant (u, x) (u, y) →
          c ≠ y → H.Adj x c → H.Adj y c := by
        intro x y hxy hmx hcy hxc
        have hle : (G.lexProd H).edist (u, y) (u, c) ≤ 1 :=
          edist_lexProd_same_fst_of_adj hxy ▸
            hmx (u, c) ((mem_neighborSet _ _ _).mpr (lexProd_adj_same_fst.mpr hxc))
        exact (edist_le_one_iff_adj_or_eq.mp hle).elim
          lexProd_adj_same_fst.mp (fun heq ↦ (hcy (congrArg Prod.snd heq).symm).elim)
      exact ⟨fun hac ↦ hside hadj hm.1 hcb hac, fun hbc ↦ hside hadj.symm hm.2 hca hbc⟩
    · exact Or.inl hadj
  · intro hadj2
    rw [twoCompl_adj] at hadj2
    rcases hadj2.2 with hnadj | ht
    · have hed2 : (G.lexProd H).edist (u, a) (u, b) = 2 :=
        edist_lexProd_same_fst_of_not_adj hni hadj2.1 hnadj
      have hle : ∀ x₀ y₀ : W, ∀ q ∈ (G.lexProd H).neighborSet (u, x₀),
          (G.lexProd H).edist (u, y₀) q ≤ 2 := by
        rintro x₀ y₀ ⟨x, c⟩ hq
        rw [mem_neighborSet, lexProd_adj] at hq
        dsimp only at hq
        rcases hq with hux | ⟨rfl, _⟩
        · rw [edist_lexProd_of_ne_fst hux.ne, edist_eq_one_iff_adj.mpr hux]; decide
        · exact edist_lexProd_same_fst_le_two hni y₀ c
      exact ⟨fun q hq ↦ hed2 ▸ hle a b q hq, fun q hq ↦ by
        rw [SimpleGraph.edist_comm (u := (u, b)) (v := (u, a)), hed2]; exact hle b a q hq⟩
    · have hdir : ∀ {x y : W}, H.IsTrueTwin x y →
          (G.lexProd H).IsMaximallyDistant (u, x) (u, y) := by
        intro x y hxy q hq
        rcases q with ⟨z, c⟩
        rw [mem_neighborSet, lexProd_adj] at hq
        dsimp only at hq
        rw [edist_lexProd_same_fst_of_adj hxy.adj]
        rcases hq with huz | ⟨rfl, hxc⟩
        · rw [edist_lexProd_of_ne_fst huz.ne, edist_eq_one_iff_adj.mpr huz]
        · by_cases hcy : c = y
          · subst hcy; simp
          · rw [edist_lexProd_same_fst_of_adj ((hxy.adj_iff hxc.ne' hcy).mp hxc)]
      exact ⟨hdir ht, hdir ht.symm⟩

private lemma isMaximallyDistant_lexProd_ne_fst_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) {u v : V} (huv : u ≠ v) (a b : W) :
    (G.lexProd H).IsMaximallyDistant (u, a) (v, b) ↔
      G.IsMaximallyDistant u v ∧ (G.Adj u v → H.IsUniversal b) := by
  have hed : (G.lexProd H).edist (u, a) (v, b) = G.edist u v := edist_lexProd_of_ne_fst huv
  constructor
  · intro hm
    refine ⟨fun w hw ↦ ?_, fun hadj c hbc ↦ ?_⟩
    · rw [mem_neighborSet] at hw
      have hq := hm (w, b) ((mem_neighborSet (G.lexProd H) _ _).mpr (lexProd_adj.mpr (Or.inl hw)))
      rw [hed] at hq
      by_cases hvw : v = w
      · subst hvw; simp
      · rwa [edist_lexProd_of_ne_fst hvw] at hq
    · have hq := hm (v, c)
        ((mem_neighborSet (G.lexProd H) _ _).mpr (lexProd_adj.mpr (Or.inl hadj)))
      rw [hed, edist_eq_one_iff_adj.mpr hadj, edist_lexProd_same_of_nontrivial hG v b c] at hq
      have hle : min (2 : ℕ∞) (H.edist b c) ≤ 1 := hq
      have hbc1 : H.edist b c ≤ 1 :=
        (min_le_iff.mp hle).elim (fun h2 ↦ absurd h2 (by decide)) id
      exact (edist_le_one_iff_adj_or_eq.mp hbc1).resolve_right hbc
  · rintro ⟨hm, huniv⟩ ⟨x, c⟩ hq
    rw [mem_neighborSet, lexProd_adj] at hq
    dsimp only at hq
    rw [hed]
    rcases hq with hux | ⟨rfl, _⟩
    · by_cases hvx : v = x
      · subst hvx
        rw [edist_eq_one_iff_adj.mpr hux]
        by_cases hbc : b = c
        · subst hbc; simp
        · rw [edist_lexProd_same_fst_of_adj (huniv hux hbc)]
      · rw [edist_lexProd_of_ne_fst hvx]
        exact hm x ((mem_neighborSet G u x).mpr hux)
    · rw [edist_lexProd_of_ne_fst huv.symm, SimpleGraph.edist_comm]

/-- Across distinct fibers (`u ≠ v`), `(u, a)` and `(v, b)` are MMD in `G.lexProd H` iff
`G.IsMutuallyMaximallyDistant u v` and either `¬ G.Adj u v` or `a, b` are universal in `H`. -/
theorem isMutuallyMaximallyDistant_lexProd_ne_fst_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) {u v : V} (huv : u ≠ v) (a b : W) :
    (G.lexProd H).IsMutuallyMaximallyDistant (u, a) (v, b) ↔
      G.IsMutuallyMaximallyDistant u v ∧ (¬ G.Adj u v ∨ (H.IsUniversal a ∧ H.IsUniversal b)) := by
  rw [isMutuallyMaximallyDistant_iff, isMaximallyDistant_lexProd_ne_fst_iff hG H huv,
    isMaximallyDistant_lexProd_ne_fst_iff hG H huv.symm]
  constructor
  · rintro ⟨⟨hm1, hb⟩, ⟨hm2, ha⟩⟩
    refine ⟨⟨hm1, hm2⟩, ?_⟩
    by_cases hadj : G.Adj u v
    · exact Or.inr ⟨ha hadj.symm, hb hadj⟩
    · exact Or.inl hadj
  · rintro ⟨⟨hm1, hm2⟩, hor⟩
    exact ⟨⟨hm1, fun hadj ↦ (hor.resolve_left (fun h ↦ h hadj)).2⟩,
      ⟨hm2, fun hadj ↦ (hor.resolve_left (fun h ↦ h hadj.symm)).1⟩⟩

/-- Unified MMD characterization in `G.lexProd H` when `G` is connected on a nontrivial type. -/
theorem isMutuallyMaximallyDistant_lexProd_iff [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) {u v : V} {a b : W} :
    (G.lexProd H).IsMutuallyMaximallyDistant (u, a) (v, b) ↔
      if u = v then (twoCompl H).Adj a b
      else
        G.IsMutuallyMaximallyDistant u v ∧
          (¬ G.Adj u v ∨ (H.IsUniversal a ∧ H.IsUniversal b)) := by
  split_ifs with huv
  · subst huv; exact isMutuallyMaximallyDistant_lexProd_same_fst_iff hG H u a b
  · exact isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG H huv a b

private lemma connected_lexProd_of_nonempty [Nontrivial V] [Nonempty W] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) : (G.lexProd H).Connected :=
  have _ : Nonempty V := hG.nonempty
  ⟨hG.preconnected.lexProd_of_nontrivial H⟩

private lemma strongResolvingNonIso_lexProd_same_fst_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) {u : V} {a b : W}
    (hp : (u, a) ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet)
    (hq : (u, b) ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet) :
    (strongResolvingNonIsoGraph (G.lexProd H)).Adj ⟨(u, a), hp⟩ ⟨(u, b), hq⟩ ↔
      (twoCompl H).Adj a b := by
  rw [strongResolvingNonIsoGraph_adj, isMutuallyMaximallyDistant_lexProd_same_fst_iff hG H u a b]
  simp only [ne_eq, Subtype.ext_iff, Prod.mk.injEq, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(twoCompl H).ne_of_adj h, h⟩⟩

private lemma false_of_lexProd_adj_notMem_boundary [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) {u v : V} {a b : W}
    {hp : (u, a) ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet}
    {hq : (v, b) ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet}
    (huv : u ≠ v) (hu : u ∉ strongResolvingBoundary G)
    (hadj : (strongResolvingNonIsoGraph (G.lexProd H)).Adj ⟨(u, a), hp⟩ ⟨(v, b), hq⟩) :
    False := by
  rw [strongResolvingNonIsoGraph_adj] at hadj
  have hmG := (isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG H huv a b).mp hadj.2
  exact hu ((mem_strongResolvingBoundary_iff G u).mpr ⟨v, huv.symm, hmG.1⟩)

/-- Generic boundary-partition isomorphism for strong resolving graphs of `G.lexProd H`. -/
private noncomputable def lexProdPartitionIso {A : Set (V × W)} (L : SimpleGraph A)
    (S₁ P : Set V) (hSP : S₁ = P) (G₁ : SimpleGraph P) (H₁ : SimpleGraph W)
    {B : Type*} (H₂ : SimpleGraph B)
    (mem_A : ∀ {u : V}, u ∈ S₁ → ∀ a : W, (u, a) ∈ A)
    (toB : ∀ u a, u ∉ S₁ → (u, a) ∈ A → B) (ofB : B → W)
    (mem_A_ofB : ∀ {u : V}, u ∉ S₁ → ∀ b : B, (u, ofB b) ∈ A)
    (ofB_toB : ∀ u a (hu : u ∉ S₁) (hp : (u, a) ∈ A), ofB (toB u a hu hp) = a)
    (toB_ofB : ∀ u (hu : u ∉ S₁) b, toB u (ofB b) hu (mem_A_ofB hu b) = b)
    (adj_inl : ∀ {u v : V} (hu : u ∈ S₁) (hv : v ∈ S₁) (a b : W),
      L.Adj ⟨(u, a), mem_A hu a⟩ ⟨(v, b), mem_A hv b⟩ ↔
        (G₁.lexProd H₁).Adj (⟨u, hSP ▸ hu⟩, a) (⟨v, hSP ▸ hv⟩, b))
    (not_adj_cross : ∀ (u v : V) (a b : W) (hp : (u, a) ∈ A) (hq : (v, b) ∈ A),
      u ∈ S₁ → v ∉ S₁ → ¬ L.Adj ⟨(u, a), hp⟩ ⟨(v, b), hq⟩)
    (adj_inr_same : ∀ (u : V) (hu : u ∉ S₁) (a b : W) (hp : (u, a) ∈ A) (hq : (u, b) ∈ A),
      L.Adj ⟨(u, a), hp⟩ ⟨(u, b), hq⟩ ↔ H₂.Adj (toB u a hu hp) (toB u b hu hq))
    (not_adj_inr_ne : ∀ (u v : V) (a b : W), u ∉ S₁ → v ∉ S₁ →
      ∀ (hp : (u, a) ∈ A) (hq : (v, b) ∈ A), u ≠ v → ¬ L.Adj ⟨(u, a), hp⟩ ⟨(v, b), hq⟩) :
    L ≃g (G₁.lexProd H₁) ⊕g disjointUnion (fun _ : ↑(Set.univ \ S₁) ↦ H₂) :=
  let _ := Classical.decPred fun u : V ↦ u ∈ S₁
  { toFun := fun ⟨⟨u, a⟩, hp⟩ ↦
      if hu : u ∈ S₁ then Sum.inl (⟨u, hSP ▸ hu⟩, a)
      else Sum.inr ⟨⟨u, Set.mem_sdiff_of_mem (Set.mem_univ u) hu⟩, toB u a hu hp⟩
    invFun
      | Sum.inl (⟨u, hu⟩, a) => ⟨(u, a), mem_A (hSP.symm ▸ hu) a⟩
      | Sum.inr ⟨⟨u, hu⟩, b⟩ => ⟨(u, ofB b), mem_A_ofB hu.2 b⟩
    left_inv := by
      rintro ⟨⟨u, a⟩, hp⟩; dsimp only
      by_cases hu : u ∈ S₁
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte, ofB_toB]
    right_inv := by
      rintro (⟨⟨u, hu⟩, a⟩ | ⟨⟨u, hu⟩, b⟩) <;> dsimp only
      · have hu' : u ∈ S₁ := hSP.symm ▸ hu; simp only [hu', ↓reduceDIte]
      · have hu' : u ∉ S₁ := hu.2; simp only [hu', ↓reduceDIte, toB_ofB]
    map_rel_iff' := by
      rintro ⟨⟨u, a⟩, hp⟩ ⟨⟨v, b⟩, hq⟩; dsimp only
      by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁
      · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, sum_adj_inl]
        exact (adj_inl hu hv a b).symm
      · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, sum_adj, false_iff]
        exact not_adj_cross u v a b hp hq hu hv
      · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, sum_adj, false_iff]
        exact fun h ↦ not_adj_cross v u b a hq hp hv hu h.symm
      · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, sum_adj_inr]
        by_cases huv : u = v
        · subst huv; rw [disjointUnion_adj_mk_mk]; exact (adj_inr_same u hu a b hp hq).symm
        · have hne : (⟨⟨u, Set.mem_sdiff_of_mem (Set.mem_univ u) hu⟩, toB u a hu hp⟩ :
              Σ _ : ↑(Set.univ \ S₁), B).1 ≠
              (⟨⟨v, Set.mem_sdiff_of_mem (Set.mem_univ v) hv⟩, toB v b hv hq⟩ :
              Σ _ : ↑(Set.univ \ S₁), B).1 := fun h ↦ huv (congrArg Subtype.val h)
          exact ⟨fun h ↦ (not_disjointUnion_adj_of_ne _ hne h).elim,
            fun h ↦ (not_adj_inr_ne u v a b hu hv hp hq huv h).elim⟩ }

private lemma mem_nonIsolatedSet_lexProd_of_not_isTrueTwin [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) (H : SimpleGraph W) (p : V × W) :
    p ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet ↔
      p.1 ∈ strongResolvingBoundary G ∨ p.2 ∈ (twoCompl H).nonIsolatedSet := by
  rcases p with ⟨u, a⟩
  rw [mem_nonIsolatedSet]
  constructor
  · rintro ⟨⟨v, b⟩, h⟩
    rw [strongResolvingGraph_adj] at h
    by_cases huv : u = v
    · subst huv; exact Or.inr ((mem_nonIsolatedSet (twoCompl H) a).mpr
        ⟨b, (isMutuallyMaximallyDistant_lexProd_same_fst_iff hG H u a b).mp h.2⟩)
    · exact Or.inl ((mem_strongResolvingBoundary_iff G u).mpr
        ⟨v, Ne.symm huv, ((isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG H huv a b).mp h.2).1⟩)
  · rintro (hu | ha)
    · obtain ⟨v, hvu, hm⟩ := (mem_strongResolvingBoundary_iff G u).mp hu
      have hnadj : ¬ G.Adj u v := fun hadj ↦
        htw u v ((adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin G).mp ⟨hadj, hm⟩)
      exact ⟨(v, a), (strongResolvingGraph_adj _ _ _).mpr ⟨fun h ↦ hvu (congrArg Prod.fst h).symm,
        (isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG H hvu.symm a a).mpr ⟨hm, Or.inl hnadj⟩⟩⟩
    · obtain ⟨b, hab⟩ := (mem_nonIsolatedSet (twoCompl H) a).mp ha
      exact ⟨(u, b), (strongResolvingGraph_adj _ _ _).mpr ⟨fun h ↦
        (twoCompl H).ne_of_adj hab (congrArg Prod.snd h),
        (isMutuallyMaximallyDistant_lexProd_same_fst_iff hG H u a b).mpr hab⟩⟩

/-- Strong resolving isomorphism for `G.lexProd H` when `G` is connected, nontrivial, and
true-twin-free. -/
noncomputable def propLexSROne [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) (H : SimpleGraph W) :
    strongResolvingNonIsoGraph (G.lexProd H) ≃g
      ((strongResolvingNonIsoGraph G).lexProd (twoCompl H)) ⊕g
        disjointUnion (fun _ : ↑(Set.univ \ strongResolvingBoundary G) ↦
          deleteIsolated (twoCompl H)) :=
  lexProdPartitionIso (strongResolvingNonIsoGraph (G.lexProd H))
    (strongResolvingBoundary G) G.strongResolvingGraph.nonIsolatedSet
    (strongResolvingBoundary_def G) (strongResolvingNonIsoGraph G) (twoCompl H)
    (deleteIsolated (twoCompl H))
    (fun hu a ↦ (mem_nonIsolatedSet_lexProd_of_not_isTrueTwin hG htw H _).mpr (Or.inl hu))
    (fun u a hu hp ↦
      ⟨a, ((mem_nonIsolatedSet_lexProd_of_not_isTrueTwin hG htw H (u, a)).mp hp).resolve_left hu⟩)
    Subtype.val (fun _ b ↦ (mem_nonIsolatedSet_lexProd_of_not_isTrueTwin hG htw H _).mpr
      (Or.inr b.2))
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun {u v} hu hv a b ↦ by
      by_cases huv : u = v
      · subst huv
        rw [strongResolvingNonIso_lexProd_same_fst_iff hG H, lexProd_adj]
        dsimp only; simp
      · rw [strongResolvingNonIsoGraph_adj, lexProd_adj, strongResolvingNonIsoGraph_adj]
        dsimp only; simp only [ne_eq, Subtype.ext_iff, Prod.mk.injEq]
        rw [isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG H huv a b]
        refine ⟨fun ⟨_, hm, _⟩ ↦ Or.inl ⟨huv, hm⟩, ?_⟩
        rintro (⟨_, hm⟩ | ⟨heq, _⟩)
        · exact ⟨fun h ↦ huv h.1, hm, Or.inl fun hadj ↦
            htw u v ((adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin G).mp ⟨hadj, hm⟩)⟩
        · exact (huv heq).elim)
    (fun _ _ _ _ _ _ hu hv hadj ↦
      false_of_lexProd_adj_notMem_boundary hG H (ne_of_mem_of_not_mem hu hv).symm hv hadj.symm)
    (fun u _ a b hp hq ↦ by
      rw [deleteIsolated_adj]
      exact strongResolvingNonIso_lexProd_same_fst_iff hG H hp hq)
    (fun _ _ _ _ hu _ _ _ huv hadj ↦
      false_of_lexProd_adj_notMem_boundary hG H huv hu hadj)

@[simp]
theorem propLexSROne_symm_apply_inl [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) (H : SimpleGraph W)
    (u : G.strongResolvingGraph.nonIsolatedSet) (a : W) :
    ((propLexSROne hG htw H).symm (Sum.inl (u, a))).1 = (u.1, a) := by
  rw [propLexSROne, lexProdPartitionIso]; rfl

@[simp]
theorem propLexSROne_symm_apply_inr [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) (H : SimpleGraph W)
    (u : ↑(Set.univ \ strongResolvingBoundary G)) (a : (twoCompl H).nonIsolatedSet) :
    ((propLexSROne hG htw H).symm (Sum.inr ⟨u, a⟩)).1 = (u.1, a.1) := by
  rw [propLexSROne, lexProdPartitionIso]; rfl

private lemma mem_nonIsolatedSet_lexProd_top [Nontrivial V] [Nontrivial W] {G : SimpleGraph V}
    (hG : G.Connected) (p : V × W) :
    p ∈ (G.lexProd (⊤ : SimpleGraph W)).strongResolvingGraph.nonIsolatedSet := by
  rcases p with ⟨u, a⟩
  obtain ⟨b, hab⟩ := exists_ne a
  refine (mem_nonIsolatedSet _ _).mpr ⟨(u, b), (strongResolvingGraph_adj _ _ _).mpr
    ⟨fun h ↦ hab (congrArg Prod.snd h).symm, ?_⟩⟩
  rw [isMutuallyMaximallyDistant_lexProd_same_fst_iff hG ⊤ u a b, twoCompl_top, top_adj]
  exact hab.symm

/-- Strong resolving isomorphism for `G.lexProd (⊤ : SimpleGraph W)` when `G` is connected on a
nontrivial vertex type and `W` is nontrivial. -/
noncomputable def propLexSRTwo [Nontrivial V] [Nontrivial W] {G : SimpleGraph V}
    (hG : G.Connected) :
    strongResolvingNonIsoGraph (G.lexProd (⊤ : SimpleGraph W)) ≃g
      ((strongResolvingNonIsoGraph G).lexProd (⊤ : SimpleGraph W)) ⊕g
        disjointUnion (fun _ : ↑(Set.univ \ strongResolvingBoundary G) ↦ (⊤ : SimpleGraph W)) :=
  lexProdPartitionIso (strongResolvingNonIsoGraph (G.lexProd (⊤ : SimpleGraph W)))
    (strongResolvingBoundary G) G.strongResolvingGraph.nonIsolatedSet
    (strongResolvingBoundary_def G) (strongResolvingNonIsoGraph G) (⊤ : SimpleGraph W)
    (⊤ : SimpleGraph W)
    (fun _ a ↦ mem_nonIsolatedSet_lexProd_top hG (_, a))
    (fun _ a _ _ ↦ a) id (fun _ b ↦ mem_nonIsolatedSet_lexProd_top hG (_, b))
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun {u v} hu hv a b ↦ by
      by_cases huv : u = v
      · subst huv
        rw [strongResolvingNonIso_lexProd_same_fst_iff hG ⊤, twoCompl_top, lexProd_adj]
        dsimp only; simp
      · rw [strongResolvingNonIsoGraph_adj, lexProd_adj, strongResolvingNonIsoGraph_adj]
        dsimp only; simp only [ne_eq, Subtype.ext_iff, Prod.mk.injEq]
        rw [isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG ⊤ huv a b]
        refine ⟨fun ⟨_, hm, _⟩ ↦ Or.inl ⟨huv, hm⟩, ?_⟩
        rintro (⟨_, hm⟩ | ⟨heq, _⟩)
        · exact ⟨fun h ↦ huv h.1, hm, Or.inr ⟨IsUniversal.top, IsUniversal.top⟩⟩
        · exact (huv heq).elim)
    (fun _ _ _ _ _ _ hu hv hadj ↦
      false_of_lexProd_adj_notMem_boundary hG ⊤ (ne_of_mem_of_not_mem hu hv).symm hv hadj.symm)
    (fun _ _ _ _ hp hq ↦
      (strongResolvingNonIso_lexProd_same_fst_iff hG ⊤ hp hq).trans (by rw [twoCompl_top]))
    (fun _ _ _ _ hu _ _ _ huv hadj ↦
      false_of_lexProd_adj_notMem_boundary hG ⊤ huv hu hadj)

@[simp]
theorem propLexSRTwo_symm_apply_inl [Nontrivial V] [Nontrivial W] {G : SimpleGraph V}
    (hG : G.Connected) (u : G.strongResolvingGraph.nonIsolatedSet) (a : W) :
    ((propLexSRTwo (W := W) hG).symm (Sum.inl (u, a))).1 = (u.1, a) := by
  rw [propLexSRTwo, lexProdPartitionIso]; rfl

@[simp]
theorem propLexSRTwo_symm_apply_inr [Nontrivial V] [Nontrivial W] {G : SimpleGraph V}
    (hG : G.Connected) (u : ↑(Set.univ \ strongResolvingBoundary G)) (a : W) :
    ((propLexSRTwo (W := W) hG).symm (Sum.inr ⟨u, a⟩)).1 = (u.1, a) := by
  rw [propLexSRTwo, lexProdPartitionIso]; rfl

private lemma mem_nonIsolatedSet_lexProd_of_not_isUniversal [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) (p : V × W) :
    p ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet := by
  rcases p with ⟨u, a⟩
  have ha : a ∈ (twoCompl H).nonIsolatedSet := by
    rw [nonIsolatedSet_twoCompl_eq_univ hHu]; exact Set.mem_univ a
  obtain ⟨b, hab⟩ := (mem_nonIsolatedSet (twoCompl H) a).mp ha
  exact (mem_nonIsolatedSet _ _).mpr ⟨(u, b), (strongResolvingGraph_adj _ _ _).mpr
    ⟨fun h ↦ (twoCompl H).ne_of_adj hab (congrArg Prod.snd h),
      (isMutuallyMaximallyDistant_lexProd_same_fst_iff hG H u a b).mpr hab⟩⟩

/-- Strong resolving isomorphism for `(⊤ : SimpleGraph V).lexProd H` when `V` is nontrivial and
`H` has no universal vertex. -/
def propLexSRThree [Nontrivial V] {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) :
    strongResolvingNonIsoGraph ((⊤ : SimpleGraph V).lexProd H) ≃g
      disjointUnion (fun _ : V ↦ twoCompl H) where
  toFun p := ⟨p.1.1, p.1.2⟩
  invFun p :=
    ⟨(p.1, p.2), mem_nonIsolatedSet_lexProd_of_not_isUniversal connected_top hHu (p.1, p.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨⟨u, a⟩, hp⟩; rcases q with ⟨⟨v, b⟩, hq⟩
    simp only [Equiv.coe_fn_mk]
    by_cases huv : u = v
    · subst huv
      rw [disjointUnion_adj_mk_mk,
        strongResolvingNonIso_lexProd_same_fst_iff connected_top H hp hq]
    · rw [strongResolvingNonIsoGraph_adj]
      have hne : (⟨u, a⟩ : Σ _ : V, W).1 ≠ (⟨v, b⟩ : Σ _ : V, W).1 := huv
      refine ⟨fun h ↦ (not_disjointUnion_adj_of_ne _ hne h).elim, fun ⟨_, hm⟩ ↦ ?_⟩
      rcases ((isMutuallyMaximallyDistant_lexProd_ne_fst_iff connected_top H huv a b).mp hm).2
        with hn | ⟨ha, _⟩
      · exact (hn ((top_adj u v).mpr huv)).elim
      · exact (hHu a ha).elim

@[simp]
theorem propLexSRThree_apply [Nontrivial V] {H : SimpleGraph W}
    (hHu : ∀ w : W, ¬ H.IsUniversal w)
    (p : ((⊤ : SimpleGraph V).lexProd H).strongResolvingGraph.nonIsolatedSet) :
    propLexSRThree hHu p = ⟨p.1.1, p.1.2⟩ := by
  rw [propLexSRThree]; rfl

@[simp]
theorem propLexSRThree_symm_apply [Nontrivial V] {H : SimpleGraph W}
    (hHu : ∀ w : W, ¬ H.IsUniversal w) (p : Σ _ : V, W) :
    ((propLexSRThree hHu).symm p).1 = (p.1, p.2) := by
  rw [propLexSRThree]; rfl

private lemma mmd_and_not_adj_iff_mmd_and_ne_closedNbr {G : SimpleGraph V} {H : SimpleGraph W}
    (hHu : ∀ w : W, ¬ H.IsUniversal w) {x y : V} (hxy : x ≠ y) (a b : W) :
    (G.IsMutuallyMaximallyDistant x y ∧ (¬ G.Adj x y ∨ (H.IsUniversal a ∧ H.IsUniversal b))) ↔
      (G.IsMutuallyMaximallyDistant x y ∧
        insert x (G.neighborSet x) ≠ insert y (G.neighborSet y)) := by
  refine and_congr_right fun hm ↦ ⟨fun hor heq ↦ ?_, fun hN ↦ Or.inl fun hadj ↦ hN ?_⟩
  · exact (hor.resolve_right (fun ⟨ha, _⟩ ↦ hHu a ha))
      (isTrueTwin_iff_insert_neighborSet_eq.mpr ⟨hxy, heq⟩).adj
  · exact (isTrueTwin_iff_insert_neighborSet_eq.mp
      ((adj_and_isMutuallyMaximallyDistant_iff_isTrueTwin G).mp ⟨hadj, hm⟩)).2

private lemma false_of_lexProd_adj_notMem_tfBoundary [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) {u v : V} {a b : W}
    {hp : (u, a) ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet}
    {hq : (v, b) ∈ (G.lexProd H).strongResolvingGraph.nonIsolatedSet}
    (huv : u ≠ v) (hu : u ∉ tfBoundary G)
    (hadj : (strongResolvingNonIsoGraph (G.lexProd H)).Adj ⟨(u, a), hp⟩ ⟨(v, b), hq⟩) :
    False := by
  rw [strongResolvingNonIsoGraph_adj] at hadj
  have hm' := (mmd_and_not_adj_iff_mmd_and_ne_closedNbr hHu huv a b).mp
    ((isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG H huv a b).mp hadj.2)
  exact hu ((mem_tfBoundary_iff G u).mpr ⟨v, hm'.1, hm'.2⟩)

/-- Strong resolving isomorphism for `G.lexProd H` when `G` is connected on a nontrivial vertex
type and `H` has no universal vertex. -/
noncomputable def propLexSRFour [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) :
    strongResolvingNonIsoGraph (G.lexProd H) ≃g
      ((strongResolvingTFGraph G).lexProd (twoCompl H)) ⊕g
        disjointUnion (fun _ : ↑(Set.univ \ tfBoundary G) ↦ twoCompl H) :=
  lexProdPartitionIso (strongResolvingNonIsoGraph (G.lexProd H))
    (tfBoundary G) (tfBoundary G) rfl (strongResolvingTFGraph G) (twoCompl H) (twoCompl H)
    (fun _ a ↦ mem_nonIsolatedSet_lexProd_of_not_isUniversal hG hHu (_, a))
    (fun _ a _ _ ↦ a) id (fun _ b ↦ mem_nonIsolatedSet_lexProd_of_not_isUniversal hG hHu (_, b))
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun {u v} hu hv a b ↦ by
      by_cases huv : u = v
      · subst huv
        rw [strongResolvingNonIso_lexProd_same_fst_iff hG H, lexProd_adj,
          strongResolvingTFGraph_adj]
        dsimp only; simp
      · rw [strongResolvingNonIsoGraph_adj, lexProd_adj, strongResolvingTFGraph_adj]
        dsimp only; simp only [ne_eq, Subtype.ext_iff, Prod.mk.injEq]
        rw [isMutuallyMaximallyDistant_lexProd_ne_fst_iff hG H huv a b,
          mmd_and_not_adj_iff_mmd_and_ne_closedNbr hHu huv a b]
        refine ⟨fun ⟨_, hm, hN⟩ ↦ Or.inl ⟨hm, hN⟩, ?_⟩
        rintro (⟨hm, hN⟩ | ⟨heq, _⟩)
        · exact ⟨fun h ↦ huv h.1, hm, hN⟩
        · exact (huv heq).elim)
    (fun _ _ _ _ _ _ hu hv hadj ↦
      false_of_lexProd_adj_notMem_tfBoundary hG hHu (ne_of_mem_of_not_mem hu hv).symm hv hadj.symm)
    (fun _ _ _ _ hp hq ↦ strongResolvingNonIso_lexProd_same_fst_iff hG H hp hq)
    (fun _ _ _ _ hu _ _ _ huv hadj ↦ false_of_lexProd_adj_notMem_tfBoundary hG hHu huv hu hadj)

@[simp]
theorem propLexSRFour_symm_apply_inl [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w) (u : tfBoundary G) (a : W) :
    ((propLexSRFour hG hHu).symm (Sum.inl (u, a))).1 = (u.1, a) := by
  rw [propLexSRFour, lexProdPartitionIso]; rfl

@[simp]
theorem propLexSRFour_symm_apply_inr [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {H : SimpleGraph W} (hHu : ∀ w : W, ¬ H.IsUniversal w)
    (u : ↑(Set.univ \ tfBoundary G)) (a : W) :
    ((propLexSRFour hG hHu).symm (Sum.inr ⟨u, a⟩)).1 = (u.1, a) := by
  rw [propLexSRFour, lexProdPartitionIso]; rfl

end LexProdStrongResolving

end Papers.arxiv_2408_15951
