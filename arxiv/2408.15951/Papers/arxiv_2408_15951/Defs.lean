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

public import PaperLib.Combinatorics.GeneralPosition.StrongResolving
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.LexProduct
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Shared Definitions and Graph Calculus for `arXiv:2408.15951v1`

Core paper-local graph constructions and reusable clique/metric/twin glue for formalizing
Dokyeesun, Klavžar, Kuziak, and Tian (2024), *"General position problems in strong and
lexicographic products of graphs"*:

- `trueTwinReduced`: $G_{\mathrm{tt}}^-$, obtained from `G` by deleting true-twin edges.
- `twoCompl`: $G_{\overline{2}}$, where distinct `u, v` are adjacent iff `d_G(u, v) ≥ 2` or
  `G.IsTrueTwin u v`.
- `deleteIsolated`: $G'$, deleting all isolated vertices (`G.nonIsolatedSet`).
- `strongResolvingBoundary` ($\partial(G)$), `strongResolvingBoundaryNum` ($b(G)$), and
  `strongResolvingNonIsoGraph` ($G'_{\mathrm{SR}}$).
- `tfBoundary` ($\partial_{\mathrm{TF}}(G)$) and `strongResolvingTFGraph` ($G'_{\mathrm{SRS}}$).
- General clique-number identities `cliqueNum_lexProd` (Došlić–Ghorbani–Hosseinzadeh 2013) and
  `cliqueNum_disjointUnion`.
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph

section TrueTwinAndTwoCompl

variable {V : Type*}

/-- The graph $G_{\mathrm{tt}}^-$ obtained from `G` by removing every edge whose endpoints are
true twins in `G`. -/
def trueTwinReduced (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ G.IsTrueTwin u v
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun ht ↦ h2 ht.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

/-- Definitional expansion of `trueTwinReduced`. -/
lemma trueTwinReduced_def (G : SimpleGraph V) (u v : V) :
    (trueTwinReduced G).Adj u v = (G.Adj u v ∧ ¬ G.IsTrueTwin u v) := by
  rw [trueTwinReduced]

/-- Adjacency characterization of `trueTwinReduced`. -/
@[simp, grind =]
theorem trueTwinReduced_adj (G : SimpleGraph V) (u v : V) :
    (trueTwinReduced G).Adj u v ↔ G.Adj u v ∧ ¬ G.IsTrueTwin u v := by
  rw [trueTwinReduced_def]

/-- `trueTwinReduced G` is a spanning subgraph of `G`. -/
theorem trueTwinReduced_le (G : SimpleGraph V) : trueTwinReduced G ≤ G :=
  fun _ _ h ↦ h.1

/-- If `G` has no true twins, then `trueTwinReduced G = G`. -/
theorem trueTwinReduced_eq_self {G : SimpleGraph V} (h : ∀ u v : V, ¬ G.IsTrueTwin u v) :
    trueTwinReduced G = G := by
  ext u v
  simp [h u v]

/-- Removing true-twin edges from a complete graph yields the edgeless graph `⊥`. -/
@[simp]
theorem trueTwinReduced_top (V : Type*) : trueTwinReduced (⊤ : SimpleGraph V) = ⊥ := by
  ext u v
  simp only [trueTwinReduced_adj, top_adj, isTrueTwin_top_iff, bot_adj]
  tauto

/-- The graph $G_{\overline{2}}$ on `V` where distinct vertices `u, v` are adjacent iff
either `d_G(u, v) ≥ 2` (i.e., `¬ G.Adj u v`) or `u` and `v` are true twins in `G`. -/
def twoCompl (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (¬ G.Adj u v ∨ G.IsTrueTwin u v)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.imp (fun hn hadj ↦ hn hadj.symm) IsTrueTwin.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `twoCompl`. -/
lemma twoCompl_def (G : SimpleGraph V) (u v : V) :
    (twoCompl G).Adj u v = (u ≠ v ∧ (¬ G.Adj u v ∨ G.IsTrueTwin u v)) := by
  rw [twoCompl]

/-- Adjacency characterization of `twoCompl`. -/
@[simp, grind =]
theorem twoCompl_adj (G : SimpleGraph V) (u v : V) :
    (twoCompl G).Adj u v ↔ u ≠ v ∧ (¬ G.Adj u v ∨ G.IsTrueTwin u v) := by
  rw [twoCompl_def]

/-- Extended-distance formulation of `twoCompl`: distinct vertices `u, v` are adjacent in
`twoCompl G` iff either `2 ≤ G.edist u v` or `G.IsTrueTwin u v`. -/
theorem twoCompl_adj_iff_edist (G : SimpleGraph V) (u v : V) :
    (twoCompl G).Adj u v ↔ u ≠ v ∧ (2 ≤ G.edist u v ∨ G.IsTrueTwin u v) := by
  rw [twoCompl_adj, and_congr_right_iff]
  intro huv
  refine or_congr_left ?_
  constructor
  · intro hn
    by_contra! hlt
    have hle1 : G.edist u v ≤ 1 := by
      rw [← one_add_one_eq_two] at hlt
      exact Order.le_of_lt_add_one hlt
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · exact hn hadj
    · exact huv heq
  · intro hle hadj
    rw [edist_eq_one_iff_adj.mpr hadj] at hle
    exact absurd hle (by decide)

/-- Distance formulation of `twoCompl` on connected graphs. -/
theorem twoCompl_adj_iff_dist {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    (twoCompl G).Adj u v ↔ u ≠ v ∧ (2 ≤ G.dist u v ∨ G.IsTrueTwin u v) := by
  rw [twoCompl_adj_iff_edist, and_congr_right_iff]
  intro _
  rw [← (hG u v).coe_dist_eq_edist]
  norm_cast

/-- The exact complement identity `twoCompl G = (trueTwinReduced G)ᶜ`. -/
theorem twoCompl_eq_compl_trueTwinReduced (G : SimpleGraph V) :
    twoCompl G = (trueTwinReduced G)ᶜ := by
  ext u v
  simp only [twoCompl_adj, compl_adj, trueTwinReduced_adj, not_and, not_not]
  tauto

/-- `twoCompl (⊤ : SimpleGraph V) = ⊤`. -/
@[simp]
theorem twoCompl_top (V : Type*) : twoCompl (⊤ : SimpleGraph V) = ⊤ := by
  rw [twoCompl_eq_compl_trueTwinReduced, trueTwinReduced_top, compl_bot]

/-- A vertex `u` is isolated in `twoCompl G` iff `G.IsUniversal u` and no vertex is a true twin
of `u`. -/
theorem not_mem_nonIsolatedSet_twoCompl_iff {G : SimpleGraph V} {u : V} :
    u ∉ (twoCompl G).nonIsolatedSet ↔ G.IsUniversal u ∧ ∀ v : V, ¬ G.IsTrueTwin u v := by
  simp only [mem_nonIsolatedSet, twoCompl_adj, not_exists, not_and, not_or, not_not, IsUniversal]
  exact ⟨fun h ↦ ⟨fun v huv ↦ (h v huv).1, fun v ht ↦ (h v ht.ne).2 ht⟩,
    fun ⟨hu, htw⟩ v hne ↦ ⟨hu hne, htw v⟩⟩

/-- When `G` has no universal vertex, `(twoCompl G).nonIsolatedSet = Set.univ`. -/
theorem nonIsolatedSet_twoCompl_eq_univ {G : SimpleGraph V} (hnu : ∀ v : V, ¬ G.IsUniversal v) :
    (twoCompl G).nonIsolatedSet = Set.univ := by
  ext u
  refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
  by_contra h
  exact hnu u (not_mem_nonIsolatedSet_twoCompl_iff.mp h).1

/-- On a nonempty vertex type without universal vertices, `twoCompl G ≠ ⊥`. -/
theorem twoCompl_ne_bot_of_nonempty_of_not_isUniversal [Nonempty V] {G : SimpleGraph V}
    (hnu : ∀ v : V, ¬ G.IsUniversal v) : twoCompl G ≠ ⊥ := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hmem : u ∈ (twoCompl G).nonIsolatedSet := by
    rw [nonIsolatedSet_twoCompl_eq_univ hnu]
    exact Set.mem_univ u
  obtain ⟨v, hv⟩ := (mem_nonIsolatedSet (twoCompl G) u).mp hmem
  intro hbot
  rw [hbot, bot_adj] at hv
  exact hv

end TrueTwinAndTwoCompl

section DeleteIsolated

variable {V : Type*}

/-- The graph `G'` obtained from `G` by deleting all isolated vertices (`G.nonIsolatedSet`). -/
def deleteIsolated (G : SimpleGraph V) : SimpleGraph G.nonIsolatedSet :=
  G.induce G.nonIsolatedSet

/-- Definitional identity `deleteIsolated G = G.induce G.nonIsolatedSet`. -/
lemma deleteIsolated_eq_induce (G : SimpleGraph V) :
    deleteIsolated G = G.induce G.nonIsolatedSet := by
  rw [deleteIsolated]

/-- Adjacency characterization of `deleteIsolated`. -/
@[simp, grind =]
theorem deleteIsolated_adj (G : SimpleGraph V) (u v : G.nonIsolatedSet) :
    (deleteIsolated G).Adj u v ↔ G.Adj u.1 v.1 := by
  rw [deleteIsolated_eq_induce, induce_adj]

/-- Deleting isolated vertices cannot increase the clique number. -/
theorem cliqueNum_deleteIsolated_le [Finite V] (G : SimpleGraph V) :
    (deleteIsolated G).cliqueNum ≤ G.cliqueNum := by
  rw [deleteIsolated_eq_induce]
  exact G.cliqueNum_induce_le G.nonIsolatedSet

/-- Removing isolated vertices preserves `cliqueNum` whenever `G ≠ ⊥`. -/
theorem cliqueNum_deleteIsolated_of_ne_bot [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (deleteIsolated G).cliqueNum = G.cliqueNum := by
  classical
  refine le_antisymm (cliqueNum_deleteIsolated_le G) ?_
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hall
    exact hG (by ext u v; simp [hall u v])
  obtain ⟨u₀, v₀, huv₀⟩ := hex
  have h2 : 2 ≤ S.card := by
    have hcl : G.IsClique (({u₀, v₀} : Finset V) : Set V) := by
      intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact huv₀
      · exact huv₀.symm
      · exact (hne rfl).elim
    have hle : ({u₀, v₀} : Finset V).card ≤ G.cliqueNum := hcl.card_le_cliqueNum
    rw [Finset.card_pair huv₀.ne] at hle
    exact hle.trans hS.card_eq.symm.le
  have hmem : ∀ x ∈ S, x ∈ G.nonIsolatedSet := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    by_cases hxa : x = a
    · exact (mem_nonIsolatedSet G x).mpr ⟨b, hS.isClique hx hb (hxa ▸ hab)⟩
    · exact (mem_nonIsolatedSet G x).mpr ⟨a, hS.isClique hx ha hxa⟩
  let f : S → G.nonIsolatedSet := fun x ↦ ⟨x.1, hmem x.1 x.2⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : G.nonIsolatedSet ↦ z.1) h)
  let T : Finset G.nonIsolatedSet := S.attach.image f
  have hTcl : (deleteIsolated G).IsClique (T : Set G.nonIsolatedSet) := by
    intro a ha b hb hab
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hne : a' ≠ b' := fun h ↦ hab (Subtype.ext h)
    exact (deleteIsolated_adj G _ _).mpr (hS.isClique ha' hb' hne)
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach]
  rw [← hS.card_eq, ← hTcard]
  exact hTcl.card_le_cliqueNum

/-- When `G.nonIsolatedSet = Set.univ`, `deleteIsolated G` is canonically isomorphic to `G`. -/
def deleteIsolatedIsoSelf {G : SimpleGraph V} (h : G.nonIsolatedSet = Set.univ) :
    deleteIsolated G ≃g G where
  toFun x := x.1
  invFun x := ⟨x, h ▸ Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    exact deleteIsolated_adj G u v

@[simp]
theorem deleteIsolatedIsoSelf_apply {G : SimpleGraph V} (h : G.nonIsolatedSet = Set.univ)
    (x : G.nonIsolatedSet) : deleteIsolatedIsoSelf h x = x.1 := by
  rw [deleteIsolatedIsoSelf]
  rfl

end DeleteIsolated

section StrongResolvingBoundary

variable {V : Type*}

/-- The boundary $\partial(G)$ of `G`: vertices that are MMD with at least one other vertex
(equivalently, non-isolated vertices of `G.strongResolvingGraph`). -/
def strongResolvingBoundary (G : SimpleGraph V) : Set V :=
  G.strongResolvingGraph.nonIsolatedSet

/-- Definitional expansion of `strongResolvingBoundary`. -/
lemma strongResolvingBoundary_def (G : SimpleGraph V) :
    strongResolvingBoundary G = G.strongResolvingGraph.nonIsolatedSet := by
  rw [strongResolvingBoundary]

/-- Membership characterization for `strongResolvingBoundary`. -/
@[simp, grind =]
theorem mem_strongResolvingBoundary_iff (G : SimpleGraph V) (v : V) :
    v ∈ strongResolvingBoundary G ↔ ∃ w : V, w ≠ v ∧ G.IsMutuallyMaximallyDistant v w := by
  simp only [strongResolvingBoundary_def, mem_nonIsolatedSet, strongResolvingGraph_adj]
  exact ⟨fun ⟨w, hvw, hm⟩ ↦ ⟨w, hvw.symm, hm⟩, fun ⟨w, hwv, hm⟩ ↦ ⟨w, hwv.symm, hm⟩⟩

/-- In a connected graph on a nontrivial vertex type, `v ∈ strongResolvingBoundary G` iff there
exists `w` such that `v` and `w` are MMD in `G`. -/
theorem mem_strongResolvingBoundary_iff_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    v ∈ strongResolvingBoundary G ↔ ∃ w : V, G.IsMutuallyMaximallyDistant v w := by
  simp only [strongResolvingBoundary_def, mem_nonIsolatedSet, hG.strongResolvingGraph_adj_iff]

/-- The boundary cardinality $b(G) = |\partial(G)|$. -/
noncomputable def strongResolvingBoundaryNum (G : SimpleGraph V) : ℕ :=
  (strongResolvingBoundary G).ncard

/-- Definitional expansion of `strongResolvingBoundaryNum`. -/
lemma strongResolvingBoundaryNum_def (G : SimpleGraph V) :
    strongResolvingBoundaryNum G = (strongResolvingBoundary G).ncard := by
  rw [strongResolvingBoundaryNum]

/-- On a finite vertex type, `strongResolvingBoundaryNum G ≤ Nat.card V`. -/
theorem strongResolvingBoundaryNum_le_card [Finite V] (G : SimpleGraph V) :
    strongResolvingBoundaryNum G ≤ Nat.card V := by
  rw [strongResolvingBoundaryNum_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- Every outer general position set `S` of cardinality at least `2` in a connected graph is
contained in `strongResolvingBoundary G`. -/
theorem IsOuterGeneralPositionSet.subset_strongResolvingBoundary {G : SimpleGraph V}
    (hG : G.Connected) {S : Set V} (hS : G.IsOuterGeneralPositionSet S) (h2 : 2 ≤ S.ncard) :
    S ⊆ strongResolvingBoundary G := by
  have _ : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hcl : G.strongResolvingGraph.IsClique S :=
    (hG.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph S).mp hS
  intro v hv
  have hsub : (S \ {v}).ncard ≠ 0 := by
    rw [Set.ncard_sdiff_singleton_of_mem hv]
    omega
  obtain ⟨w, hw, hwv⟩ := Set.nonempty_of_ncard_ne_zero hsub
  have hadj : G.strongResolvingGraph.Adj v w := hcl hv hw (fun h ↦ hwv h.symm)
  exact (mem_strongResolvingBoundary_iff G v).mpr
    ⟨w, fun h ↦ hwv h, ((strongResolvingGraph_adj G v w).mp hadj).2⟩

/-- In a finite connected graph on a nontrivial vertex type,
`G.outerGeneralPositionNumber ≤ strongResolvingBoundaryNum G`. -/
theorem outerGeneralPositionNumber_le_strongResolvingBoundaryNum [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.outerGeneralPositionNumber ≤ strongResolvingBoundaryNum G := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isOuterGeneralPositionSet_ncard_eq
  have h2 : 2 ≤ S.ncard := hcard ▸ hG.two_le_outerGeneralPositionNumber
  rw [← hcard, strongResolvingBoundaryNum_def]
  exact Set.ncard_le_ncard
    (IsOuterGeneralPositionSet.subset_strongResolvingBoundary hG hS h2) (Set.toFinite _)

/-- In a connected graph, no cut vertex belongs to `strongResolvingBoundary G`. -/
theorem notMem_strongResolvingBoundary_of_isCutVertex {G : SimpleGraph V} (hG : G.Connected)
    {u : V} (hcut : G.IsCutVertex u) : u ∉ strongResolvingBoundary G := by
  classical
  rw [mem_strongResolvingBoundary_iff]
  rintro ⟨v, hvu, hm⟩
  obtain ⟨a, b, hau, hbu, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
  have hvc : ∃ c : V, c ≠ u ∧ ∀ p : G.Walk v c, u ∈ p.support := by
    by_contra! hex
    obtain ⟨p₁, hp₁⟩ := hex a hau
    obtain ⟨p₂, hp₂⟩ := hex b hbu
    have hmem := hall (p₁.reverse.append p₂)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hp₁ hp₂
  obtain ⟨c, hcu, hvc_mem⟩ := hvc
  obtain ⟨q, hqpath, _⟩ := hG.exists_path_of_dist c u
  generalize hq : q.reverse = qr at *
  rcases qr with _ | @⟨_, x, _, hux, r⟩
  · exact absurd rfl hcu
  · have hr_avoid : u ∉ r.support := by
      have hnd : q.reverse.IsPath := hqpath.reverse
      rw [hq] at hnd
      exact hnd.start_notMem_tail_support
    have hvx_mem : ∀ w : G.Walk v x, u ∈ w.support := by
      intro w
      have hmem := hvc_mem (w.append r)
      rw [Walk.mem_support_append_iff] at hmem
      exact hmem.resolve_right hr_avoid
    obtain ⟨w, _, hwlen⟩ := hG.exists_path_of_dist v x
    have huw : u ∈ w.support := hvx_mem w
    let w₁ := w.takeUntil u huw
    let w₂ := w.dropUntil u huw
    have hsum : w₁.length + w₂.length = G.dist v x := by
      rw [← Walk.length_append, w.take_spec huw, hwlen]
    have hpos : 1 ≤ w₂.length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hux.ne)
    have hdvx : G.dist v u < G.dist v x := by
      have hle1 : G.dist v u ≤ w₁.length := dist_le w₁
      omega
    have hmax :=
      (isMaximallyDistant_iff_dist (hG u v)).mp hm.1 x ((mem_neighborSet G u x).mpr hux)
    rw [dist_comm (u := u) (v := v)] at hmax
    omega

/-- In a finite connected graph on a nontrivial vertex type, every simplicial vertex belongs to
`strongResolvingBoundary G`. -/
theorem simplicialVerts_subset_strongResolvingBoundary [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.simplicialVerts ⊆ strongResolvingBoundary G := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  intro u hu
  rw [mem_simplicialVerts_iff, isSimplicial_iff] at hu
  obtain ⟨v, _, hvmax⟩ := Finset.univ.exists_max_image (G.dist u) Finset.univ_nonempty
  obtain ⟨z₀, hz₀⟩ := exists_ne u
  have hpos_dist : 1 ≤ G.dist u v :=
    lt_of_lt_of_le (hG.pos_dist_of_ne hz₀.symm) (hvmax z₀ (Finset.mem_univ z₀))
  have huv : v ≠ u := fun h ↦ by simp [h] at hpos_dist
  refine (mem_strongResolvingBoundary_iff G u).mpr ⟨v, huv, ?_, ?_⟩
  · rw [isMaximallyDistant_iff_dist (hG u v)]
    intro x hx
    rw [mem_neighborSet] at hx
    obtain ⟨p, _, hplen⟩ := hG.exists_path_of_dist u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ z _ huz q =>
      have hdzv : G.dist z v ≤ G.dist u v - 1 := by
        have hqle : G.dist z v ≤ q.length := dist_le q
        simp only [Walk.length_cons] at hplen
        omega
      by_cases hxz : x = z
      · subst hxz
        rw [dist_comm]
        omega
      · have hadj : G.Adj x z := hu hx ((mem_neighborSet G u z).mpr huz) hxz
        have htri : G.dist x v ≤ 1 + G.dist z v := by
          simpa [dist_eq_one_iff_adj.mpr hadj] using hG.dist_triangle (u := x) (v := z) (w := v)
        rw [dist_comm]
        omega
  · rw [isMaximallyDistant_iff_dist (hG v u)]
    intro w _
    rw [dist_comm (u := v) (v := u)]
    exact hvmax w (Finset.mem_univ w)

/-- In a finite connected block graph on a nontrivial vertex type,
`strongResolvingBoundary G = G.simplicialVerts`. -/
theorem strongResolvingBoundary_eq_simplicialVerts_of_isBlockGraph [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hBG : PaperLib.SimpleGraph.IsBlockGraph G) :
    strongResolvingBoundary G = G.simplicialVerts := by
  refine Set.Subset.antisymm ?_ (simplicialVerts_subset_strongResolvingBoundary hG)
  intro u hu
  by_contra hns
  have hcut : G.IsCutVertex u := by
    by_contra hnc
    exact hns (IsBlockGraph.isSimplicial_of_not_isCutVertex hG hBG hnc)
  exact notMem_strongResolvingBoundary_of_isCutVertex hG hcut hu

/-- In a finite connected block graph on a nontrivial vertex type,
`strongResolvingBoundaryNum G = G.simplicialNumber`. -/
theorem strongResolvingBoundaryNum_eq_simplicialNumber_of_isBlockGraph [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hBG : PaperLib.SimpleGraph.IsBlockGraph G) :
    strongResolvingBoundaryNum G = G.simplicialNumber := by
  rw [strongResolvingBoundaryNum_def, simplicialNumber_def,
    strongResolvingBoundary_eq_simplicialVerts_of_isBlockGraph hG hBG]

/-- The strong resolving graph with isolated vertices removed: $G'_{\mathrm{SR}}$. -/
def strongResolvingNonIsoGraph (G : SimpleGraph V) :
    SimpleGraph G.strongResolvingGraph.nonIsolatedSet :=
  deleteIsolated G.strongResolvingGraph

/-- Definitional identity `strongResolvingNonIsoGraph G = deleteIsolated G.strongResolvingGraph`. -/
lemma strongResolvingNonIsoGraph_def (G : SimpleGraph V) :
    strongResolvingNonIsoGraph G = deleteIsolated G.strongResolvingGraph := by
  rw [strongResolvingNonIsoGraph]

/-- Adjacency characterization of `strongResolvingNonIsoGraph`. -/
@[simp, grind =]
theorem strongResolvingNonIsoGraph_adj (G : SimpleGraph V)
    (u v : G.strongResolvingGraph.nonIsolatedSet) :
    (strongResolvingNonIsoGraph G).Adj u v ↔ u ≠ v ∧ G.IsMutuallyMaximallyDistant u.1 v.1 := by
  simp [strongResolvingNonIsoGraph_def, Subtype.ext_iff]

/-- On a finite connected nontrivial graph `G`, `G.strongResolvingGraph ≠ ⊥`. -/
theorem strongResolvingGraph_ne_bot [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : G.strongResolvingGraph ≠ ⊥ := by
  have h2 : 2 ≤ G.strongResolvingGraph.cliqueNum := by
    rw [← hG.outerGeneralPositionNumber_eq_cliqueNum_strongResolvingGraph]
    exact hG.two_le_outerGeneralPositionNumber
  intro hbot
  rw [hbot, cliqueNum_bot] at h2
  omega

/-- Clique number preservation under deleting isolated vertices of `strongResolvingGraph`:
`(strongResolvingNonIsoGraph G).cliqueNum = G.strongResolvingGraph.cliqueNum`
for every finite connected nontrivial graph `G`. -/
theorem cliqueNum_strongResolvingNonIsoGraph [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (strongResolvingNonIsoGraph G).cliqueNum = G.strongResolvingGraph.cliqueNum :=
  cliqueNum_deleteIsolated_of_ne_bot (strongResolvingGraph_ne_bot hG)

end StrongResolvingBoundary

section StrongResolvingTF

variable {V : Type*}

/-- The true-twin-free boundary $\partial_{\mathrm{TF}}(G)$: vertices `x` admitting an MMD partner
`y` with `N_G[x] ≠ N_G[y]` (equivalently `y ∈ ∂(G)` and `¬ G.IsTrueTwin x y` with `x ≠ y`). -/
def tfBoundary (G : SimpleGraph V) : Set V :=
  {x : V | ∃ y : V, G.IsMutuallyMaximallyDistant x y ∧
    insert x (G.neighborSet x) ≠ insert y (G.neighborSet y)}

/-- Definitional expansion of `tfBoundary`. -/
lemma tfBoundary_def (G : SimpleGraph V) :
    tfBoundary G = {x : V | ∃ y : V, G.IsMutuallyMaximallyDistant x y ∧
      insert x (G.neighborSet x) ≠ insert y (G.neighborSet y)} := by
  rw [tfBoundary]

/-- Membership characterization for `tfBoundary`. -/
@[simp, grind =]
theorem mem_tfBoundary_iff (G : SimpleGraph V) (x : V) :
    x ∈ tfBoundary G ↔ ∃ y : V, G.IsMutuallyMaximallyDistant x y ∧
      insert x (G.neighborSet x) ≠ insert y (G.neighborSet y) := by
  rw [tfBoundary_def]
  rfl

/-- Equivalence with `y ∈ strongResolvingBoundary G` and `¬ G.IsTrueTwin x y`. -/
theorem mem_tfBoundary_iff_strongResolvingBoundary (G : SimpleGraph V) (x : V) :
    x ∈ tfBoundary G ↔
      ∃ y ∈ strongResolvingBoundary G, G.IsMutuallyMaximallyDistant x y ∧ x ≠ y ∧
        ¬ G.IsTrueTwin x y := by
  simp only [mem_tfBoundary_iff, mem_strongResolvingBoundary_iff, ne_eq,
    isTrueTwin_iff_insert_neighborSet_eq, not_and]
  constructor
  · rintro ⟨y, hmmd, hneN⟩
    have hxy : x ≠ y := fun h ↦ hneN (by subst h; rfl)
    exact ⟨y, ⟨x, hxy, hmmd.symm⟩, hmmd, hxy, fun _ heq ↦ hneN heq⟩
  · rintro ⟨y, _, hmmd, hxy, hnt⟩
    exact ⟨y, hmmd, hnt hxy⟩

/-- `tfBoundary G ⊆ strongResolvingBoundary G`. -/
theorem tfBoundary_subset_strongResolvingBoundary (G : SimpleGraph V) :
    tfBoundary G ⊆ strongResolvingBoundary G := by
  intro x hx
  obtain ⟨y, _, hmmd, hxy, _⟩ := (mem_tfBoundary_iff_strongResolvingBoundary G x).mp hx
  exact (mem_strongResolvingBoundary_iff G x).mpr ⟨y, hxy.symm, hmmd⟩

/-- The strong resolving TF-graph $G'_{\mathrm{SRS}}$ on vertex set `tfBoundary G`, where `x` and
`y` are adjacent iff they are MMD in `G` and `N_G[x] ≠ N_G[y]`. -/
def strongResolvingTFGraph (G : SimpleGraph V) : SimpleGraph (tfBoundary G) where
  Adj x y := G.IsMutuallyMaximallyDistant x.1 y.1 ∧
    insert x.1 (G.neighborSet x.1) ≠ insert y.1 (G.neighborSet y.1)
  symm := ⟨fun _ _ ⟨hm, hN⟩ ↦ ⟨hm.symm, hN.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hN⟩ ↦ hN rfl⟩

/-- Definitional expansion of `strongResolvingTFGraph`. -/
lemma strongResolvingTFGraph_def (G : SimpleGraph V) (x y : tfBoundary G) :
    (strongResolvingTFGraph G).Adj x y =
      (G.IsMutuallyMaximallyDistant x.1 y.1 ∧
        insert x.1 (G.neighborSet x.1) ≠ insert y.1 (G.neighborSet y.1)) := by
  rw [strongResolvingTFGraph]

/-- Adjacency characterization of `strongResolvingTFGraph`. -/
@[simp, grind =]
theorem strongResolvingTFGraph_adj (G : SimpleGraph V) (x y : tfBoundary G) :
    (strongResolvingTFGraph G).Adj x y ↔
      G.IsMutuallyMaximallyDistant x.1 y.1 ∧
        insert x.1 (G.neighborSet x.1) ≠ insert y.1 (G.neighborSet y.1) := by
  rw [strongResolvingTFGraph_def]

/-- For every finite connected non-complete graph `G`,
`2 ≤ (strongResolvingTFGraph G).cliqueNum`. -/
theorem two_le_cliqueNum_strongResolvingTFGraph [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hGne : G ≠ ⊤) :
    2 ≤ (strongResolvingTFGraph G).cliqueNum := by
  classical
  have _ : Nonempty V := hG.nonempty
  obtain ⟨a, b, hab, _⟩ := ne_top_iff_exists_not_adj.mp hGne
  have _ : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  have hdiam0 : G.diam ≠ 0 := connected_iff_diam_ne_zero.mp hG
  have hdiam1 : G.diam ≠ 1 := diam_eq_one.not.mpr hGne
  have h2 : 2 ≤ G.dist u v := by omega
  have huv_ne : u ≠ v := fun h ↦ by simp [h] at h2
  have hnadj_uv : ¬ G.Adj u v := fun hadj ↦ by
    rw [dist_eq_one_iff_adj.mpr hadj] at h2
    omega
  have hntw : insert u (G.neighborSet u) ≠ insert v (G.neighborSet v) := by
    intro heq
    have htt : G.IsTrueTwin u v := isTrueTwin_iff_insert_neighborSet_eq.mpr ⟨huv_ne, heq⟩
    exact hnadj_uv htt.adj
  have hmmd : G.IsMutuallyMaximallyDistant u v := isMutuallyMaximallyDistant_of_dist_eq_diam hG huv
  let u' : tfBoundary G := ⟨u, (mem_tfBoundary_iff G u).mpr ⟨v, hmmd, hntw⟩⟩
  let v' : tfBoundary G := ⟨v, (mem_tfBoundary_iff G v).mpr ⟨u, hmmd.symm, hntw.symm⟩⟩
  have huv' : u' ≠ v' := fun h ↦ huv_ne (congrArg Subtype.val h)
  have hcl : (strongResolvingTFGraph G).IsClique (({u', v'} : Finset (tfBoundary G)) :
      Set (tfBoundary G)) := by
    intro x hx y hy hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact (strongResolvingTFGraph_adj G u' v').mpr ⟨hmmd, hntw⟩
    · exact (strongResolvingTFGraph_adj G v' u').mpr ⟨hmmd.symm, hntw.symm⟩
    · exact (hne rfl).elim
  simpa [Finset.card_pair huv'] using hcl.card_le_cliqueNum

end StrongResolvingTF

section CliqueCalculus

/-- Clique number of the lexicographic product (Došlić–Ghorbani–Hosseinzadeh 2013):
`(G.lexProd H).cliqueNum = G.cliqueNum * H.cliqueNum`. -/
theorem cliqueNum_lexProd {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G.lexProd H).cliqueNum = G.cliqueNum * H.cliqueNum := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (G.lexProd H).exists_isNClique_cliqueNum
    let P : Finset V := S.image Prod.fst
    have hPcl : G.IsClique (P : Set V) := by
      intro u hu v hv huv
      simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨⟨u', a⟩, hua, rfl⟩ := hu
      obtain ⟨⟨v', b⟩, hvb, rfl⟩ := hv
      have hne : (u', a) ≠ (v', b) := fun h ↦ huv (congrArg Prod.fst h)
      exact (lexProd_adj_of_ne_fst huv).mp (hS.isClique hua hvb hne)
    have hPcard : P.card ≤ G.cliqueNum := hPcl.card_le_cliqueNum
    have hfib_card : ∀ u : V, (S.filter fun p : V × W ↦ p.1 = u).card ≤ H.cliqueNum := by
      intro u
      let F : Finset W := (S.filter fun p : V × W ↦ p.1 = u).image Prod.snd
      have hFcl : H.IsClique (F : Set W) := by
        intro a ha b hb hab
        simp only [F, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
          at ha hb
        obtain ⟨⟨u₁, a'⟩, ⟨haS, hu₁⟩, rfl⟩ := ha
        obtain ⟨⟨u₂, b'⟩, ⟨hbS, hu₂⟩, rfl⟩ := hb
        dsimp only at hu₁ hu₂
        have hu12 : u₁ = u₂ := hu₁.trans hu₂.symm
        subst hu12
        have hne : (u₁, a') ≠ (u₁, b') := fun h ↦ hab (congrArg Prod.snd h)
        exact lexProd_adj_same_fst.mp (hS.isClique haS hbS hne)
      have hcardeq : F.card = (S.filter fun p : V × W ↦ p.1 = u).card := by
        refine Finset.card_image_of_injOn ?_
        rintro ⟨u₁, a⟩ ha ⟨u₂, b⟩ hb heq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
        exact Prod.ext (ha.2.trans hb.2.symm) heq
      rw [← hcardeq]
      exact hFcl.card_le_cliqueNum
    have hsum : S.card = ∑ u ∈ P, (S.filter fun p : V × W ↦ p.1 = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hp ↦ ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      · intro u _ v _ huv
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
        rw [Finset.mem_filter] at hp₁ hp₂
        exact huv (hp₁.2.symm.trans hp₂.2)
    rw [← hS.card_eq, hsum]
    calc ∑ u ∈ P, (S.filter fun p : V × W ↦ p.1 = u).card
        ≤ ∑ _u ∈ P, H.cliqueNum := Finset.sum_le_sum fun u _ ↦ hfib_card u
      _ = P.card * H.cliqueNum := by simp
      _ ≤ G.cliqueNum * H.cliqueNum := Nat.mul_le_mul_right H.cliqueNum hPcard
  · obtain ⟨A, hA⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨B, hB⟩ := H.exists_isNClique_cliqueNum
    have hcl : (G.lexProd H).IsClique ((A ×ˢ B : Finset (V × W)) : Set (V × W)) := by
      rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ hne
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
      by_cases hu : u₁ = u₂
      · subst hu
        have hw : w₁ ≠ w₂ := fun h ↦ hne (Prod.ext rfl h)
        exact lexProd_adj.mpr (Or.inr ⟨rfl, hB.isClique h₁.2 h₂.2 hw⟩)
      · exact lexProd_adj.mpr (Or.inl (hA.isClique h₁.1 h₂.1 hu))
    have hle := hcl.card_le_cliqueNum
    rw [Finset.card_product, hA.card_eq, hB.card_eq] at hle
    exact hle

/-- Component embedding `G i ↪g disjointUnion G`. -/
def Embedding.disjointUnion {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) (i : ι) :
    G i ↪g disjointUnion G where
  toFun w := ⟨i, w⟩
  inj' := sigma_mk_injective
  map_rel_iff' {_ _} := disjointUnion_adj_mk_mk G i _ _

@[simp]
theorem Embedding.disjointUnion_apply {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (w : W i) :
    Embedding.disjointUnion G i w = ⟨i, w⟩ := by
  rw [Embedding.disjointUnion]
  rfl

/-- Upper bound for the clique number of an indexed disjoint union of graphs. -/
theorem cliqueNum_disjointUnion_le {ι : Type*} {W : ι → Type*} [∀ i, Finite (W i)]
    (G : ∀ i, SimpleGraph (W i)) {m : ℕ} (hm : ∀ i : ι, (G i).cliqueNum ≤ m) :
    (disjointUnion G).cliqueNum ≤ m := by
  classical
  obtain ⟨S, hS⟩ := (disjointUnion G).exists_isNClique_cliqueNum
  by_cases hSne : S.Nonempty
  · obtain ⟨⟨i₀, w₀⟩, h₀⟩ := hSne
    have hall : ∀ x ∈ S, x.1 = i₀ := by
      intro x hx
      by_contra hne
      exact not_disjointUnion_adj_of_ne G hne
        (hS.isClique hx h₀ (fun h ↦ hne (congrArg Sigma.fst h)))
    let F : Finset (W i₀) := S.preimage (Sigma.mk i₀) sigma_mk_injective.injOn
    have hFcl : (G i₀).IsClique (F : Set (W i₀)) := by
      intro a ha b hb hab
      simp only [F, Finset.mem_coe, Finset.mem_preimage] at ha hb
      exact (disjointUnion_adj_mk_mk G i₀ a b).mp
        (hS.isClique ha hb (fun h ↦ hab (sigma_mk_injective h)))
    have hFcard : F.card = S.card := by
      have himg : F.map ⟨Sigma.mk i₀, sigma_mk_injective⟩ = S := by
        ext ⟨j, w⟩
        simp only [F, Finset.mem_map, Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨a, ha, h⟩ ↦ by cases h; exact Finset.mem_preimage.mp ha, fun hjw ↦ ?_⟩
        obtain rfl : j = i₀ := hall ⟨j, w⟩ hjw
        exact ⟨w, Finset.mem_preimage.mpr hjw, rfl⟩
      rw [← Finset.card_map ⟨Sigma.mk i₀, sigma_mk_injective⟩, himg]
    rw [← hS.card_eq, ← hFcard]
    exact hFcl.card_le_cliqueNum.trans (hm i₀)
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have h0 : (disjointUnion G).cliqueNum = 0 := by simpa [hSe] using hS.card_eq.symm
    rw [h0]
    exact Nat.zero_le m

/-- Component lower bound for the clique number of `disjointUnion G`. -/
theorem cliqueNum_le_disjointUnion {ι : Type*} [Finite ι] {W : ι → Type*} [∀ i, Finite (W i)]
    (G : ∀ i, SimpleGraph (W i)) (i : ι) :
    (G i).cliqueNum ≤ (disjointUnion G).cliqueNum := by
  classical
  obtain ⟨S, hS⟩ := (G i).exists_isNClique_cliqueNum
  let T := S.map (Embedding.disjointUnion G i).toEmbedding
  have hTcl : (disjointUnion G).IsClique (T : Set (Σ j, W j)) := by
    intro a ha b hb hab
    simp only [T, Finset.coe_map, Set.mem_image, Finset.mem_coe,
      RelEmbedding.coe_toEmbedding] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact (Embedding.disjointUnion G i).map_rel_iff.mpr
      (hS.isClique ha' hb' fun h ↦ hab (congrArg _ h))
  rw [← hS.card_eq, ← Finset.card_map (Embedding.disjointUnion G i).toEmbedding]
  exact hTcl.card_le_cliqueNum

end CliqueCalculus

/-! ### 5. Strong Product Metric and Fiber Isomorphism Helpers -/

section StrongProductMetric

open scoped SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Horizontal adjacency in a strong product: `(g₁, h)` is adjacent to `(g₂, h)` iff
`G.Adj g₁ g₂`. -/
theorem strongProd_adj_left {g₁ g₂ : V} {h : W} :
    (G ⊠ H).Adj (g₁, h) (g₂, h) ↔ G.Adj g₁ g₂ := by
  simp only [strongProd_adj, ne_eq, Prod.mk.injEq, and_true, true_or]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨h.ne, Or.inr h⟩⟩

/-- Vertical adjacency in a strong product: `(g, h₁)` is adjacent to `(g, h₂)` iff
`H.Adj h₁ h₂`. -/
theorem strongProd_adj_right {g : V} {h₁ h₂ : W} :
    (G ⊠ H).Adj (g, h₁) (g, h₂) ↔ H.Adj h₁ h₂ := by
  simp only [strongProd_adj, ne_eq, Prod.mk.injEq, true_and, true_or]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨h.ne, Or.inr h⟩⟩

private lemma edist_fst_le_length_strongProd {p q : V × W} (w : (G ⊠ H).Walk p q) :
    G.edist p.1 q.1 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj w' ih =>
    rcases hadj.2.1 with heq | hadjG
    · rw [heq]
      exact ih.trans (by simp)
    · calc G.edist x.1 z.1
          ≤ G.edist x.1 y.1 + G.edist y.1 z.1 := SimpleGraph.edist_triangle
        _ ≤ 1 + w'.length := add_le_add (edist_eq_one_iff_adj.mpr hadjG).le ih
        _ = ((Walk.cons hadj w').length : ℕ∞) := by simp [add_comm]

private lemma edist_snd_le_length_strongProd {p q : V × W} (w : (G ⊠ H).Walk p q) :
    H.edist p.2 q.2 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj w' ih =>
    rcases hadj.2.2 with heq | hadjH
    · rw [heq]
      exact ih.trans (by simp)
    · calc H.edist x.2 z.2
          ≤ H.edist x.2 y.2 + H.edist y.2 z.2 := SimpleGraph.edist_triangle
        _ ≤ 1 + w'.length := add_le_add (edist_eq_one_iff_adj.mpr hadjH).le ih
        _ = ((Walk.cons hadj w').length : ℕ∞) := by simp [add_comm]

private lemma edist_strongProd_le_max_length :
    ∀ {g₁ g₂ : V} (p : G.Walk g₁ g₂) {h₁ h₂ : W} (q : H.Walk h₁ h₂),
      (G ⊠ H).edist (g₁, h₁) (g₂, h₂) ≤ ((max p.length q.length : ℕ) : ℕ∞)
  | _, _, .nil, _, _, .nil => by simp
  | g, _, .nil, h₁, h₂, @Walk.cons _ _ _ h' _ hadj q => by
    have hstep : (G ⊠ H).Adj (g, h₁) (g, h') := strongProd_adj_right.mpr hadj
    calc (G ⊠ H).edist (g, h₁) (g, h₂)
        ≤ (G ⊠ H).edist (g, h₁) (g, h') + (G ⊠ H).edist (g, h') (g, h₂) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + ((max 0 q.length : ℕ) : ℕ∞) :=
          add_le_add (edist_eq_one_iff_adj.mpr hstep).le (edist_strongProd_le_max_length .nil q)
      _ = ((max 0 (q.length + 1) : ℕ) : ℕ∞) := by
          norm_cast; omega
  | g₁, g₂, @Walk.cons _ _ _ g' _ hadj p, h, _, .nil => by
    have hstep : (G ⊠ H).Adj (g₁, h) (g', h) := strongProd_adj_left.mpr hadj
    calc (G ⊠ H).edist (g₁, h) (g₂, h)
        ≤ (G ⊠ H).edist (g₁, h) (g', h) + (G ⊠ H).edist (g', h) (g₂, h) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + ((max p.length 0 : ℕ) : ℕ∞) :=
          add_le_add (edist_eq_one_iff_adj.mpr hstep).le (edist_strongProd_le_max_length p .nil)
      _ = ((max (p.length + 1) 0 : ℕ) : ℕ∞) := by
          norm_cast; omega
  | g₁, g₂, @Walk.cons _ _ _ g' _ hadjG p, h₁, h₂, @Walk.cons _ _ _ h' _ hadjH q => by
    have hstep : (G ⊠ H).Adj (g₁, h₁) (g', h') :=
      strongProd_adj.mpr ⟨fun h ↦ hadjG.ne (congrArg Prod.fst h), Or.inr hadjG, Or.inr hadjH⟩
    calc (G ⊠ H).edist (g₁, h₁) (g₂, h₂)
        ≤ (G ⊠ H).edist (g₁, h₁) (g', h') + (G ⊠ H).edist (g', h') (g₂, h₂) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + ((max p.length q.length : ℕ) : ℕ∞) :=
          add_le_add (edist_eq_one_iff_adj.mpr hstep).le (edist_strongProd_le_max_length p q)
      _ = ((max (p.length + 1) (q.length + 1) : ℕ) : ℕ∞) := by
          norm_cast; omega

/-- Extended distance in the strong product equals the maximum of the factor extended distances. -/
theorem edist_strongProd (p q : V × W) :
    (G ⊠ H).edist p q = max (G.edist p.1 q.1) (H.edist p.2 q.2) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (G.edist p.1 q.1) ⊤ with hG | hG
    · simp [hG]
    · rcases eq_or_ne (H.edist p.2 q.2) ⊤ with hH | hH
      · simp [hH]
      · obtain ⟨wG, hwG⟩ := (edist_ne_top_iff_reachable.mp hG).exists_walk_length_eq_edist
        obtain ⟨wH, hwH⟩ := (edist_ne_top_iff_reachable.mp hH).exists_walk_length_eq_edist
        rw [← hwG, ← hwH, ← (Nat.mono_cast (α := ℕ∞)).map_max]
        exact edist_strongProd_le_max_length wG wH
  · rcases eq_or_ne ((G ⊠ H).edist p q) ⊤ with hGH | hGH
    · simp [hGH]
    · obtain ⟨w, hw⟩ := (edist_ne_top_iff_reachable.mp hGH).exists_walk_length_eq_edist
      rw [← hw]
      exact max_le (edist_fst_le_length_strongProd w) (edist_snd_le_length_strongProd w)

/-- Finite distance in the strong product of connected graphs equals the maximum of factor
distances. -/
theorem dist_strongProd (hG : G.Connected) (hH : H.Connected) (p q : V × W) :
    (G ⊠ H).dist p q = max (G.dist p.1 q.1) (H.dist p.2 q.2) := by
  have h := edist_strongProd (G := G) (H := H) p q
  rw [← ((hG.strongProd hH) p q).coe_dist_eq_edist, ← (hG p.1 q.1).coe_dist_eq_edist,
    ← (hH p.2 q.2).coe_dist_eq_edist, ← (Nat.mono_cast (α := ℕ∞)).map_max] at h
  exact Nat.cast_injective h

/-- Canonical isomorphism identifying the `H`-layer `{p | p.1 = g}` of `G ⊠ H` with `H`. -/
def strongProdLayerRightIso (G : SimpleGraph V) (H : SimpleGraph W) (g : V) :
    ((G ⊠ H).induce {p : V × W | p.1 = g}) ≃g H where
  toFun u := u.1.2
  invFun h := ⟨(g, h), rfl⟩
  left_inv u := Subtype.ext (Prod.ext u.2.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨⟨g₁, h₁⟩, h1⟩
    rcases v with ⟨⟨g₂, h₂⟩, h2⟩
    dsimp at h1 h2
    subst h1; subst h2
    exact strongProd_adj_right.symm

@[simp]
theorem strongProdLayerRightIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (u : {p : V × W | p.1 = g}) :
    strongProdLayerRightIso G H g u = u.1.2 := by
  rw [strongProdLayerRightIso]; rfl

end StrongProductMetric

end Papers.arxiv_2408_15951
