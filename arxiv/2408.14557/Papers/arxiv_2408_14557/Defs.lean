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

public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Vertex-Girth-Regular Graphs: Definitions and Basic API

Core definitions and transfer API for vertex-girth-regular graphs (`vgr(v, k, g, λ)`), their
minimum orders `n(k, g, λ)` and `n_2(k, g, λ)`, the unified Moore bound `M(k, g)`, Moore graphs,
and the extremal cycle-count bound `nc(k, g)` from `arXiv:2408.14557v1`.

## Main declarations

- **Vertex cycle counts**: `Papers.arxiv_2408_14557.vertexCyclesOfLength`,
  `Papers.arxiv_2408_14557.vertexCycleCount`,
  `Papers.arxiv_2408_14557.vertexCycleCount_three_eq`,
  `Papers.arxiv_2408_14557.iso_vertexCycleCount_eq`.
- **VGR predicates and minimum orders**: `Papers.arxiv_2408_14557.IsVGRWith`,
  `Papers.arxiv_2408_14557.iso_isVGRWith_iff`, `Papers.arxiv_2408_14557.IsVGRWith.sum`,
  `Papers.arxiv_2408_14557.ExistsVGR`, `Papers.arxiv_2408_14557.ExistsBipartiteVGR`,
  `Papers.arxiv_2408_14557.vgrMinOrder`, `Papers.arxiv_2408_14557.vgrBipartiteMinOrder`.
- **Moore bound, Moore graphs, and `nc`**: `Papers.arxiv_2408_14557.mooreBound`,
  `Papers.arxiv_2408_14557.IsMooreGraph`, `Papers.arxiv_2408_14557.iso_isMooreGraph_iff`,
  `Papers.arxiv_2408_14557.nc`, `Papers.arxiv_2408_14557.two_mul_nc`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Sections 1–2
(lines 128–148, 327–422). Source discrepancies: None in this module (see `Prop1.lean` for
Proposition 1).
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (k : ℕ) :
    @IsRegularOfDegree V G l₁ k ↔ @IsRegularOfDegree V G l₂ k := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _; subst hl; rfl

private lemma iso_isRegularOfDegree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (k : ℕ) :
    G.IsRegularOfDegree k ↔ H.IsRegularOfDegree k :=
  ⟨fun h w ↦ by rw [← e.apply_symm_apply w, e.degree_eq]; exact h (e.symm w),
    fun h v ↦ by rw [← e.degree_eq v]; exact h (e v)⟩

private lemma iso_isBipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

/-! ### 1. Vertex Girth-Cycle Finsets and Counts -/

section VertexCycleCount

variable {V : Type*}

/-- The finite set of unoriented simple cycles of length `g` in `G` passing through `u`. -/
noncomputable def vertexCyclesOfLength (G : SimpleGraph V) [Fintype V] (g : ℕ) (u : V) :
    Finset (SimpleCycle G) := by
  classical exact (G.cyclesOfLength g).filter fun γ ↦ ∃ e ∈ γ.edges, u ∈ e

/-- Definitional characterization of `vertexCyclesOfLength` under decidable equality on `V`. -/
theorem vertexCyclesOfLength_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] (g : ℕ) (u : V) :
    vertexCyclesOfLength G g u = (G.cyclesOfLength g).filter fun γ ↦ ∃ e ∈ γ.edges, u ∈ e := by
  classical ext γ; simp only [vertexCyclesOfLength, Finset.mem_filter]

/-- Membership characterization for `vertexCyclesOfLength`. -/
@[simp, grind =]
theorem mem_vertexCyclesOfLength (G : SimpleGraph V) [Fintype V] (g : ℕ) (u : V)
    (γ : SimpleCycle G) :
    γ ∈ vertexCyclesOfLength G g u ↔ γ.length = g ∧ ∃ e ∈ γ.edges, u ∈ e := by
  classical simp [vertexCyclesOfLength]

/-- The number of unoriented simple cycles of length `g` in `G` containing vertex `u`. -/
noncomputable def vertexCycleCount (G : SimpleGraph V) [Fintype V] (g : ℕ) (u : V) : ℕ :=
  (vertexCyclesOfLength G g u).card

/-- Definitional unfolding of `vertexCycleCount`. -/
theorem vertexCycleCount_def (G : SimpleGraph V) [Fintype V] (g : ℕ) (u : V) :
    vertexCycleCount G g u = (vertexCyclesOfLength G g u).card := by rfl

/-- For `g < 3`, no simple cycle of length `g` contains `u`. -/
theorem vertexCyclesOfLength_eq_empty_of_lt_three (G : SimpleGraph V) [Fintype V] {g : ℕ}
    (hg : g < 3) (u : V) : vertexCyclesOfLength G g u = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦
    not_lt_of_ge γ.three_le_length (((mem_vertexCyclesOfLength G g u γ).mp hγ).1.trans_lt hg)

/-- For `g < 3`, `vertexCycleCount G g u = 0`. -/
theorem vertexCycleCount_eq_zero_of_lt_three (G : SimpleGraph V) [Fintype V] {g : ℕ}
    (hg : g < 3) (u : V) : vertexCycleCount G g u = 0 := by
  rw [vertexCycleCount_def, vertexCyclesOfLength_eq_empty_of_lt_three G hg u, Finset.card_empty]

/-- If `(g : ℕ∞) < G.egirth`, no simple cycle of length `g` contains `u`. -/
theorem vertexCyclesOfLength_eq_empty_of_lt_egirth (G : SimpleGraph V) [Fintype V] {g : ℕ}
    (hg : (g : ℕ∞) < G.egirth) (u : V) : vertexCyclesOfLength G g u = ∅ := by
  ext γ; simp only [mem_vertexCyclesOfLength, Finset.notMem_empty, iff_false, not_and]
  intro hlen _; obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hlen; exact not_lt_of_ge (hlen ▸ hc.egirth_le_length) hg

/-- If `(g : ℕ∞) < G.egirth`, then `vertexCycleCount G g u = 0`. -/
theorem vertexCycleCount_eq_zero_of_lt_egirth (G : SimpleGraph V) [Fintype V] {g : ℕ}
    (hg : (g : ℕ∞) < G.egirth) (u : V) : vertexCycleCount G g u = 0 := by
  rw [vertexCycleCount_def, vertexCyclesOfLength_eq_empty_of_lt_egirth G hg u, Finset.card_empty]

/-- If `Fintype.card V < g`, no simple cycle of length `g` contains `u`. -/
theorem vertexCyclesOfLength_eq_empty_of_card_lt (G : SimpleGraph V) [Fintype V] {g : ℕ}
    (hg : Fintype.card V < g) (u : V) : vertexCyclesOfLength G g u = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦
    not_lt_of_ge γ.length_le_card (hg.trans_eq ((mem_vertexCyclesOfLength G g u γ).mp hγ).1.symm)

/-- If `Fintype.card V < g`, then `vertexCycleCount G g u = 0`. -/
theorem vertexCycleCount_eq_zero_of_card_lt (G : SimpleGraph V) [Fintype V] {g : ℕ}
    (hg : Fintype.card V < g) (u : V) : vertexCycleCount G g u = 0 := by
  rw [vertexCycleCount_def, vertexCyclesOfLength_eq_empty_of_card_lt G hg u, Finset.card_empty]

/-- The number of `g`-cycles through `u` is at most the total number of `g`-cycles in `G`. -/
theorem vertexCycleCount_le_cycleCount (G : SimpleGraph V) [Fintype V] (g : ℕ) (u : V) :
    vertexCycleCount G g u ≤ G.cycleCount g := by
  rw [vertexCycleCount_def, cycleCount_def]
  exact Finset.card_le_card fun γ hγ ↦
    (mem_cyclesOfLength G g γ).mpr ((mem_vertexCyclesOfLength G g u γ).mp hγ).1

/-- In a bipartite finite graph, `vertexCycleCount G g u = 0` for every odd `g`. -/
theorem vertexCycleCount_eq_zero_of_isBipartite_of_odd {G : SimpleGraph V} [Fintype V]
    (hG : G.IsBipartite) {g : ℕ} (hg : Odd g) (u : V) : vertexCycleCount G g u = 0 :=
  Nat.eq_zero_of_le_zero ((vertexCycleCount_le_cycleCount G g u).trans_eq
    (cycleCount_eq_zero_of_isBipartite_of_odd hG hg))

private lemma isSimpleCycleEdgeSet_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {s : Finset (Sym2 V)} (hs : G.IsSimpleCycleEdgeSet s) :
    H.IsSimpleCycleEdgeSet (s.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩) := by
  obtain ⟨u, c, hc, hmem⟩ := hs
  refine ⟨e u, c.map e.toHom, hc.map e.injective, fun x ↦ ?_⟩
  rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mp hy, hyx⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mpr hy, hyx⟩⟩

private lemma mem_sym2Map_iff_of_injective {W : Type*} {f : V → W} (hf : Function.Injective f)
    {u : V} {x : Sym2 V} : f u ∈ Sym2.map f x ↔ u ∈ x := by
  induction x using Sym2.ind with | _ a b =>
  change f u ∈ s(f a, f b) ↔ u ∈ s(a, b); simp [Sym2.mem_iff, hf.eq_iff]

/-- Graph isomorphisms preserve the vertex `g`-cycle count `vertexCycleCount`. -/
theorem iso_vertexCycleCount_eq {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (g : ℕ) (u : V) :
    vertexCycleCount H g (e u) = vertexCycleCount G g u := by
  classical
  let f : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  let gMap : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
  have hgf : ∀ s : Finset (Sym2 V), (s.map f).map gMap = s := fun s ↦ by
    ext x; simp only [Finset.mem_map, f, gMap, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hx ↦ ⟨Sym2.map e x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hz
  let mapCycle : SimpleCycle G → SimpleCycle H :=
    fun γ ↦ ⟨γ.edges.map f, isSimpleCycleEdgeSet_map_iso e γ.isSimpleCycleEdgeSet⟩
  rw [vertexCycleCount_def, vertexCycleCount_def, eq_comm]
  refine Finset.card_bij (fun γ _ ↦ mapCycle γ) (fun γ hγ ↦ ?_) (fun γ₁ _ γ₂ _ heq ↦ ?_)
    (fun γ' hγ' ↦ ?_)
  · rw [mem_vertexCyclesOfLength] at hγ ⊢; obtain ⟨x, hx, hux⟩ := hγ.2
    exact ⟨by rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ.1],
      f x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, (mem_sym2Map_iff_of_injective e.injective).mpr hux⟩
  · apply SimpleCycle.ext
    simpa [mapCycle, hgf] using congrArg (Finset.map gMap) (congrArg SimpleCycle.edges heq)
  · rw [mem_vertexCyclesOfLength] at hγ'
    let γ : SimpleCycle G :=
      ⟨γ'.edges.map gMap, isSimpleCycleEdgeSet_map_iso e.symm γ'.isSimpleCycleEdgeSet⟩
    refine ⟨γ, (mem_vertexCyclesOfLength G g u γ).mpr
      ⟨by rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ'.1], ?_⟩, ?_⟩
    · obtain ⟨y, hy, huy⟩ := hγ'.2
      have hmem := (mem_sym2Map_iff_of_injective e.symm.injective).mpr huy
      exact ⟨gMap y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, by rwa [e.symm_apply_apply] at hmem⟩
    · apply SimpleCycle.ext; ext x
      simp only [mapCycle, γ, SimpleCycle.edges_mk, Finset.mem_map, f, gMap,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hx ↦ ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hz

/-- The number of `3`-cycles containing `u` equals the number of edges in `G.neighborFinset u`. -/
theorem vertexCycleCount_three_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    vertexCycleCount G 3 u =
      #((G.neighborFinset u).sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset) := by
  let T := (G.neighborFinset u).sym2.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ e ∈ G.edgeFinset
  have hmem_T : ∀ e : Sym2 V,
      e ∈ T ↔ ∃ b c : V, b ≠ c ∧ G.Adj u b ∧ G.Adj u c ∧ G.Adj b c ∧ e = s(b, c) := fun e ↦ by
    induction e using Sym2.ind with | _ x y =>
    simp only [T, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff, mem_neighborFinset,
      Sym2.mk_isDiag_iff, mem_edgeFinset, mem_edgeSet]
    refine ⟨fun ⟨hxy, hne, hadj⟩ ↦ ⟨x, y, hne, hxy x (.inl rfl), hxy y (.inr rfl), hadj, rfl⟩, ?_⟩
    rintro ⟨b, c, hbc, hub, huc, hbc_adj, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, hbc, hbc_adj⟩; rintro z (rfl | rfl) <;> assumption
    · refine ⟨?_, hbc.symm, hbc_adj.symm⟩; rintro z (rfl | rfl) <;> assumption
  have walk_eq_three : ∀ {u' v' : V} (c : G.Walk u' v') (hu' : u' = u) (hv' : v' = u),
      c.length = 3 → ∃ (b c' : V) (h1 : G.Adj u b) (h2 : G.Adj b c') (h3 : G.Adj c' u),
        c.copy hu' hv' = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))
    | _, _, .cons h1 (.cons h2 (.cons h3 .nil)), rfl, rfl, _ => ⟨_, _, h1, h2, h3, rfl⟩
    | _, _, .nil, _, _, h | _, _, .cons _ .nil, _, _, h | _, _, .cons _ (.cons _ .nil), _, _, h
    | _, _, .cons _ (.cons _ (.cons _ (.cons _ _))), _, _, h => by simp at h
  have hrotate : ∀ γ ∈ vertexCyclesOfLength G 3 u,
      ∃ (b c : V) (h1 : G.Adj u b) (h2 : G.Adj b c) (h3 : G.Adj c u),
        γ = SimpleCycle.ofWalk (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))
          ((Walk.cons_isCycle_iff _ h1).mpr ⟨Walk.IsPath.mk' (by simp [h2.ne, h1.ne.symm, h3.ne]),
            by simp [Walk.edges_cons, h1.ne, h2.ne, h3.ne.symm]⟩) := fun γ hγ ↦ by
    obtain ⟨hlen, e₀, he₀, hue₀⟩ := (mem_vertexCyclesOfLength G 3 u γ).mp hγ
    obtain ⟨_, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he₀; rw [SimpleCycle.length_ofWalk] at hlen
    have hu : u ∈ c₀.support := by
      induction e₀ using Sym2.ind with | _ a b =>
      exact (Sym2.mem_iff.mp hue₀).elim (fun h ↦ h ▸ c₀.fst_mem_support_of_mem_edges he₀)
        (fun h ↦ h ▸ c₀.snd_mem_support_of_mem_edges he₀)
    obtain ⟨b, c', h1, h2, h3, hc_eq⟩ := walk_eq_three (c₀.rotate u hu) rfl rfl
      ((Walk.length_rotate c₀ u hu).trans hlen)
    simp only [Walk.copy_rfl_rfl] at hc_eq; refine ⟨b, c', h1, h2, h3, ?_⟩
    rw [← SimpleCycle.ofWalk_rotate c₀ hc₀ hu]; exact SimpleCycle.ext (by
      rw [SimpleCycle.edges_ofWalk_eq_toFinset, SimpleCycle.edges_ofWalk_eq_toFinset, hc_eq])
  have htri : ∀ γ ∈ vertexCyclesOfLength G 3 u, ∃ e ∈ T, e ∈ γ.edges := fun γ hγ ↦ by
    obtain ⟨b, c', h1, h2, h3, rfl⟩ := hrotate γ hγ
    exact ⟨s(b, c'), (hmem_T _).mpr ⟨b, c', h2.ne, h1, h3.symm, h2, rfl⟩,
      (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr (by simp)⟩
  have huniq_T : ∀ {γ : SimpleCycle G} {e₁ e₂ : Sym2 V},
      γ ∈ vertexCyclesOfLength G 3 u → e₁ ∈ T → e₁ ∈ γ.edges → e₂ ∈ T → e₂ ∈ γ.edges →
        e₁ = e₂ := fun {γ e₁ e₂} hγ he₁ he₁γ he₂ he₂γ ↦ by
    obtain ⟨_, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq; rw [mem_vertexCyclesOfLength] at hγ
    have hu_not : ∀ e ∈ T, u ∉ e := fun e he hu ↦ by
      obtain ⟨_, _, _, hub, huc, _, rfl⟩ := (hmem_T e).mp he
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> [exact hub.ne rfl; exact huc.ne rfl]
    by_contra hne
    have hle := Finset.card_le_card (show insert e₁ (insert e₂
        ((SimpleCycle.ofWalk c₀ hc₀).edges.filter fun e ↦ u ∈ e)) ⊆
        (SimpleCycle.ofWalk c₀ hc₀).edges from fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he; · exact he₁γ
      rcases Finset.mem_insert.mp he with rfl | he; · exact he₂γ
      exact (Finset.mem_filter.mp he).1)
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and]
        exact ⟨hne, fun _ ↦ hu_not e₁ he₁⟩),
      Finset.card_insert_of_notMem (by simp [hu_not e₂ he₂]),
      SimpleCycle.card_edges_incident_of_mem _ hγ.2,
      show (SimpleCycle.ofWalk c₀ hc₀).edges.card = 3 from SimpleCycle.length_def _ ▸ hγ.1] at hle
    omega
  rw [vertexCycleCount_def]
  refine Finset.card_bij (fun γ hγ ↦ Classical.choose (htri γ hγ))
    (fun γ hγ ↦ (Classical.choose_spec (htri γ hγ)).1) (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_) fun e he ↦ ?_
  · have hs₁ := Classical.choose_spec (htri γ₁ hγ₁)
    have hs₂ := Classical.choose_spec (htri γ₂ hγ₂)
    obtain ⟨b, c, _, hub, huc, _, he_eq⟩ := (hmem_T _).mp hs₁.1
    have h_edges : ∀ (γ : SimpleCycle G) (hγ : γ ∈ vertexCyclesOfLength G 3 u),
        Classical.choose (htri γ hγ) ∈ γ.edges → Classical.choose (htri γ hγ) = s(b, c) →
        γ.edges = {s(u, b), s(b, c), s(c, u)} := fun γ hγ hmem hch ↦ by
      rw [hch] at hmem; obtain ⟨b', c', h1, h2, h3, rfl⟩ := hrotate γ hγ
      rw [SimpleCycle.mem_edges_ofWalk_iff] at hmem
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      have hbc_eq : s(b, c) = s(b', c') := by
        rcases hmem with he | he | he
        · exfalso; rcases Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left u b') with rfl | rfl <;>
            [exact hub.ne rfl; exact huc.ne rfl]
        · exact he
        · exfalso; rcases Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_right c' u) with rfl | rfl <;>
            [exact hub.ne rfl; exact huc.ne rfl]
      rw [SimpleCycle.edges_ofWalk_eq_toFinset]; ext e
      simp only [Walk.edges_cons, Walk.edges_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
      rcases Sym2.eq_iff.mp hbc_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Sym2.eq_swap]
      · simp [Sym2.eq_swap]; tauto
    exact SimpleCycle.ext ((h_edges γ₁ hγ₁ hs₁.2 he_eq).trans (h_edges γ₂ hγ₂ (heq ▸ hs₂.2)
      (heq.symm.trans he_eq)).symm)
  · obtain ⟨b, c, hbc, hub, huc, hbc_adj, rfl⟩ := (hmem_T e).mp he
    let w : G.Walk u u := Walk.cons hub (Walk.cons hbc_adj (Walk.cons huc.symm .nil))
    have hw : w.IsCycle := (Walk.cons_isCycle_iff _ hub).mpr
      ⟨Walk.IsPath.mk' (by simp [hbc, hub.ne.symm, huc.ne.symm]),
        by simp [Walk.edges_cons, hub.ne, hbc, huc.ne]⟩
    let γ := SimpleCycle.ofWalk w hw
    have hγ : γ ∈ vertexCyclesOfLength G 3 u := (mem_vertexCyclesOfLength G 3 u γ).mpr
      ⟨by rw [SimpleCycle.length_ofWalk]; rfl, s(u, b),
        (SimpleCycle.mem_edges_ofWalk_iff _ hw _).mpr (by simp [w]), Sym2.mem_mk_left u b⟩
    have hs := Classical.choose_spec (htri γ hγ)
    exact ⟨γ, hγ, huniq_T hγ hs.1 hs.2 he
      ((SimpleCycle.mem_edges_ofWalk_iff _ hw _).mpr (by simp [w]))⟩

end VertexCycleCount

/-! ### 2. Vertex-Girth-Regular Graphs and Minimum Orders -/

section VGRDefinitions

variable {V : Type*}

/-- A finite simple graph `G` on `V` is a **vertex-girth-regular graph** `vgr(v, k, g, lam)` if
`|V| = v`, `G` is `k`-regular, `G.egirth = g`, and every vertex `u : V` belongs to `lam`
unoriented simple cycles of length `g`. Connectedness is intentionally omitted. -/
def IsVGRWith (G : SimpleGraph V) [Fintype V] (v k g lam : ℕ) : Prop := by
  classical exact Fintype.card V = v ∧ G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧
    ∀ u : V, vertexCycleCount G g u = lam

@[simp, grind =] theorem isVGRWith_iff (G : SimpleGraph V) [Fintype V] [G.LocallyFinite]
    (v k g lam : ℕ) : IsVGRWith G v k g lam ↔
      Fintype.card V = v ∧ G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧
        ∀ u : V, vertexCycleCount G g u = lam := by
  classical simp only [IsVGRWith, isRegularOfDegree_congr inferInstance _]

theorem isVGRWith_def (G : SimpleGraph V) [Fintype V] [G.LocallyFinite] (v k g lam : ℕ) :
    IsVGRWith G v k g lam = (Fintype.card V = v ∧ G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧
      ∀ u : V, vertexCycleCount G g u = lam) := propext (isVGRWith_iff G v k g lam)

/-- The vertex-count field of `IsVGRWith`. -/
theorem IsVGRWith.card_eq [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : Fintype.card V = v := by
  classical exact (isVGRWith_iff G v k g lam).mp h |>.1

/-- The degree-regularity field of `IsVGRWith`. -/
theorem IsVGRWith.isRegularOfDegree [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {v k g lam : ℕ} (h : IsVGRWith G v k g lam) : G.IsRegularOfDegree k :=
  (isVGRWith_iff G v k g lam).mp h |>.2.1

/-- The extended-girth field of `IsVGRWith`. -/
theorem IsVGRWith.egirth_eq [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : G.egirth = (g : ℕ∞) := by
  classical exact (isVGRWith_iff G v k g lam).mp h |>.2.2.1

/-- Every vertex belongs to `lam` simple cycles of length `g` in a `vgr(v, k, g, lam)`-graph. -/
theorem IsVGRWith.vertexCycleCount_eq [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) (u : V) : vertexCycleCount G g u = lam := by
  classical exact (isVGRWith_iff G v k g lam).mp h |>.2.2.2 u

/-- Graph isomorphisms preserve and reflect `IsVGRWith`. -/
theorem iso_isVGRWith_iff {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {v k g lam : ℕ} :
    IsVGRWith G v k g lam ↔ IsVGRWith H v k g lam := by
  classical
  rw [isVGRWith_iff G, isVGRWith_iff H]
  refine ⟨fun ⟨hcard, hreg, hg, hcnt⟩ ↦ ⟨e.card_eq.symm.trans hcard,
      (iso_isRegularOfDegree_iff e k).mp hreg, e.egirth_eq.symm.trans hg, fun w ↦ ?_⟩,
    fun ⟨hcard, hreg, hg, hcnt⟩ ↦ ⟨e.card_eq.trans hcard,
      (iso_isRegularOfDegree_iff e k).mpr hreg, e.egirth_eq.trans hg, fun u ↦ ?_⟩⟩
  · rw [← e.apply_symm_apply w, iso_vertexCycleCount_eq e, hcnt]
  · rw [← iso_vertexCycleCount_eq e, hcnt]

/-- Existence of a `vgr(v, k, g, lam)`-graph on `Fin v`. -/
@[expose] def ExistsVGR (v k g lam : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin v), IsVGRWith G v k g lam

theorem existsVGR_def (v k g lam : ℕ) :
    ExistsVGR v k g lam = ∃ G : SimpleGraph (Fin v), IsVGRWith G v k g lam := rfl

@[simp, grind =] theorem existsVGR_iff (v k g lam : ℕ) :
    ExistsVGR v k g lam ↔ ∃ G : SimpleGraph (Fin v), IsVGRWith G v k g lam := Iff.rfl

/-- Any `SimpleGraph V` satisfying `IsVGRWith G v k g lam` witnesses `ExistsVGR v k g lam`. -/
theorem IsVGRWith.existsVGR [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : ExistsVGR v k g lam :=
  ⟨G.overFin h.card_eq, (iso_isVGRWith_iff (G.overFinIso h.card_eq)).mp h⟩

private def walkSumLeft {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V}, (G ⊕g H).Walk (.inl a) (.inl b) → G.Walk a b
  | _, _, .nil => .nil
  | _, _, .cons (v := .inl _) hadj q => .cons (sum_adj_inl.mp hadj) (walkSumLeft q)
  | _, _, .cons (v := .inr _) hadj _ => False.elim (by simp at hadj)

private lemma walkSumLeft_length {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V} (p : (G ⊕g H).Walk (.inl a) (.inl b)), (walkSumLeft p).length = p.length
  | _, _, .nil => by rw [walkSumLeft]; rfl
  | _, _, .cons (v := .inl _) _ q => by
    rw [walkSumLeft, Walk.length_cons, Walk.length_cons, walkSumLeft_length q]
  | _, _, .cons (v := .inr _) hadj _ => False.elim (by simp at hadj)

private lemma walkSumLeft_support {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V} (p : (G ⊕g H).Walk (.inl a) (.inl b)),
      (walkSumLeft p).support.map Sum.inl = p.support
  | _, _, .nil => by rw [walkSumLeft]; rfl
  | _, _, .cons (v := .inl _) _ q => by
    rw [walkSumLeft, Walk.support_cons, List.map_cons, Walk.support_cons, walkSumLeft_support q]
  | _, _, .cons (v := .inr _) hadj _ => False.elim (by simp at hadj)

private lemma walkSumLeft_edges {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V} (p : (G ⊕g H).Walk (.inl a) (.inl b)),
      (walkSumLeft p).edges.map (Sym2.map Sum.inl) = p.edges
  | _, _, .nil => by rw [walkSumLeft]; rfl
  | _, _, .cons (v := .inl _) _ q => by
    rw [walkSumLeft, Walk.edges_cons, List.map_cons, Walk.edges_cons, walkSumLeft_edges q]; rfl
  | _, _, .cons (v := .inr _) hadj _ => False.elim (by simp at hadj)

private lemma walkSumLeft_isCycle {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {c : (G ⊕g H).Walk (.inl u) (.inl u)} (hc : c.IsCycle) :
    (walkSumLeft c).IsCycle := by
  rw [Walk.isCycle_def]
  have htail : ((walkSumLeft c).support.tail).map Sum.inl = c.support.tail := by
    simpa using congrArg List.tail (walkSumLeft_support c)
  refine ⟨⟨(List.nodup_map_iff (Sym2.map.injective Sum.inl_injective)).mp
    (walkSumLeft_edges c ▸ hc.isTrail.edges_nodup)⟩, fun h ↦ ?_,
    (List.nodup_map_iff Sum.inl_injective).mp (htail ▸ hc.support_nodup)⟩
  have hl := walkSumLeft_length c; rw [h, Walk.length_nil] at hl
  exact hc.ne_nil (Walk.length_eq_zero_iff.mp hl.symm).eq_nil

private lemma egirth_sum {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).egirth = min G.egirth H.egirth := by
  have hL : G ⊑ G ⊕g H := ⟨⟨(Embedding.sumInl (G := G) (H := H)).toHom,
    (Embedding.sumInl (G := G) (H := H)).injective⟩⟩
  have hR : H ⊑ G ⊕g H := ⟨⟨(Embedding.sumInr (G := G) (H := H)).toHom,
    (Embedding.sumInr (G := G) (H := H)).injective⟩⟩
  refine le_antisymm (le_min hL.egirth_le hR.egirth_le) (le_egirth.mpr ?_)
  rintro (u | w) c hc
  · exact (min_le_left _ _).trans
      (walkSumLeft_length c ▸ (walkSumLeft_isCycle hc).egirth_le_length)
  · have hsw : (Iso.sumComm (G := G) (H := H)).toHom (.inr w) = .inl w := rfl
    let c' : (H ⊕g G).Walk (.inl w) (.inl w) :=
      (c.map (Iso.sumComm (G := G) (H := H)).toHom).copy hsw hsw
    have hc' : c'.IsCycle := (Walk.isCycle_copy _ hsw).mpr
      (hc.map (Iso.sumComm (G := G) (H := H)).injective)
    have hlen : (walkSumLeft c').length = c.length :=
      (walkSumLeft_length c').trans ((Walk.length_copy _ hsw hsw).trans (Walk.length_map _ _))
    exact (min_le_right _ _).trans (hlen ▸ (walkSumLeft_isCycle hc').egirth_le_length)

private lemma vertexCycleCount_sum_inl {W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : ℕ) (u : V) :
    vertexCycleCount (G ⊕g H) g (.inl u) = vertexCycleCount G g u := by
  classical
  let f : Sym2 V ↪ Sym2 (V ⊕ W) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  have hcyc : ∀ s : Finset (Sym2 V), G.IsSimpleCycleEdgeSet s →
      (G ⊕g H).IsSimpleCycleEdgeSet (s.map f) := fun s ⟨u₀, c, hc, hmem⟩ ↦
    ⟨(Embedding.sumInl (G := G) (H := H)).toHom u₀,
      c.map (Embedding.sumInl (G := G) (H := H)).toHom, hc.map Sum.inl_injective, fun x ↦ by
        rw [Finset.mem_map, Walk.edges_map, List.mem_map]
        have hto : ∀ y, (Embedding.sumInl (G := G) (H := H)).toHom y = Sum.inl y := fun _ ↦ rfl
        simp only [f, Function.Embedding.coeFn_mk, hto]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mp hy, hyx⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨y, (hmem y).mpr hy, hyx⟩⟩⟩
  rw [vertexCycleCount_def, vertexCycleCount_def, eq_comm]
  refine Finset.card_bij
    (fun γ _ ↦ (⟨γ.edges.map f, hcyc _ γ.isSimpleCycleEdgeSet⟩ : SimpleCycle (G ⊕g H))) ?_ ?_ ?_
  · intro γ hγ; rw [mem_vertexCyclesOfLength] at hγ; obtain ⟨x, hx, hux⟩ := hγ.2
    exact (mem_vertexCyclesOfLength (G ⊕g H) g (.inl u) _).mpr
      ⟨by rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ.1],
        f x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
        (mem_sym2Map_iff_of_injective Sum.inl_injective).mpr hux⟩
  · intro γ₁ _ γ₂ _ heq; apply SimpleCycle.ext; ext x
    have := congrArg (fun s : Finset (Sym2 (V ⊕ W)) ↦ f x ∈ s) (congrArg SimpleCycle.edges heq)
    simpa [Finset.mem_map] using this
  · intro γ' hγ'; obtain ⟨hlen, e, he, hue⟩ := (mem_vertexCyclesOfLength _ _ _ _).mp hγ'
    obtain ⟨_, c₀, hc₀, rfl⟩ := γ'.exists_ofWalk_eq
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he; rw [SimpleCycle.length_ofWalk] at hlen
    have hu : Sum.inl u ∈ c₀.support := by
      induction e using Sym2.ind with | _ a b =>
      exact (Sym2.mem_iff.mp hue).elim (fun h ↦ h ▸ c₀.fst_mem_support_of_mem_edges he)
        (fun h ↦ h ▸ c₀.snd_mem_support_of_mem_edges he)
    let c := c₀.rotate (.inl u) hu; have hc' := walkSumLeft_isCycle (hc₀.rotate hu)
    let γ := SimpleCycle.ofWalk (walkSumLeft c) hc'
    obtain ⟨e₀, he₀, hu₀⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc'.not_nil).mp
      (Walk.start_mem_support _)
    refine ⟨γ, (mem_vertexCyclesOfLength G g u γ).mpr ⟨by
        rw [SimpleCycle.length_ofWalk, walkSumLeft_length]
        exact (Walk.length_rotate c₀ (.inl u) hu).trans hlen,
        e₀, (SimpleCycle.mem_edges_ofWalk_iff _ hc' e₀).mpr he₀, hu₀⟩, ?_⟩
    apply SimpleCycle.ext; ext x
    simp only [SimpleCycle.edges_mk, Finset.mem_map, f, Function.Embedding.coeFn_mk,
      ← SimpleCycle.ofWalk_rotate c₀ hc₀ hu, SimpleCycle.mem_edges_ofWalk_iff]
    rw [← walkSumLeft_edges c]; simp [γ, List.mem_map]

/-- Disjoint sum of two vertex-girth-regular graphs with the same `(k, g, lam)` is
`vgr(v₁ + v₂, k, g, lam)`. -/
theorem IsVGRWith.sum {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {v₁ v₂ k g lam : ℕ}
    (hG : IsVGRWith G v₁ k g lam) (hH : IsVGRWith H v₂ k g lam) :
    IsVGRWith (G ⊕g H) (v₁ + v₂) k g lam := by
  classical
  rw [isVGRWith_iff]; have hdegG := hG.isRegularOfDegree; have hdegH := hH.isRegularOfDegree
  refine ⟨by rw [Fintype.card_sum, hG.card_eq, hH.card_eq], ?_,
    by rw [egirth_sum, hG.egirth_eq, hH.egirth_eq, min_self], ?_⟩
  · rintro (u | w)
    · rw [← card_neighborSet_eq_degree, ← hdegG u, ← card_neighborSet_eq_degree]
      exact Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl v', hv => ⟨v', hv⟩ | .inr _, hw => False.elim (by simp at hw),
        fun ⟨v', hv⟩ ↦ ⟨.inl v', hv⟩,
        fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp at hx, fun ⟨_, _⟩ ↦ rfl⟩
    · rw [← card_neighborSet_eq_degree, ← hdegH w, ← card_neighborSet_eq_degree]
      exact Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ match x, hx with
        | .inr w', hw => ⟨w', hw⟩ | .inl _, hv => False.elim (by simp at hv),
        fun ⟨w', hw⟩ ↦ ⟨.inr w', hw⟩,
        fun ⟨x, hx⟩ ↦ by cases x with | inl _ => simp at hx | inr _ => rfl, fun ⟨_, _⟩ ↦ rfl⟩
  · rintro (u | w)
    · rw [vertexCycleCount_sum_inl, hG.vertexCycleCount_eq]
    · rw [← iso_vertexCycleCount_eq (Iso.sumComm (G := G) (H := H)) g (.inr w),
        Iso.sumComm_apply, Sum.swap_inr, vertexCycleCount_sum_inl, hH.vertexCycleCount_eq]

/-- Existence of a bipartite `vgr(v, k, g, lam)`-graph on `Fin v`. -/
@[expose] def ExistsBipartiteVGR (v k g lam : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin v), IsVGRWith G v k g lam ∧ G.IsBipartite

theorem existsBipartiteVGR_def (v k g lam : ℕ) :
    ExistsBipartiteVGR v k g lam =
      ∃ G : SimpleGraph (Fin v), IsVGRWith G v k g lam ∧ G.IsBipartite := rfl

@[simp, grind =] theorem existsBipartiteVGR_iff (v k g lam : ℕ) :
    ExistsBipartiteVGR v k g lam ↔
      ∃ G : SimpleGraph (Fin v), IsVGRWith G v k g lam ∧ G.IsBipartite := Iff.rfl

/-- Any bipartite `SimpleGraph V` satisfying `IsVGRWith G v k g lam` witnesses
`ExistsBipartiteVGR v k g lam`. -/
theorem IsVGRWith.existsBipartiteVGR [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) (hbip : G.IsBipartite) : ExistsBipartiteVGR v k g lam :=
  ⟨G.overFin h.card_eq, (iso_isVGRWith_iff (G.overFinIso h.card_eq)).mp h,
    (iso_isBipartite_iff (G.overFinIso h.card_eq)).mp hbip⟩

/-- Every bipartite `vgr(v, k, g, lam)`-graph is in particular a `vgr(v, k, g, lam)`-graph. -/
theorem ExistsBipartiteVGR.existsVGR {v k g lam : ℕ} (h : ExistsBipartiteVGR v k g lam) :
    ExistsVGR v k g lam := let ⟨G, hG, _⟩ := h; ⟨G, hG⟩

/-- The minimum order `n(k, g, lam)` of a `vgr(v, k, g, lam)`-graph, or `⊤` if none exists. -/
noncomputable def vgrMinOrder (k g lam : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ v : ℕ, (v : ℕ∞) = m ∧ ExistsVGR v k g lam}

theorem vgrMinOrder_def (k g lam : ℕ) :
    vgrMinOrder k g lam = sInf {m : ℕ∞ | ∃ v : ℕ, (v : ℕ∞) = m ∧ ExistsVGR v k g lam} := by rfl

/-- Upper bound for `vgrMinOrder` from an explicit `ExistsVGR` witness. -/
theorem vgrMinOrder_le {v k g lam : ℕ} (h : ExistsVGR v k g lam) : vgrMinOrder k g lam ≤ v :=
  sInf_le ⟨v, rfl, h⟩

/-- Upper bound for `vgrMinOrder` from any finite graph satisfying `IsVGRWith`. -/
theorem IsVGRWith.vgrMinOrder_le [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) : vgrMinOrder k g lam ≤ v :=
  Papers.arxiv_2408_14557.vgrMinOrder_le h.existsVGR

/-- Universal lower-bound characterization for `vgrMinOrder`. -/
theorem le_vgrMinOrder_iff {m : ℕ∞} {k g lam : ℕ} :
    m ≤ vgrMinOrder k g lam ↔ ∀ v : ℕ, ExistsVGR v k g lam → m ≤ v := by
  rw [vgrMinOrder_def, le_sInf_iff]; refine ⟨fun h v hv ↦ h (v : ℕ∞) ⟨v, rfl, hv⟩, ?_⟩
  rintro h _ ⟨v, rfl, hv⟩; exact h v hv

private lemma natCast_sInf_mem_of_ne_top {P : ℕ → Prop}
    (h : sInf {m : ℕ∞ | ∃ v : ℕ, (v : ℕ∞) = m ∧ P v} ≠ ⊤) :
    ∃ v : ℕ, (v : ℕ∞) = sInf {m : ℕ∞ | ∃ v : ℕ, (v : ℕ∞) = m ∧ P v} ∧ P v := by
  have hne : {m : ℕ∞ | ∃ v : ℕ, (v : ℕ∞) = m ∧ P v}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty] at h; exact h rfl
  have hneN : {v : ℕ | P v}.Nonempty := let ⟨_, v, _, hv⟩ := hne; ⟨v, hv⟩
  refine ⟨sInf {v : ℕ | P v},
    le_antisymm ?_ (sInf_le ⟨sInf {v : ℕ | P v}, rfl, Nat.sInf_mem hneN⟩), Nat.sInf_mem hneN⟩
  refine le_sInf ?_; rintro _ ⟨v, rfl, hv⟩; exact Nat.cast_le.mpr (Nat.sInf_le hv)

/-- If `vgrMinOrder k g lam ≠ ⊤`, it is attained by a `vgr(v, k, g, lam)`-graph. -/
theorem exists_existsVGR_eq_vgrMinOrder {k g lam : ℕ} (h : vgrMinOrder k g lam ≠ ⊤) :
    ∃ v : ℕ, (v : ℕ∞) = vgrMinOrder k g lam ∧ ExistsVGR v k g lam :=
  natCast_sInf_mem_of_ne_top h

/-- Bounded-existence characterization of `vgrMinOrder k g lam ≤ v`. -/
theorem vgrMinOrder_le_iff {v k g lam : ℕ} :
    vgrMinOrder k g lam ≤ v ↔ ∃ v' ≤ v, ExistsVGR v' k g lam := by
  refine ⟨fun hle ↦ ?_, fun ⟨v', hv', hex⟩ ↦ (vgrMinOrder_le hex).trans (Nat.cast_le.mpr hv')⟩
  obtain ⟨v', hv'_eq, hex⟩ := exists_existsVGR_eq_vgrMinOrder fun htop ↦
    (ENat.natCast_lt_top v).not_ge (htop ▸ hle)
  exact ⟨v', Nat.cast_le.mp (hv'_eq.trans_le hle), hex⟩

/-- `vgrMinOrder k g lam = ⊤` if and only if no `vgr(v, k, g, lam)`-graph exists. -/
theorem vgrMinOrder_eq_top_iff {k g lam : ℕ} :
    vgrMinOrder k g lam = ⊤ ↔ ∀ v : ℕ, ¬ ExistsVGR v k g lam := by
  refine ⟨fun htop v hex ↦ (ENat.natCast_lt_top v).not_ge (htop ▸ vgrMinOrder_le hex),
    fun hno ↦ ?_⟩
  rw [vgrMinOrder_def, sInf_eq_top]; rintro _ ⟨v, rfl, hex⟩; exact (hno v hex).elim

/-- `vgrMinOrder k g lam ≠ ⊤` if and only if some `vgr(v, k, g, lam)`-graph exists. -/
theorem vgrMinOrder_ne_top_iff {k g lam : ℕ} :
    vgrMinOrder k g lam ≠ ⊤ ↔ ∃ v : ℕ, ExistsVGR v k g lam := by
  rw [ne_eq, vgrMinOrder_eq_top_iff]; push Not; rfl

/-- The minimum order `n_2(k, g, lam)` of a bipartite `vgr(v, k, g, lam)`-graph, or `⊤` if none
exists. -/
noncomputable def vgrBipartiteMinOrder (k g lam : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ v : ℕ, (v : ℕ∞) = m ∧ ExistsBipartiteVGR v k g lam}

theorem vgrBipartiteMinOrder_def (k g lam : ℕ) :
    vgrBipartiteMinOrder k g lam =
      sInf {m : ℕ∞ | ∃ v : ℕ, (v : ℕ∞) = m ∧ ExistsBipartiteVGR v k g lam} := by rfl

/-- Upper bound for `vgrBipartiteMinOrder` from an explicit `ExistsBipartiteVGR` witness. -/
theorem vgrBipartiteMinOrder_le {v k g lam : ℕ} (h : ExistsBipartiteVGR v k g lam) :
    vgrBipartiteMinOrder k g lam ≤ v := sInf_le ⟨v, rfl, h⟩

/-- Upper bound for `vgrBipartiteMinOrder` from any finite bipartite `IsVGRWith` graph. -/
theorem IsVGRWith.vgrBipartiteMinOrder_le [Fintype V] {G : SimpleGraph V} {v k g lam : ℕ}
    (h : IsVGRWith G v k g lam) (hbip : G.IsBipartite) : vgrBipartiteMinOrder k g lam ≤ v :=
  Papers.arxiv_2408_14557.vgrBipartiteMinOrder_le (h.existsBipartiteVGR hbip)

/-- Universal lower-bound characterization for `vgrBipartiteMinOrder`. -/
theorem le_vgrBipartiteMinOrder_iff {m : ℕ∞} {k g lam : ℕ} :
    m ≤ vgrBipartiteMinOrder k g lam ↔ ∀ v : ℕ, ExistsBipartiteVGR v k g lam → m ≤ v := by
  rw [vgrBipartiteMinOrder_def, le_sInf_iff]; refine ⟨fun h v hv ↦ h (v : ℕ∞) ⟨v, rfl, hv⟩, ?_⟩
  rintro h _ ⟨v, rfl, hv⟩; exact h v hv

/-- If `vgrBipartiteMinOrder k g lam ≠ ⊤`, it is attained by a bipartite `vgr`-graph. -/
theorem exists_existsBipartiteVGR_eq_vgrBipartiteMinOrder {k g lam : ℕ}
    (h : vgrBipartiteMinOrder k g lam ≠ ⊤) :
    ∃ v : ℕ, (v : ℕ∞) = vgrBipartiteMinOrder k g lam ∧ ExistsBipartiteVGR v k g lam :=
  natCast_sInf_mem_of_ne_top h

/-- Bounded-existence characterization of `vgrBipartiteMinOrder k g lam ≤ v`. -/
theorem vgrBipartiteMinOrder_le_iff {v k g lam : ℕ} :
    vgrBipartiteMinOrder k g lam ≤ v ↔ ∃ v' ≤ v, ExistsBipartiteVGR v' k g lam := by
  refine ⟨fun hle ↦ ?_, fun ⟨v', hv', hex⟩ ↦
    (vgrBipartiteMinOrder_le hex).trans (Nat.cast_le.mpr hv')⟩
  obtain ⟨v', hv'_eq, hex⟩ := exists_existsBipartiteVGR_eq_vgrBipartiteMinOrder fun htop ↦
    (ENat.natCast_lt_top v).not_ge (htop ▸ hle)
  exact ⟨v', Nat.cast_le.mp (hv'_eq.trans_le hle), hex⟩

/-- `vgrBipartiteMinOrder k g lam = ⊤` iff no bipartite `vgr(v, k, g, lam)`-graph exists. -/
theorem vgrBipartiteMinOrder_eq_top_iff {k g lam : ℕ} :
    vgrBipartiteMinOrder k g lam = ⊤ ↔ ∀ v : ℕ, ¬ ExistsBipartiteVGR v k g lam := by
  refine ⟨fun htop v hex ↦ (ENat.natCast_lt_top v).not_ge (htop ▸ vgrBipartiteMinOrder_le hex),
    fun hno ↦ ?_⟩
  rw [vgrBipartiteMinOrder_def, sInf_eq_top]; rintro _ ⟨v, rfl, hex⟩; exact (hno v hex).elim

/-- `vgrBipartiteMinOrder k g lam ≠ ⊤` iff some bipartite `vgr(v, k, g, lam)`-graph exists. -/
theorem vgrBipartiteMinOrder_ne_top_iff {k g lam : ℕ} :
    vgrBipartiteMinOrder k g lam ≠ ⊤ ↔ ∃ v : ℕ, ExistsBipartiteVGR v k g lam := by
  rw [ne_eq, vgrBipartiteMinOrder_eq_top_iff]; push Not; rfl

/-- General vs bipartite VGR minimum order: `n(k, g, lam) ≤ n_2(k, g, lam)`. -/
theorem vgrMinOrder_le_vgrBipartiteMinOrder (k g lam : ℕ) :
    vgrMinOrder k g lam ≤ vgrBipartiteMinOrder k g lam :=
  le_vgrBipartiteMinOrder_iff.mpr fun _ hbip ↦ vgrMinOrder_le hbip.existsVGR

end VGRDefinitions

/-! ### 3. Moore Bound, Moore Graphs, and Extremal Cycle Count `nc` -/

section MooreAndNC

/-- Unified Moore lower bound `M(k, g)` on the order of a `(k, g)`-graph. -/
@[expose] def mooreBound (k g : ℕ) : ℕ :=
  if Odd g then mooreBoundOdd k ((g - 1) / 2) else mooreBoundEven k (g / 2)

theorem mooreBound_def (k g : ℕ) :
    mooreBound k g = if Odd g then mooreBoundOdd k ((g - 1) / 2) else mooreBoundEven k (g / 2) :=
  rfl

@[simp, grind =] theorem mooreBound_of_odd (k : ℕ) {g : ℕ} (hg : Odd g) :
    mooreBound k g = mooreBoundOdd k ((g - 1) / 2) := by
  rw [mooreBound_def]; exact ite_eq_left_iff.mpr fun hno ↦ (hno hg).elim

@[simp, grind =] theorem mooreBound_of_even (k : ℕ) {g : ℕ} (hg : Even g) :
    mooreBound k g = mooreBoundEven k (g / 2) := by
  rw [mooreBound_def]
  exact ite_eq_right_iff.mpr fun hodd ↦ (Nat.not_odd_iff_even.mpr hg hodd).elim

/-- Odd-girth summation expansion of `mooreBound` over `Finset.range ((g - 1) / 2)`. -/
theorem mooreBound_eq_sum_range_of_odd (k : ℕ) {g : ℕ} (hg : Odd g) :
    mooreBound k g = 1 + ∑ i ∈ Finset.range ((g - 1) / 2), k * (k - 1) ^ i := by
  rw [mooreBound_of_odd k hg, mooreBoundOdd_def, Finset.mul_sum]

/-- Odd-girth summation expansion `M(k, g) = 1 + ∑_{i=0}^{(g-3)/2} k (k - 1)^i` for odd `g ≥ 3`. -/
theorem mooreBound_eq_sum_Icc_of_odd (k : ℕ) {g : ℕ} (hg : Odd g) (hg3 : 3 ≤ g) :
    mooreBound k g = 1 + ∑ i ∈ Finset.Icc 0 ((g - 3) / 2), k * (k - 1) ^ i := by
  rw [mooreBound_eq_sum_range_of_odd k hg, show Finset.range ((g - 1) / 2) =
    Finset.Icc 0 ((g - 3) / 2) by ext i; simp; omega]

/-- Even-girth summation expansion of `mooreBound` over `Finset.range (g / 2)`. -/
theorem mooreBound_eq_sum_range_of_even (k : ℕ) {g : ℕ} (hg : Even g) :
    mooreBound k g = 2 * ∑ i ∈ Finset.range (g / 2), (k - 1) ^ i := by
  rw [mooreBound_of_even k hg, mooreBoundEven_def]

/-- Even-girth summation expansion `M(k, g) = 2 ∑_{i=0}^{(g-2)/2} (k - 1)^i` for even `g ≥ 2`. -/
theorem mooreBound_eq_sum_Icc_of_even (k : ℕ) {g : ℕ} (hg : Even g) (hg2 : 2 ≤ g) :
    mooreBound k g = 2 * ∑ i ∈ Finset.Icc 0 ((g - 2) / 2), (k - 1) ^ i := by
  rw [mooreBound_eq_sum_range_of_even k hg, show Finset.range (g / 2) =
    Finset.Icc 0 ((g - 2) / 2) by ext i; simp; omega]

@[simp, grind =] theorem mooreBound_three (k : ℕ) : mooreBound k 3 = 1 + k := by
  rw [mooreBound_of_odd k (by decide : Odd 3)]; simp

/-- For `k = 2` and `3 ≤ g`, `mooreBound 2 g = g`. -/
theorem mooreBound_two_left {g : ℕ} (hg : 3 ≤ g) : mooreBound 2 g = g := by
  rcases Nat.even_or_odd g with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
    [rw [mooreBound_of_even 2 ⟨m, hm⟩, mooreBoundEven_def];
     rw [mooreBound_of_odd 2 ⟨m, hm⟩, mooreBoundOdd_def]] <;>
    (simp only [show (2 : ℕ) - 1 = 1 by decide, one_pow, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]; omega)

/-- Concrete evaluation `mooreBound 3 3 = 4`. -/
theorem mooreBound_three_three : mooreBound 3 3 = 4 := by rw [mooreBound_three]

@[simp, grind =] theorem mooreBound_three_four : mooreBound 3 4 = 6 := by
  rw [mooreBound_of_even 3 (by decide : Even 4)]; simp

/-- A finite simple graph `G` on `V` is a `(k, g)`-**Moore graph** if it is `k`-regular, has
extended girth `g`, and has order `Fintype.card V = mooreBound k g`. -/
def IsMooreGraph {V : Type*} (G : SimpleGraph V) [Fintype V] (k g : ℕ) : Prop := by
  classical exact G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧ Fintype.card V = mooreBound k g

@[simp, grind =] theorem isMooreGraph_iff {V : Type*} (G : SimpleGraph V) [Fintype V]
    [G.LocallyFinite] (k g : ℕ) : IsMooreGraph G k g ↔
      G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧ Fintype.card V = mooreBound k g := by
  classical simp only [IsMooreGraph, isRegularOfDegree_congr inferInstance _]

theorem isMooreGraph_def {V : Type*} (G : SimpleGraph V) [Fintype V] [G.LocallyFinite] (k g : ℕ) :
    IsMooreGraph G k g =
      (G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧ Fintype.card V = mooreBound k g) :=
  propext (isMooreGraph_iff G k g)

/-- A `(k, g)`-Moore graph is `k`-regular. -/
theorem IsMooreGraph.isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k g : ℕ} (h : IsMooreGraph G k g) : G.IsRegularOfDegree k :=
  (isMooreGraph_iff G k g).mp h |>.1

/-- A `(k, g)`-Moore graph has extended girth `g`. -/
theorem IsMooreGraph.egirth_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k g : ℕ}
    (h : IsMooreGraph G k g) : G.egirth = (g : ℕ∞) := by
  classical exact (isMooreGraph_iff G k g).mp h |>.2.1

/-- A `(k, g)`-Moore graph has order `mooreBound k g`. -/
theorem IsMooreGraph.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k g : ℕ}
    (h : IsMooreGraph G k g) : Fintype.card V = mooreBound k g := by
  classical exact (isMooreGraph_iff G k g).mp h |>.2.2

/-- Graph isomorphisms preserve and reflect `IsMooreGraph`. -/
theorem iso_isMooreGraph_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k g : ℕ} :
    IsMooreGraph G k g ↔ IsMooreGraph H k g := by
  classical
  rw [isMooreGraph_iff G, isMooreGraph_iff H]
  exact ⟨fun ⟨hreg, hg, hcard⟩ ↦ ⟨(iso_isRegularOfDegree_iff e k).mp hreg,
      e.egirth_eq.symm.trans hg, e.card_eq.symm.trans hcard⟩,
    fun ⟨hreg, hg, hcard⟩ ↦ ⟨(iso_isRegularOfDegree_iff e k).mpr hreg,
      e.egirth_eq.trans hg, e.card_eq.trans hcard⟩⟩

/-- Upper bound `nc(k, g) = ⌊k * (k - 1)^(g / 2) / 2⌋` on vertex girth-cycle counts. -/
@[expose] def nc (k g : ℕ) : ℕ := (k * (k - 1) ^ (g / 2)) / 2

theorem nc_def (k g : ℕ) : nc k g = (k * (k - 1) ^ (g / 2)) / 2 := rfl

/-- For every `k : ℕ` and `g ≥ 2`, the product `k * (k - 1) ^ (g / 2)` is even. -/
theorem even_mul_sub_one_pow (k : ℕ) {g : ℕ} (hg : 2 ≤ g) : Even (k * (k - 1) ^ (g / 2)) := by
  rcases Nat.even_or_odd k with hk | ⟨r, rfl⟩; · exact hk.mul_right _
  rw [show g / 2 = (g / 2 - 1) + 1 by omega, pow_succ']
  exact (Even.mul_right ⟨r, by omega⟩ _).mul_left _

/-- Exact division identity `2 * nc k g = k * (k - 1) ^ (g / 2)` for `2 ≤ g`. -/
theorem two_mul_nc (k : ℕ) {g : ℕ} (hg : 2 ≤ g) : 2 * nc k g = k * (k - 1) ^ (g / 2) := by
  rw [nc_def]; exact Nat.mul_div_cancel' (even_mul_sub_one_pow k hg).two_dvd

/-- Evaluation of `nc` for odd `g`. -/
theorem nc_of_odd (k : ℕ) {g : ℕ} (hg : Odd g) : nc k g = (k * (k - 1) ^ ((g - 1) / 2)) / 2 := by
  obtain ⟨m, rfl⟩ := hg; rw [nc_def, show (2 * m + 1) / 2 = (2 * m + 1 - 1) / 2 by omega]

/-- Evaluation of `nc` at an even girth `2 * m`. -/
theorem nc_two_mul (k m : ℕ) : nc k (2 * m) = (k * (k - 1) ^ m) / 2 := by
  rw [nc_def, Nat.mul_div_right _ (by decide : 0 < 2)]

@[simp, grind =] theorem nc_three (k : ℕ) : nc k 3 = k.choose 2 := by
  rw [nc_def, show (3 : ℕ) / 2 = 1 by decide, pow_one, Nat.choose_two_right]

/-- For `k = 2` and `2 ≤ g`, `nc 2 g = 1`. -/
theorem nc_two_left {g : ℕ} (hg : 2 ≤ g) : nc 2 g = 1 := by
  have h := two_mul_nc 2 hg
  simp only [show (2 : ℕ) - 1 = 1 by decide, one_pow, mul_one] at h; omega

/-- Concrete evaluation `nc 3 3 = 3`. -/
theorem nc_three_three : nc 3 3 = 3 := by decide

@[simp, grind =] theorem nc_three_four : nc 3 4 = 6 := by decide

end MooreAndNC

end Papers.arxiv_2408_14557
