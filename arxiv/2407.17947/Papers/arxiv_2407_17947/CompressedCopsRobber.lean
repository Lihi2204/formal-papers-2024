module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.CompressedCFI

/-!
# Twistings and Compressed Cops-and-Robber Games

This module formalizes the second half of Section 5 and Appendix C of Christoph Berkholz, Moritz
Lichter, and Harry Vinall-Smeeth, *Supercritical Size-Width Tree-Like Resolution Trade-Offs for
Graph Isomorphism* (`arXiv:2407.17947`), including unconditional proofs of the cited lemmas from
Grohe–Lichter–Neuen–Schweitzer (FOCS 2023):

- `G`-twistings `IsTwisting`, `r`-compressible twistings `IsCompressibleTwisting`, symmetric
  difference closure, and induced CFI isomorphisms `twistingIso` (Grohe–Lichter–Neuen–Schweitzer
  Lemmas 12 and 13).
- The compressed `k`-Cops and Robber game and **Lemma
  `lem:lowerbound-compressed-cops-and-robbers`**.
- Roadblocks, the compressed and blocking `k`-Cops and Robber game, and
  **Lemma `lem:robber-to-duplictor-blocking`**.

## Main definitions

- `Papers.arxiv_2407_17947.IsTwisting`, `Papers.arxiv_2407_17947.IsCompressibleTwisting`,
  `Papers.arxiv_2407_17947.twistingIso`
- `Papers.arxiv_2407_17947.RobberWins`, `Papers.arxiv_2407_17947.CRPiece`,
  `Papers.arxiv_2407_17947.CopsBlockingWins`, `Papers.arxiv_2407_17947.RobberBlockingWins`

## Main results

- `Papers.arxiv_2407_17947.twistingIso_preserves_cfiEquiv`
- `Papers.arxiv_2407_17947.lowerbound_compressed_cops_and_robbers`
  (Lemma `lem:lowerbound-compressed-cops-and-robbers`)
- `Papers.arxiv_2407_17947.robber_to_duplicator_blocking`
  (Lemma `lem:robber-to-duplictor-blocking`)
- `Papers.arxiv_2407_17947.blockingEquiv_compCFI_of_robberBlockingWins`
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Twistings and induced CFI isomorphisms -/

section TwistingsBasic

variable {V : Type*} [DecidableEq V]

/-- **Definition of `G`-Twisting** (`arXiv:2407.17947`, Section 5):
a set `T : Finset (V × V)` of directed edges of `G` with even out-degree at every vertex `u`. -/
def IsTwisting (G : SimpleGraph V) (T : Finset (V × V)) : Prop :=
  (∀ e ∈ T, G.Adj e.1 e.2) ∧
  (∀ u : V, Even (T.filter fun e ↦ e.1 = u).card)

/-- Characterization of `IsTwisting`. -/
theorem isTwisting_iff {G : SimpleGraph V} {T : Finset (V × V)} :
    IsTwisting G T ↔
      (∀ e ∈ T, G.Adj e.1 e.2) ∧ (∀ u : V, Even (T.filter fun e ↦ e.1 = u).card) :=
  Iff.rfl

/-- `T` twists an edge `{u, v}` of `G` iff `T` contains exactly one of `(u, v)` and `(v, u)`. -/
def TwistsEdge (T : Finset (V × V)) (u v : V) : Prop :=
  xor (decide ((u, v) ∈ T)) (decide ((v, u) ∈ T)) = true

/-- Characterization of `TwistsEdge`. -/
theorem twistsEdge_iff {T : Finset (V × V)} {u v : V} :
    TwistsEdge T u v ↔ xor (decide ((u, v) ∈ T)) (decide ((v, u) ∈ T)) = true :=
  Iff.rfl

/-- `TwistsEdge` is symmetric in `u` and `v`. -/
theorem twistsEdge_comm (T : Finset (V × V)) (u v : V) :
    TwistsEdge T u v ↔ TwistsEdge T v u := by
  simp [TwistsEdge, Bool.xor_comm]

/-- `T` fixes a vertex `u` iff no outgoing directed edge `(u, v)` lies in `T`. -/
def FixesVertex (T : Finset (V × V)) (u : V) : Prop :=
  ∀ v : V, (u, v) ∉ T

omit [DecidableEq V] in
/-- Characterization of `FixesVertex`. -/
theorem fixesVertex_iff {T : Finset (V × V)} {u : V} :
    FixesVertex T u ↔ ∀ v : V, (u, v) ∉ T :=
  Iff.rfl

/-- Symmetric difference of two `G`-twistings is a `G`-twisting. -/
theorem IsTwisting.symmDiff_twisting {G : SimpleGraph V}
    {T₁ T₂ : Finset (V × V)} (h₁ : IsTwisting G T₁) (h₂ : IsTwisting G T₂) :
    IsTwisting G (_root_.symmDiff T₁ T₂) := by
  refine ⟨fun e he ↦ (Finset.mem_symmDiff.1 he).elim (fun h ↦ h₁.1 e h.1) (fun h ↦ h₂.1 e h.1),
    fun u ↦ ?_⟩
  have hfilt : (_root_.symmDiff T₁ T₂).filter (fun e ↦ e.1 = u) =
      _root_.symmDiff (T₁.filter fun e ↦ e.1 = u) (T₂.filter fun e ↦ e.1 = u) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfilt]
  exact even_card_symmDiff (h₁.2 u) (h₂.2 u)

/-- Symmetric difference of twistings xors their twisted edges. -/
theorem twistsEdge_symmDiff (T₁ T₂ : Finset (V × V)) (u v : V) :
    TwistsEdge (_root_.symmDiff T₁ T₂) u v ↔ (TwistsEdge T₁ u v ↔ ¬ TwistsEdge T₂ u v) := by
  simp only [TwistsEdge, decide_mem_symmDiff]
  cases decide ((u, v) ∈ T₁) <;> cases decide ((v, u) ∈ T₁) <;>
    cases decide ((u, v) ∈ T₂) <;> cases decide ((v, u) ∈ T₂) <;> simp

/-- Edge-label update induced by a twisting `T`: flips `g` precisely on edges twisted by `T`. -/
def twistEdgeFun (T : Finset (V × V)) (g : Sym2 V → Bool) : Sym2 V → Bool :=
  Quot.lift (fun uv ↦ xor (g s(uv.1, uv.2)) (xor (decide (uv ∈ T)) (decide (uv.swap ∈ T))))
    (by
      rintro ⟨u, v⟩ ⟨u', v'⟩ h
      rcases Sym2.rel_iff'.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [Prod.swap_prod_mk, Sym2.eq_swap]
        rw [Bool.xor_comm (decide ((v', u') ∈ T))])

/-- Value of `twistEdgeFun T g` on `s(u, v)`. -/
theorem twistEdgeFun_apply (T : Finset (V × V)) (g : Sym2 V → Bool) (u v : V) :
    twistEdgeFun T g s(u, v) =
      xor (g s(u, v)) (xor (decide ((u, v) ∈ T)) (decide ((v, u) ∈ T))) := by
  rw [twistEdgeFun]
  rfl

/-- Two edge labellings `f, g` twist only a single undirected edge `e ∈ E(G)`. -/
def TwistsOnlyEdge (G : SimpleGraph V) (f g : Sym2 V → Bool) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ u v : V, G.Adj u v → (f s(u, v) ≠ g s(u, v) ↔ s(u, v) = e)

omit [DecidableEq V] in
/-- Characterization of `TwistsOnlyEdge`. -/
theorem twistsOnlyEdge_iff {G : SimpleGraph V} {f g : Sym2 V → Bool} {e : Sym2 V} :
    TwistsOnlyEdge G f g e ↔
      e ∈ G.edgeSet ∧ ∀ u v : V, G.Adj u v → (f s(u, v) ≠ g s(u, v) ↔ s(u, v) = e) :=
  Iff.rfl

/-- Helper: updating `TwistsOnlyEdge` when applying a twisting `T` whose twisted edges are
precisely the symmetric difference `{e'} ∆ {e''}`. -/
private theorem twistsOnlyEdge_twist_gen {G : SimpleGraph V} {f g' : Sym2 V → Bool}
    {e' e'' : Sym2 V} {T : Finset (V × V)}
    (htw' : TwistsOnlyEdge G f g' e') (he'' : e'' ∈ G.edgeSet)
    (htwT : ∀ u v : V, G.Adj u v →
      (TwistsEdge T u v ↔ (e' ≠ e'' ∧ (s(u, v) = e' ∨ s(u, v) = e'')))) :
    TwistsOnlyEdge G f (twistEdgeFun T g') e'' := by
  refine ⟨he'', fun u v hadj ↦ ?_⟩
  have h1 := htw'.2 u v hadj
  have h2 := htwT u v hadj
  simp only [twistEdgeFun_apply, TwistsEdge] at h2 ⊢
  by_cases hfg' : f s(u, v) = g' s(u, v) <;>
    by_cases ht : xor (decide ((u, v) ∈ T)) (decide ((v, u) ∈ T)) = true
  · rw [hfg', ht]
    simp only [Bool.bne_true, ne_eq, Bool.eq_not_self, not_false_eq_true, true_iff]
    have hne1 : s(u, v) ≠ e' := fun heq ↦ h1.2 heq hfg'
    exact (h2.1 ht).2.resolve_left hne1
  · have htf : xor (decide ((u, v) ∈ T)) (decide ((v, u) ∈ T)) = false :=
      Bool.eq_false_iff.2 ht
    rw [hfg', htf]
    simp only [Bool.bne_false, ne_eq, not_true_eq_false, false_iff]
    intro heq
    by_cases hee : e' = e''
    · exact h1.2 (heq.trans hee.symm) hfg'
    · exact ht (h2.2 ⟨hee, Or.inr heq⟩)
  · have hfg1 : s(u, v) = e' := h1.1 hfg'
    have hene : e' ≠ e'' := (h2.1 ht).1
    rw [ht]
    have hxor : xor (g' s(u, v)) true = f s(u, v) := by
      cases hA : f s(u, v) <;> cases hB : g' s(u, v) <;> simp_all
    rw [hxor]; simp [hfg1, hene]
  · have htf : xor (decide ((u, v) ∈ T)) (decide ((v, u) ∈ T)) = false :=
      Bool.eq_false_iff.2 ht
    rw [htf]
    simp only [Bool.bne_false, ne_eq, hfg', not_false_eq_true, true_iff]
    have hfg1 : s(u, v) = e' := h1.1 hfg'
    by_cases hee : e' = e''
    · exact hfg1.trans hee
    · exact absurd (h2.2 ⟨hee, Or.inl hfg1⟩) ht

end TwistingsBasic

section TwistingsAndCops

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The set of neighbor indices of `u` along which `T` contains an outgoing directed edge. -/
def twistingLocalSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (V × V)) (u : V) : Finset ℕ :=
  ((G.neighborFinset u).filter fun v ↦ (u, v) ∈ T).image (neighborIdx G u)

/-- Membership in `twistingLocalSet G T u`. -/
theorem mem_twistingLocalSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset (V × V)} {u v : V} (hadj : G.Adj u v) :
    neighborIdx G u v ∈ twistingLocalSet G T u ↔ (u, v) ∈ T := by
  simp only [twistingLocalSet, Finset.mem_image, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨w, ⟨hw, hwT⟩, hidx⟩
    have := neighborIdx_inj G hw hadj hidx
    rwa [← this]
  · intro hvT
    exact ⟨v, ⟨hadj, hvT⟩, rfl⟩

/-- `twistingLocalSet G T u` is a subset of `Finset.range (G.degree u)`. -/
theorem twistingLocalSet_subset_range (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (V × V)) (u : V) :
    twistingLocalSet G T u ⊆ Finset.range (G.degree u) := by
  intro i hi
  simp only [twistingLocalSet, Finset.mem_image, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset] at hi
  obtain ⟨v, ⟨hadj, _⟩, rfl⟩ := hi
  exact Finset.mem_range.2 (neighborIdx_lt_degree G hadj)

/-- For a `G`-twisting `T`, `twistingLocalSet G T u` has even cardinality. -/
theorem even_card_twistingLocalSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (V × V)} (hT : IsTwisting G T) (u : V) :
    Even (twistingLocalSet G T u).card := by
  have hinj : Set.InjOn (neighborIdx G u)
      ↑((G.neighborFinset u).filter fun v ↦ (u, v) ∈ T) := by
    intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    exact neighborIdx_inj G hv₁.1 hv₂.1 heq
  rw [twistingLocalSet, Finset.card_image_of_injOn hinj]
  have hbij : ((G.neighborFinset u).filter fun v ↦ (u, v) ∈ T).card =
      (T.filter fun e ↦ e.1 = u).card := by
    refine Finset.card_bij (fun v _ ↦ (u, v)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.2, trivial⟩
    · intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).2
    · rintro ⟨u', v⟩ h
      simp only [Finset.mem_filter] at h
      obtain ⟨hmem, rfl⟩ := h
      exact ⟨v, Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G u' v).2 (hT.1 _ hmem),
        hmem⟩, rfl⟩
  rw [hbij]
  exact hT.2 u

/-- `T` fixes `u` iff `twistingLocalSet G T u = ∅` (for a `G`-twisting `T`). -/
theorem twistingLocalSet_eq_empty_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (V × V)} (hT : IsTwisting G T) (u : V) :
    twistingLocalSet G T u = ∅ ↔ FixesVertex T u := by
  constructor
  · intro hemp v hvT
    have hadj : G.Adj u v := hT.1 (u, v) hvT
    have hmem : neighborIdx G u v ∈ twistingLocalSet G T u :=
      (mem_twistingLocalSet G hadj).2 hvT
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  · intro hfix
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [twistingLocalSet, Finset.mem_image, Finset.mem_filter] at hi
    obtain ⟨v, ⟨_, hvT⟩, _⟩ := hi
    exact hfix v hvT

/-- **Definition of `r`-Compressible Twisting** (`arXiv:2407.17947`, Section 5):
a `G`-twisting `T` such that equivalent base vertices have identical `twistingLocalSet`. -/
structure IsCompressibleTwisting (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V → V → Prop) (T : Finset (V × V)) : Prop where
  /-- `T` is a `G`-twisting. -/
  isTwisting : IsTwisting G T
  /-- Equivalent base vertices have identical outgoing neighbor-index sets in `T`. -/
  localSet_eq : ∀ {u u' : V}, r u u' → twistingLocalSet G T u = twistingLocalSet G T u'

/-- The empty twisting is `r`-compressible. -/
theorem isCompressibleTwisting_empty (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → Prop) :
    IsCompressibleTwisting G r ∅ :=
  ⟨⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ by simp⟩, fun _ ↦ by
    simp [twistingLocalSet]⟩

/-- `twistingLocalSet` commutes with symmetric difference. -/
theorem twistingLocalSet_symmDiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (T₁ T₂ : Finset (V × V)) (u : V) :
    twistingLocalSet G (_root_.symmDiff T₁ T₂) u =
      _root_.symmDiff (twistingLocalSet G T₁ u) (twistingLocalSet G T₂ u) := by
  ext i
  by_cases hi : i < G.degree u
  · obtain ⟨v, ⟨hadj, rfl⟩, _⟩ := exists_unique_adj_neighborIdx_eq G u hi
    rw [Finset.mem_symmDiff, mem_twistingLocalSet G hadj, mem_twistingLocalSet G hadj,
      mem_twistingLocalSet G hadj, Finset.mem_symmDiff]
  · have hnot : ∀ T, i ∉ twistingLocalSet G T u := fun T h ↦
      hi (Finset.mem_range.1 (twistingLocalSet_subset_range G T u h))
    simp [Finset.mem_symmDiff, hnot]

/-- Symmetric difference of two `r`-compressible twistings is `r`-compressible. -/
theorem IsCompressibleTwisting.symmDiff_twisting {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} {T₁ T₂ : Finset (V × V)}
    (h₁ : IsCompressibleTwisting G r T₁) (h₂ : IsCompressibleTwisting G r T₂) :
    IsCompressibleTwisting G r (_root_.symmDiff T₁ T₂) :=
  ⟨h₁.isTwisting.symmDiff_twisting h₂.isTwisting, fun hrel ↦ by
    rw [twistingLocalSet_symmDiff, twistingLocalSet_symmDiff, h₁.localSet_eq hrel,
      h₂.localSet_eq hrel]⟩

/-- **Grohe–Lichter–Neuen–Schweitzer (FOCS 2023), Lemmas 12 & 13**:
the involution `ψ_T(u, a) = (u, a ∆ twistingLocalSet G T u)` is a colored graph isomorphism
`cfiGraph G g ≃ cfiGraph G (twistEdgeFun T g)` that preserves and reflects `cfiEquiv r` whenever
`T` is `r`-compressible. -/
def twistingIso {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (V × V)}
    (hT : IsTwisting G T) (g : Sym2 V → Bool) :
    ColoredGraph.Iso (cfiGraph G g) (cfiGraph G (twistEdgeFun T g)) where
  toEquiv :=
    { toFun := fun x ↦
        ⟨x.origin, symmDiff x.vec (twistingLocalSet G T x.origin),
         symmDiff_subset_of_subset x.subset_range (twistingLocalSet_subset_range G T x.origin),
         even_card_symmDiff x.even_card (even_card_twistingLocalSet hT x.origin)⟩
      invFun := fun x ↦
        ⟨x.origin, symmDiff x.vec (twistingLocalSet G T x.origin),
         symmDiff_subset_of_subset x.subset_range (twistingLocalSet_subset_range G T x.origin),
         even_card_symmDiff x.even_card (even_card_twistingLocalSet hT x.origin)⟩
      left_inv := fun x ↦ by apply CFIVertex.ext <;> simp
      right_inv := fun x ↦ by apply CFIVertex.ext <;> simp }
  map_adj_iff' {x y} := by
    simp only [cfiGraph_adj_iff, Equiv.coe_fn_mk, twistEdgeFun_apply]
    refine and_congr_right fun hadj ↦ ?_
    have h1 : decide (neighborIdx G x.origin y.origin ∈
        symmDiff x.vec (twistingLocalSet G T x.origin)) =
        xor (decide (neighborIdx G x.origin y.origin ∈ x.vec))
            (decide ((x.origin, y.origin) ∈ T)) := by
      rw [decide_mem_symmDiff]
      congr 1
      simp [mem_twistingLocalSet G hadj]
    have h2 : decide (neighborIdx G y.origin x.origin ∈
        symmDiff y.vec (twistingLocalSet G T y.origin)) =
        xor (decide (neighborIdx G y.origin x.origin ∈ y.vec))
            (decide ((y.origin, x.origin) ∈ T)) := by
      rw [decide_mem_symmDiff]
      congr 1
      simp [mem_twistingLocalSet G (G.symm.symm _ _ hadj)]
    rw [h1, h2]
    cases decide (neighborIdx G x.origin y.origin ∈ x.vec) <;>
      cases decide (neighborIdx G y.origin x.origin ∈ y.vec) <;>
      cases decide ((x.origin, y.origin) ∈ T) <;>
      cases decide ((y.origin, x.origin) ∈ T) <;>
      cases g s(x.origin, y.origin) <;> decide
  map_color' _ := by simp [cfiGraph_color]

/-- Origin coordinate of `twistingIso hT g`. -/
theorem twistingIso_origin {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (V × V)}
    (hT : IsTwisting G T) (g : Sym2 V → Bool) (x : CFIVertex G) :
    ((twistingIso hT g).toEquiv x).origin = x.origin := by
  cases x; rw [twistingIso]; rfl

/-- Vector coordinate of `twistingIso hT g`. -/
theorem twistingIso_vec {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (V × V)}
    (hT : IsTwisting G T) (g : Sym2 V → Bool) (x : CFIVertex G) :
    ((twistingIso hT g).toEquiv x).vec = symmDiff x.vec (twistingLocalSet G T x.origin) := by
  cases x; rw [twistingIso]; rfl

/-- `twistingIso` preserves and reflects `cfiEquiv r` whenever `T` is `r`-compressible. -/
theorem twistingIso_preserves_cfiEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} {T : Finset (V × V)} (hT : IsCompressibleTwisting G r T)
    (g : Sym2 V → Bool) (x y : CFIVertex G) :
    cfiEquiv r ((twistingIso hT.isTwisting g).toEquiv x)
      ((twistingIso hT.isTwisting g).toEquiv y) ↔ cfiEquiv r x y := by
  simp only [cfiEquiv_iff, twistingIso_origin, twistingIso_vec]
  refine and_congr_right fun hrel ↦ ?_
  rw [hT.localSet_eq hrel]
  constructor
  · intro heq
    have := congrArg (fun s ↦ symmDiff s (twistingLocalSet G T y.origin)) heq
    simpa using this
  · intro heq; rw [heq]

/-- `twistingIso` fixes `x` iff `T` fixes `x.origin`. -/
theorem twistingIso_apply_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (V × V)} (hT : IsTwisting G T) (g : Sym2 V → Bool) (x : CFIVertex G) :
    (twistingIso hT g).toEquiv x = x ↔ FixesVertex T x.origin := by
  rw [← twistingLocalSet_eq_empty_iff hT x.origin]
  simp only [CFIVertex.ext_iff, twistingIso_origin, twistingIso_vec, true_and]
  constructor
  · intro h
    have := congrArg (fun s ↦ symmDiff x.vec s) h
    simpa [symmDiff_assoc] using this
  · intro h; simp [h]

/-! ### Compressed `k`-Cops and Robber game (non-blocking and blocking) -/

/-- Robber's move condition between edges `e₁, e₂ ∈ E(G)` avoiding a set of cop classes. -/
def ValidNonBlockingMove {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → Prop)
    (cops : Fin k → Option V) (e₁ e₂ : Sym2 V) (T : Finset (V × V)) : Prop :=
  e₂ ∈ G.edgeSet ∧
  IsCompressibleTwisting G r T ∧
  (∀ u v : V, G.Adj u v →
    (TwistsEdge T u v ↔ (e₁ ≠ e₂ ∧ (s(u, v) = e₁ ∨ s(u, v) = e₂)))) ∧
  (∀ i c, cops i = some c → ∀ u, r u c → FixesVertex T u)

/-- Characterization of `ValidNonBlockingMove`. -/
theorem validNonBlockingMove_iff {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} {cops : Fin k → Option V} {e₁ e₂ : Sym2 V} {T : Finset (V × V)} :
    ValidNonBlockingMove G r cops e₁ e₂ T ↔
      e₂ ∈ G.edgeSet ∧
      IsCompressibleTwisting G r T ∧
      (∀ u v : V, G.Adj u v →
        (TwistsEdge T u v ↔ (e₁ ≠ e₂ ∧ (s(u, v) = e₁ ∨ s(u, v) = e₂)))) ∧
      (∀ i c, cops i = some c → ∀ u, r u c → FixesVertex T u) :=
  Iff.rfl

/-- Robber is caught in the non-blocking game if both endpoints of `e` lie in cop-occupied
`r`-classes. -/
def RobberCaughtNonBlocking {k : ℕ} (r : V → V → Prop)
    (cops : Fin k → Option V) (e : Sym2 V) : Prop :=
  ∀ u ∈ e, ∃ i c, cops i = some c ∧ r u c

omit [Fintype V] [LinearOrder V] in
/-- Characterization of `RobberCaughtNonBlocking`. -/
theorem robberCaughtNonBlocking_iff {k : ℕ} {r : V → V → Prop}
    {cops : Fin k → Option V} {e : Sym2 V} :
    RobberCaughtNonBlocking r cops e ↔ ∀ u ∈ e, ∃ i c, cops i = some c ∧ r u c :=
  Iff.rfl

/-- Robber has a winning strategy for `m` rounds in the compressed `k`-Cops and Robber game
(`arXiv:2407.17947`, Section 5). -/
def RobberWins {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → Prop) :
    ℕ → (Fin k → Option V) → Sym2 V → Prop
  | 0, cops, e => e ∈ G.edgeSet ∧ ¬ RobberCaughtNonBlocking r cops e
  | m + 1, cops, e =>
      e ∈ G.edgeSet ∧ ¬ RobberCaughtNonBlocking r cops e ∧
      ∀ (p : Fin k) (c : V),
        ∃ (e' : Sym2 V) (T : Finset (V × V)),
          ValidNonBlockingMove G r (Function.update cops p none) e e' T ∧
          RobberWins G r m (Function.update cops p (some c)) e'

/-- Zero-round characterization of `RobberWins`. -/
theorem robberWins_zero {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    {cops : Fin k → Option V} {e : Sym2 V} :
    RobberWins G r 0 cops e ↔ e ∈ G.edgeSet ∧ ¬ RobberCaughtNonBlocking r cops e := by
  rw [RobberWins]

/-- Successor-round characterization of `RobberWins`. -/
theorem robberWins_succ {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop}
    {m : ℕ} {cops : Fin k → Option V} {e : Sym2 V} :
    RobberWins G r (m + 1) cops e ↔
      e ∈ G.edgeSet ∧ ¬ RobberCaughtNonBlocking r cops e ∧
      ∀ (p : Fin k) (c : V),
        ∃ (e' : Sym2 V) (T : Finset (V × V)),
          ValidNonBlockingMove G r (Function.update cops p none) e e' T ∧
          RobberWins G r m (Function.update cops p (some c)) e' := by
  rw [RobberWins]

/-- **Lemma `lem:lowerbound-compressed-cops-and-robbers`** (`arXiv:2407.17947`, Section 5;
Grohe–Lichter–Neuen–Schweitzer FOCS 2023):
if the robber survives `m` rounds of the compressed `k`-Cops and Robber game from `e`, then
Duplicator wins `m` rounds of the `k`-pebble game on `precompCFI(G, f, r)` and
`precompCFI(G, g, r)`. -/
theorem lowerbound_compressed_cops_and_robbers {k m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} (hr : IsCompression G r) {f g : Sym2 V → Bool} {e : Sym2 V}
    (htw : TwistsOnlyEdge G f g e)
    (hrob : RobberWins G r m (fun _ : Fin k ↦ none) e) :
    PrecompDuplicatorPebbleWins G f g r m (PebblePos.empty (k := k)) := by
  have hbase : ∀ (P : PebblePos k (CFIVertex G) (CFIVertex G)) (g' : Sym2 V → Bool) (e' : Sym2 V)
      (φ : ColoredGraph.Iso (cfiGraph G g) (cfiGraph G g')),
      (∀ x y, cfiEquiv r (φ.toEquiv x) (φ.toEquiv y) ↔ cfiEquiv r x y) →
      (∀ i x y, P i = some (x, y) → φ.toEquiv y = x) →
      TwistsOnlyEdge G f g' e' →
      ¬ RobberCaughtNonBlocking r (fun i ↦ (P i).map fun xy ↦ xy.1.origin) e' →
      IsPrecompPartialIso G f g r P := by
    intro P g' e' φ hφeq hφP htw' hnotcaught
    rw [isPrecompPartialIso_iff]
    refine ⟨isPartialIso_iff.2 ⟨?_, ?_⟩, ?_⟩
    · intro i x y hi
      have := φ.map_color' y
      rw [hφP i x y hi] at this
      simpa [cfiGraph_color] using this
    · intro i j x₁ y₁ x₂ y₂ hi hj
      have h1 := hφP i x₁ y₁ hi
      have h2 := hφP j x₂ y₂ hj
      refine ⟨⟨fun hx ↦ φ.toEquiv.injective (h1.trans (hx.trans h2.symm)),
               fun hy ↦ h1.symm.trans ((congrArg φ.toEquiv hy).trans h2)⟩, ?_⟩
      rw [← φ.map_adj_iff', h1, h2]
      by_cases hadj : G.Adj x₁.origin x₂.origin
      · have hne : s(x₁.origin, x₂.origin) ≠ e' := by
          intro heq
          apply hnotcaught
          intro u hu
          rw [← heq, Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact ⟨i, x₁.origin, by simp [hi], hr.equiv.refl _⟩
          · exact ⟨j, x₂.origin, by simp [hj], hr.equiv.refl _⟩
        have hfg : f s(x₁.origin, x₂.origin) = g' s(x₁.origin, x₂.origin) := by
          by_contra hne'
          exact hne ((htw'.2 x₁.origin x₂.origin hadj).1 hne')
        simp [cfiGraph_adj_iff, hadj, hfg]
      · simp [cfiGraph_adj_iff, hadj]
    · intro i j x₁ y₁ x₂ y₂ hi hj
      rw [← hφeq y₁ y₂, hφP i x₁ y₁ hi, hφP j x₂ y₂ hj]
  have hmain : ∀ (s : ℕ) (P : PebblePos k (CFIVertex G) (CFIVertex G)) (g' : Sym2 V → Bool)
      (e' : Sym2 V) (φ : ColoredGraph.Iso (cfiGraph G g) (cfiGraph G g')),
      (∀ x y, cfiEquiv r (φ.toEquiv x) (φ.toEquiv y) ↔ cfiEquiv r x y) →
      (∀ i x y, P i = some (x, y) → φ.toEquiv y = x) →
      TwistsOnlyEdge G f g' e' →
      RobberWins G r s (fun i ↦ (P i).map fun xy ↦ xy.1.origin) e' →
      PrecompDuplicatorPebbleWins G f g r s P := by
    intro s
    induction s with
    | zero =>
      intro P g' e' φ hφeq hφP htw' hrob'
      rw [precompDuplicatorPebbleWins_zero]
      exact hbase P g' e' φ hφeq hφP htw' hrob'.2
    | succ s ih =>
      intro P g' e' φ hφeq hφP htw' hrob'
      rw [precompDuplicatorPebbleWins_succ]
      refine ⟨hbase P g' e' φ hφeq hφP htw' hrob'.2.1, fun p x ↦ ?_, fun p y ↦ ?_⟩
      · obtain ⟨e'', T, hmov, hrob''⟩ := hrob'.2.2 p x.origin
        let g'' := twistEdgeFun T g'
        let ψ := twistingIso hmov.2.1.isTwisting g'
        let φ' := φ.trans ψ
        let y := φ'.toEquiv.symm x
        have hφ'eq : ∀ a b, cfiEquiv r (φ'.toEquiv a) (φ'.toEquiv b) ↔ cfiEquiv r a b :=
          fun a b ↦ by
            simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
            exact (twistingIso_preserves_cfiEquiv hmov.2.1 g' _ _).trans (hφeq a b)
        have htw'' : TwistsOnlyEdge G f g'' e'' :=
          twistsOnlyEdge_twist_gen htw' hmov.1 hmov.2.2.1
        refine ⟨y, ih (P.place p x y) g'' e'' φ' hφ'eq ?_ htw'' ?_⟩
        · intro i a b hi
          by_cases hip : i = p
          · subst hip
            simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            simp [y]
          · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hi
            have hfix : FixesVertex T a.origin :=
              hmov.2.2.2 i a.origin (by simp [Function.update_of_ne hip, hi]) a.origin
                (hr.equiv.refl _)
            simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
            rw [hφP i a b hi]
            exact (twistingIso_apply_eq_self_iff hmov.2.1.isTwisting g' a).2 hfix
        · convert hrob'' using 1
          ext i
          by_cases hip : i = p
          · subst hip; simp [PebblePos.place_apply]
          · simp [PebblePos.place_apply, Function.update_of_ne hip]
      · let c := (φ.toEquiv y).origin
        obtain ⟨e'', T, hmov, hrob''⟩ := hrob'.2.2 p c
        let g'' := twistEdgeFun T g'
        let ψ := twistingIso hmov.2.1.isTwisting g'
        let φ' := φ.trans ψ
        let x := φ'.toEquiv y
        have hxo : x.origin = c := by
          simp only [x, φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply, ψ,
            twistingIso_origin, c]
        have hφ'eq : ∀ a b, cfiEquiv r (φ'.toEquiv a) (φ'.toEquiv b) ↔ cfiEquiv r a b :=
          fun a b ↦ by
            simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
            exact (twistingIso_preserves_cfiEquiv hmov.2.1 g' _ _).trans (hφeq a b)
        have htw'' : TwistsOnlyEdge G f g'' e'' :=
          twistsOnlyEdge_twist_gen htw' hmov.1 hmov.2.2.1
        refine ⟨x, ih (P.place p x y) g'' e'' φ' hφ'eq ?_ htw'' ?_⟩
        · intro i a b hi
          by_cases hip : i = p
          · subst hip
            simp only [PebblePos.place_apply, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            rfl
          · simp only [PebblePos.place_apply, Function.update_of_ne hip] at hi
            have hfix : FixesVertex T a.origin :=
              hmov.2.2.2 i a.origin (by simp [Function.update_of_ne hip, hi]) a.origin
                (hr.equiv.refl _)
            simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
            rw [hφP i a b hi]
            exact (twistingIso_apply_eq_self_iff hmov.2.1.isTwisting g' a).2 hfix
        · convert hrob'' using 1
          ext i
          by_cases hip : i = p
          · subst hip; simp [PebblePos.place_apply, hxo]
          · simp [PebblePos.place_apply, Function.update_of_ne hip]
  exact hmain m PebblePos.empty g e (ColoredGraph.Iso.refl _)
    (fun _ _ ↦ by simp [ColoredGraph.Iso.refl_toEquiv])
    (fun _ _ _ h ↦ by simp [PebblePos.empty_apply] at h) htw
    (by convert hrob using 1; ext i; simp [PebblePos.empty_apply])

/-! ### Roadblocks and the Compressed and Blocking `k`-Cops and Robber Game -/

/-- A piece placed in a slot of the compressed and blocking `k`-Cops and Robber game:
either a cop on class `u/r`, or a nonempty even-cardinality roadblock `N ⊆ [deg u]` on `u/r`. -/
inductive CRPiece (V : Type*) : Type _
  /-- A cop occupying the `r`-class of `u`. -/
  | cop (u : V) : CRPiece V
  /-- A roadblock `N` on the `r`-class of `u` (always nonempty of even cardinality on board). -/
  | roadblock (u : V) (N : Finset ℕ) : CRPiece V

/-- Position of `k` pieces (cops and roadblocks) in the compressed and blocking Cops-and-Robber
game. -/
abbrev CRBlockingPos (k : ℕ) (V : Type*) := Fin k → Option (CRPiece V)

/-- Every roadblock currently on the board is a valid nonempty even subset of `range (deg u)`. -/
def ValidBoard (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (B : CRBlockingPos k V) : Prop :=
  ∀ i u N, B i = some (.roadblock u N) →
    N.Nonempty ∧ N ⊆ Finset.range (G.degree u) ∧ Even N.card

omit [LinearOrder V] in
/-- Characterization of `ValidBoard`. -/
theorem validBoard_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {B : CRBlockingPos k V} :
    ValidBoard G B ↔
      ∀ i u N, B i = some (.roadblock u N) →
        N.Nonempty ∧ N ⊆ Finset.range (G.degree u) ∧ Even N.card :=
  Iff.rfl

/-- The robber is caught if both endpoints of `e` lie in cop-occupied `r`-classes. -/
def RobberCaughtBlocking {k : ℕ} (r : V → V → Prop) (B : CRBlockingPos k V) (e : Sym2 V) : Prop :=
  ∀ u ∈ e, ∃ i c, B i = some (.cop c) ∧ r u c

omit [Fintype V] [LinearOrder V] in
/-- Characterization of `RobberCaughtBlocking`. -/
theorem robberCaughtBlocking_iff {k : ℕ} {r : V → V → Prop}
    {B : CRBlockingPos k V} {e : Sym2 V} :
    RobberCaughtBlocking r B e ↔ ∀ u ∈ e, ∃ i c, B i = some (.cop c) ∧ r u c :=
  Iff.rfl

/-- A twisting `T` avoids all cops and roadblocks on board `B` and moves the robber from `e₁`
to `e₂`. -/
def ValidBlockingMove (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → Prop) {k : ℕ}
    (B : CRBlockingPos k V) (e₁ e₂ : Sym2 V) (T : Finset (V × V)) : Prop :=
  e₂ ∈ G.edgeSet ∧
  IsCompressibleTwisting G r T ∧
  (∀ u v : V, G.Adj u v →
    (TwistsEdge T u v ↔ (e₁ ≠ e₂ ∧ (s(u, v) = e₁ ∨ s(u, v) = e₂)))) ∧
  (∀ i c, B i = some (.cop c) → ∀ u, r u c → FixesVertex T u) ∧
  (∀ i c N, B i = some (.roadblock c N) → twistingLocalSet G T c ≠ N)

/-- Characterization of `ValidBlockingMove`. -/
theorem validBlockingMove_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop} {k : ℕ}
    {B : CRBlockingPos k V} {e₁ e₂ : Sym2 V} {T : Finset (V × V)} :
    ValidBlockingMove G r B e₁ e₂ T ↔
      e₂ ∈ G.edgeSet ∧
      IsCompressibleTwisting G r T ∧
      (∀ u v : V, G.Adj u v →
        (TwistsEdge T u v ↔ (e₁ ≠ e₂ ∧ (s(u, v) = e₁ ∨ s(u, v) = e₂)))) ∧
      (∀ i c, B i = some (.cop c) → ∀ u, r u c → FixesVertex T u) ∧
      (∀ i c N, B i = some (.roadblock c N) → twistingLocalSet G T c ≠ N) :=
  Iff.rfl

/-- Update all existing roadblocks on board `B` by applying twisting `T`: each roadblock `N` on
class `c` becomes `T(N) = symmDiff N (twistingLocalSet G T c)`. -/
def updateRoadblocks (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (T : Finset (V × V)) (B : CRBlockingPos k V) : CRBlockingPos k V :=
  fun i ↦
    match B i with
    | none => none
    | some (.cop c) => some (.cop c)
    | some (.roadblock c N) => some (.roadblock c (symmDiff N (twistingLocalSet G T c)))

/-- Evaluation of `updateRoadblocks` at slot `i`. -/
theorem updateRoadblocks_apply {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (T : Finset (V × V)) (B : CRBlockingPos k V) (i : Fin k) :
    updateRoadblocks G T B i =
      match B i with
      | none => none
      | some (.cop c) => some (.cop c)
      | some (.roadblock c N) => some (.roadblock c (symmDiff N (twistingLocalSet G T c))) := by
  unfold updateRoadblocks; rfl

/-- Updating roadblocks under a `ValidBlockingMove` preserves `ValidBoard` (all placed roadblocks
remain nonempty even subsets of `range (deg c)`). -/
theorem validBoard_updateRoadblocks {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} {k : ℕ} {B : CRBlockingPos k V} {e₁ e₂ : Sym2 V} {T : Finset (V × V)}
    (hB : ValidBoard G B) (hmov : ValidBlockingMove G r B e₁ e₂ T) :
    ValidBoard G (updateRoadblocks G T B) := by
  intro i c N' hi
  dsimp only [updateRoadblocks] at hi
  cases hBi : B i with
  | none => simp [hBi] at hi
  | some pc =>
    cases pc with
    | cop _ => simp [hBi] at hi
    | roadblock c₀ N =>
      simp only [hBi, Option.some.injEq, CRPiece.roadblock.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      obtain ⟨_, hsub, hev⟩ := hB i c₀ N hBi
      have hne : twistingLocalSet G T c₀ ≠ N := hmov.2.2.2.2 i c₀ N hBi
      refine ⟨?_, symmDiff_subset_of_subset hsub (twistingLocalSet_subset_range G T c₀),
        even_card_symmDiff hev (even_card_twistingLocalSet hmov.2.1.isTwisting c₀)⟩
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (symmDiff_eq_bot.1 hemp).symm

/-- Cops Player winning predicate in the `m`-round compressed and blocking `k`-Cops and Robber
game (`arXiv:2407.17947`, Section 5 & Appendix C).
In a blocking move on `(p, c, N)` (where `N ⊆ range (deg c)` has even cardinality, including
`N = ∅` as needed at Appendix C L2752–2773), if `T` uses `N` (i.e. `twistingLocalSet G T c = N`)
a cop is placed on `c` and the round counter decrements; otherwise the nonempty roadblock
`symmDiff N (twistingLocalSet G T c)` is placed on `c` and the round counter does not decrement. -/
inductive CopsBlockingWins {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → Prop) :
    ℕ → CRBlockingPos k V → Sym2 V → Prop
  /-- Cops win immediately if the robber is caught (or off an edge). -/
  | caught {m : ℕ} {B : CRBlockingPos k V} {e : Sym2 V}
      (h : e ∉ G.edgeSet ∨ RobberCaughtBlocking r B e) :
      CopsBlockingWins G r m B e
  /-- Cop move: pick up slot `p`, announce cop class `c`; Cops win for every valid robber move. -/
  | copMove {m : ℕ} {B : CRBlockingPos k V} {e : Sym2 V} (p : Fin k) (c : V)
      (h : ∀ e' T, ValidBlockingMove G r (Function.update B p none) e e' T →
        CopsBlockingWins G r m
          (Function.update (updateRoadblocks G T (Function.update B p none)) p (some (.cop c))) e')
            :
      CopsBlockingWins G r (m + 1) B e
  /-- Blocking move: pick up slot `p`, announce class `c` and even subset `N ⊆ range (deg c)`. -/
  | blockMove {m : ℕ} {B : CRBlockingPos k V} {e : Sym2 V} (p : Fin k) (c : V)
      (N : Finset ℕ) (hNsub : N ⊆ Finset.range (G.degree c)) (hNev : Even N.card)
      (huse : ∀ e' T, ValidBlockingMove G r (Function.update B p none) e e' T →
        twistingLocalSet G T c = N →
        CopsBlockingWins G r m
          (Function.update (updateRoadblocks G T (Function.update B p none)) p (some (.cop c))) e')
      (havoid : ∀ e' T, ValidBlockingMove G r (Function.update B p none) e e' T →
        twistingLocalSet G T c ≠ N →
        CopsBlockingWins G r (m + 1)
          (Function.update (updateRoadblocks G T (Function.update B p none)) p
            (some (.roadblock c (symmDiff N (twistingLocalSet G T c))))) e') :
      CopsBlockingWins G r (m + 1) B e

/-- Robber has a winning strategy for `m` rounds in the compressed and blocking `k`-Cops and
Robber game from position `(B, e)`. -/
def RobberBlockingWins {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → V → Prop)
    (m : ℕ) (B : CRBlockingPos k V) (e : Sym2 V) : Prop :=
  ¬ CopsBlockingWins G r m B e

/-- Invariant principle for proving `RobberBlockingWins`:
a family `I m B e` of uncaught valid-board positions closed under cop moves (dropping `m + 1` to
`m`) and blocking moves (finding `(e', T)` that either uses `N` and drops to `m`, or avoids `N`
and stays at `m + 1`) proves `RobberBlockingWins`. -/
theorem robberBlockingWins_of_invariant {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} (I : ℕ → CRBlockingPos k V → Sym2 V → Prop)
    (huncaught : ∀ m B e, I m B e → e ∈ G.edgeSet ∧ ¬ RobberCaughtBlocking r B e)
    (hcop : ∀ m B e, I (m + 1) B e → ∀ p c, ∃ e' T,
      ValidBlockingMove G r (Function.update B p none) e e' T ∧
      I m (Function.update (updateRoadblocks G T (Function.update B p none)) p (some (.cop c))) e')
    (hblk : ∀ m B e, I (m + 1) B e → ∀ p c N,
      N ⊆ Finset.range (G.degree c) → Even N.card →
      ∃ e' T, ValidBlockingMove G r (Function.update B p none) e e' T ∧
        ((twistingLocalSet G T c = N ∧
          I m (Function.update (updateRoadblocks G T (Function.update B p none)) p
            (some (.cop c))) e') ∨
         (twistingLocalSet G T c ≠ N ∧
          I (m + 1) (Function.update (updateRoadblocks G T (Function.update B p none)) p
            (some (.roadblock c (symmDiff N (twistingLocalSet G T c))))) e')))
    {m : ℕ} {B : CRBlockingPos k V} {e : Sym2 V} (hI : I m B e) :
    RobberBlockingWins G r m B e := by
  intro hC
  induction hC with
  | caught hc =>
    have hu := huncaught _ _ _ hI
    exact hc.elim (fun h ↦ h hu.1) (fun h ↦ hu.2 h)
  | copMove p c _ ih =>
    obtain ⟨e', T, hmov, hI'⟩ := hcop _ _ _ hI p c
    exact ih e' T hmov hI'
  | blockMove p c N hNsub hNev _ _ ihUse ihAvoid =>
    obtain ⟨e', T, hmov, hbr⟩ := hblk _ _ _ hI p c N hNsub hNev
    rcases hbr with ⟨huse, hI'⟩ | ⟨hav, hI'⟩
    · exact ihUse e' T hmov huse hI'
    · exact ihAvoid e' T hmov hav hI'

/-- Removing a piece from a board preserves `RobberBlockingWins`. -/
theorem RobberBlockingWins.remove {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} {m : ℕ} {B : CRBlockingPos k V} {e : Sym2 V}
    (h : RobberBlockingWins G r m B e) (p : Fin k) :
    RobberBlockingWins G r m (Function.update B p none) e := by
  have hmono : ∀ {s : ℕ} {B₁ B₂ : CRBlockingPos k V} {e : Sym2 V},
      CopsBlockingWins G r s B₁ e →
      (∀ i x, B₁ i = some x → B₂ i = some x) →
      CopsBlockingWins G r s B₂ e := by
    intro s B₁ B₂ e hC
    induction hC generalizing B₂ with
    | caught hc =>
      intro hsub
      refine .caught (hc.imp_right fun hcatch u hu ↦ ?_)
      obtain ⟨i, c, hi, hr'⟩ := hcatch u hu
      exact ⟨i, c, hsub i _ hi, hr'⟩
    | @copMove _ B₁' _ p' c _ ih =>
      intro hsub
      refine .copMove p' c fun e' T hmov ↦ ih e' T ?_ ?_
      · refine ⟨hmov.1, hmov.2.1, hmov.2.2.1, ?_, ?_⟩
        · intro i c' hi
          by_cases hip : i = p'
          · simp [hip] at hi
          · simp only [Function.update_of_ne hip] at hi
            exact hmov.2.2.2.1 i c' (by simp [Function.update_of_ne hip, hsub i _ hi])
        · intro i c' N hi
          by_cases hip : i = p'
          · simp [hip] at hi
          · simp only [Function.update_of_ne hip] at hi
            exact hmov.2.2.2.2 i c' N (by simp [Function.update_of_ne hip, hsub i _ hi])
      · intro i x hi
        by_cases hip : i = p'
        · subst hip; simpa using hi
        · simp only [Function.update_of_ne hip, updateRoadblocks] at hi ⊢
          cases h1 : B₁' i with
          | none => simp [h1] at hi
          | some pc =>
            rw [hsub i pc h1]
            simpa [h1] using hi
    | @blockMove _ B₁' _ p' c N hNsub hNev _ _ ihUse ihAvoid =>
      intro hsub
      refine .blockMove p' c N hNsub hNev (fun e' T hmov huse ↦ ?_) (fun e' T hmov hav ↦ ?_)
      · refine ihUse e' T ?_ huse ?_
        · refine ⟨hmov.1, hmov.2.1, hmov.2.2.1, ?_, ?_⟩
          · intro i c' hi
            by_cases hip : i = p'
            · simp [hip] at hi
            · simp only [Function.update_of_ne hip] at hi
              exact hmov.2.2.2.1 i c' (by simp [Function.update_of_ne hip, hsub i _ hi])
          · intro i c' N' hi
            by_cases hip : i = p'
            · simp [hip] at hi
            · simp only [Function.update_of_ne hip] at hi
              exact hmov.2.2.2.2 i c' N' (by simp [Function.update_of_ne hip, hsub i _ hi])
        · intro i x hi
          by_cases hip : i = p'
          · subst hip; simpa using hi
          · simp only [Function.update_of_ne hip, updateRoadblocks] at hi ⊢
            cases h1 : B₁' i with
            | none => simp [h1] at hi
            | some pc => rw [hsub i pc h1]; simpa [h1] using hi
      · refine ihAvoid e' T ?_ hav ?_
        · refine ⟨hmov.1, hmov.2.1, hmov.2.2.1, ?_, ?_⟩
          · intro i c' hi
            by_cases hip : i = p'
            · simp [hip] at hi
            · simp only [Function.update_of_ne hip] at hi
              exact hmov.2.2.2.1 i c' (by simp [Function.update_of_ne hip, hsub i _ hi])
          · intro i c' N' hi
            by_cases hip : i = p'
            · simp [hip] at hi
            · simp only [Function.update_of_ne hip] at hi
              exact hmov.2.2.2.2 i c' N' (by simp [Function.update_of_ne hip, hsub i _ hi])
        · intro i x hi
          by_cases hip : i = p'
          · subst hip; simpa using hi
          · simp only [Function.update_of_ne hip, updateRoadblocks] at hi ⊢
            cases h1 : B₁' i with
            | none => simp [h1] at hi
            | some pc => rw [hsub i pc h1]; simpa [h1] using hi
  intro hC
  exact h (hmono hC fun i x hi ↦ by
    by_cases hip : i = p
    · simp [hip] at hi
    · simpa [Function.update_of_ne hip] using hi)

/-- Extract a robber move in response to a cop move from `RobberBlockingWins`. -/
theorem RobberBlockingWins.copMove {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} {m : ℕ} {B : CRBlockingPos k V} {e : Sym2 V}
    (h : RobberBlockingWins G r (m + 1) B e) (p : Fin k) (c : V) :
    ∃ e' T, ValidBlockingMove G r (Function.update B p none) e e' T ∧
      RobberBlockingWins G r m
        (Function.update (updateRoadblocks G T (Function.update B p none)) p (some (.cop c)))
        e' := by
  by_contra hno
  push Not at hno
  simp only [RobberBlockingWins, not_not] at hno
  exact h (.copMove p c hno)

/-- Extract a robber move in response to a blocking move from `RobberBlockingWins`. -/
theorem RobberBlockingWins.blockMove {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} {m : ℕ} {B : CRBlockingPos k V} {e : Sym2 V}
    (h : RobberBlockingWins G r (m + 1) B e) (p : Fin k) (c : V)
    (N : Finset ℕ) (hNsub : N ⊆ Finset.range (G.degree c)) (hNev : Even N.card) :
    ∃ e' T, ValidBlockingMove G r (Function.update B p none) e e' T ∧
      ((twistingLocalSet G T c = N ∧
        RobberBlockingWins G r m
          (Function.update (updateRoadblocks G T (Function.update B p none)) p
            (some (.cop c))) e') ∨
       (twistingLocalSet G T c ≠ N ∧
        RobberBlockingWins G r (m + 1)
          (Function.update (updateRoadblocks G T (Function.update B p none)) p
            (some (.roadblock c (symmDiff N (twistingLocalSet G T c))))) e')) := by
  by_contra hno
  push Not at hno
  refine h (.blockMove p c N hNsub hNev (fun e' T hmov huse ↦ ?_) (fun e' T hmov hav ↦ ?_))
  · have h1 := hno e' T hmov
    by_contra hwin
    exact h1.1 huse hwin
  · have h1 := hno e' T hmov
    by_contra hwin
    exact h1.2 hav hwin

/-- Board corresponding to a precompressed blocking pebble position `P` under isomorphism `φ`. -/
private def boardOfPos {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {g g' : Sym2 V → Bool} (φ : ColoredGraph.Iso (cfiGraph G g) (cfiGraph G g'))
    (P : BlockingPos k (CFIVertex G) (CFIVertex G)) : CRBlockingPos k V :=
  fun i ↦
    match P i with
    | none => none
    | some (x, _, .regular) => some (.cop x.origin)
    | some (x, y, .blocking) =>
        if x.origin = (φ.toEquiv y).origin then
          some (.roadblock x.origin (symmDiff x.vec (φ.toEquiv y).vec))
        else none

/-- **Lemma `lem:robber-to-duplictor-blocking`** (`arXiv:2407.17947`, Section 5 & Appendix C):
if `f, g` only twist a single edge `e` and the robber has an `m`-round strategy in the compressed
and blocking `k`-Cops and Robber game from `e`, then `precompCFI(G, f, r) ≃_B^{k, m}
precompCFI(G, g, r)`. -/
theorem robber_to_duplicator_blocking {k m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : V → V → Prop} (hr : IsCompression G r) {f g : Sym2 V → Bool} {e : Sym2 V}
    (htw : TwistsOnlyEdge G f g e)
    (hrob : RobberBlockingWins G r m (fun _ : Fin k ↦ none) e) :
    PrecompBlockingEquiv k m G f g r := by
  let I : ℕ → BlockingPos k (CFIVertex G) (CFIVertex G) → Prop := fun s P ↦
    ∃ (g' : Sym2 V → Bool) (e' : Sym2 V)
      (φ : ColoredGraph.Iso (cfiGraph G g) (cfiGraph G g')),
      (∀ x y, cfiEquiv r (φ.toEquiv x) (φ.toEquiv y) ↔ cfiEquiv r x y) ∧
      (∀ i x y, P i = some (x, y, .regular) → φ.toEquiv y = x) ∧
      (∀ i x y, P i = some (x, y, .blocking) → φ.toEquiv y ≠ x) ∧
      TwistsOnlyEdge G f g' e' ∧
      RobberBlockingWins G r s (boardOfPos φ P) e'
  have hboard_step : ∀ {P : BlockingPos k (CFIVertex G) (CFIVertex G)} {p : Fin k}
      {g' : Sym2 V → Bool} {φ : ColoredGraph.Iso (cfiGraph G g) (cfiGraph G g')}
      {T : Finset (V × V)} (hT : IsTwisting G T) {i : Fin k} (hip : i ≠ p),
      ∀ (a b : CFIVertex G) (mk : PebbleMark),
        P i = some (a, b, mk) →
        boardOfPos (φ.trans (twistingIso hT g')) P i =
          updateRoadblocks G T (Function.update (boardOfPos φ P) p none) i := by
    intro P p g' φ T hT i hip a b mk hPi
    simp only [updateRoadblocks, Function.update_of_ne hip, boardOfPos, hPi,
      ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply, twistingIso_origin, twistingIso_vec]
    cases mk with
    | regular => rfl
    | blocking =>
      dsimp only
      split_ifs with horig
      · simp [← horig, symmDiff_assoc]
      · rfl
  rw [precompBlockingEquiv_iff]
  refine precompDuplicatorBlockingWins_of_invariant I ?_ ?_ ?_ ?_ ?_
  · rintro s P ⟨g', e', φ, hφeq, hreg, hblk, htw', hrob'⟩
    have hnotcaught : ¬ RobberCaughtBlocking r (boardOfPos φ P) e' :=
      fun hc ↦ hrob' (.caught (Or.inr hc))
    rw [isPrecompPartialIsoWithBlocking_iff, isPrecompPartialIso_iff]
    refine ⟨⟨isPartialIso_iff.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i x y hi
      rw [BlockingPos.regularPart_eq_some_iff] at hi
      have := φ.map_color' y
      rw [hreg i x y hi] at this
      simpa [cfiGraph_color] using this
    · intro i j x₁ y₁ x₂ y₂ hi hj
      rw [BlockingPos.regularPart_eq_some_iff] at hi hj
      have h1 := hreg i x₁ y₁ hi
      have h2 := hreg j x₂ y₂ hj
      refine ⟨⟨fun hx ↦ φ.toEquiv.injective (h1.trans (hx.trans h2.symm)),
               fun hy ↦ h1.symm.trans ((congrArg φ.toEquiv hy).trans h2)⟩, ?_⟩
      rw [← φ.map_adj_iff', h1, h2]
      by_cases hadj : G.Adj x₁.origin x₂.origin
      · have hne : s(x₁.origin, x₂.origin) ≠ e' := by
          intro heq
          apply hnotcaught
          intro u hu
          rw [← heq, Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact ⟨i, x₁.origin, by simp [boardOfPos, hi], hr.equiv.refl _⟩
          · exact ⟨j, x₂.origin, by simp [boardOfPos, hj], hr.equiv.refl _⟩
        have hfg : f s(x₁.origin, x₂.origin) = g' s(x₁.origin, x₂.origin) := by
          by_contra hne'
          exact hne ((htw'.2 x₁.origin x₂.origin hadj).1 hne')
        simp [cfiGraph_adj_iff, hadj, hfg]
      · simp [cfiGraph_adj_iff, hadj]
    · intro i j x₁ y₁ x₂ y₂ hi hj
      rw [BlockingPos.regularPart_eq_some_iff] at hi hj
      rw [← hφeq y₁ y₂, hreg i x₁ y₁ hi, hreg j x₂ y₂ hj]
    · intro i j x y hi hj
      exact hblk j x y hj (hreg i x y hi)
  · -- Regular move in `G` (left graph)
    rintro s P ⟨g', e', φ, hφeq, hreg, hblk, htw', hrob'⟩ p u
    obtain ⟨e'', T, hmov, hrob''⟩ := hrob'.copMove p u.origin
    let g'' := twistEdgeFun T g'
    let ψ := twistingIso hmov.2.1.isTwisting g'
    let φ' := φ.trans ψ
    let v := φ'.toEquiv.symm u
    refine ⟨v, g'', e'', φ',
      fun a b ↦ by
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
        exact (twistingIso_preserves_cfiEquiv hmov.2.1 g' _ _).trans (hφeq a b),
      ?_, ?_, twistsOnlyEdge_twist_gen htw' hmov.1 hmov.2.2.1, ?_⟩
    · intro i a b hi
      by_cases hip : i = p
      · subst hip
        simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
          Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, _⟩ := hi
        simp [v]
      · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
        have hfix := hmov.2.2.2.1 i a.origin (by simp [Function.update_of_ne hip, boardOfPos, hi])
          a.origin (hr.equiv.refl _)
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
        rw [hreg i a b hi]
        exact (twistingIso_apply_eq_self_iff hmov.2.1.isTwisting g' a).2 hfix
    · intro i a b hi
      by_cases hip : i = p
      · subst hip; simp [BlockingPos.place_apply] at hi
      · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
        intro heq
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply] at heq
        have horig : a.origin = (φ.toEquiv b).origin := by
          have := congrArg CFIVertex.origin heq
          simpa [ψ, twistingIso_origin] using this.symm
        have havoid := hmov.2.2.2.2 i a.origin (symmDiff a.vec (φ.toEquiv b).vec)
          (by simp [Function.update_of_ne hip, boardOfPos, hi, horig])
        have hveq : symmDiff (φ.toEquiv b).vec (twistingLocalSet G T (φ.toEquiv b).origin) =
            a.vec := by
          have := congrArg CFIVertex.vec heq
          simpa [ψ, twistingIso_vec] using this
        rw [← horig] at hveq
        have hloc : twistingLocalSet G T a.origin = symmDiff a.vec (φ.toEquiv b).vec := by
          have := congrArg (fun s ↦ symmDiff (φ.toEquiv b).vec s) hveq
          rw [symmDiff_symmDiff_cancel_left, symmDiff_comm] at this
          exact this
        exact havoid hloc
    · convert hrob'' using 1
      funext i
      by_cases hip : i = p
      · subst hip; simp [boardOfPos, BlockingPos.place_apply]
      · cases hPi : P i with
        | none => simp [boardOfPos, BlockingPos.place_apply, updateRoadblocks,
            Function.update_of_ne hip, hPi]
        | some z =>
          rcases z with ⟨a, b, mk⟩
          rw [show boardOfPos φ' (P.place p u v .regular) i = boardOfPos φ' P i by
            simp [boardOfPos, BlockingPos.place_apply, Function.update_of_ne hip],
            Function.update_of_ne hip]
          exact hboard_step hmov.2.1.isTwisting hip a b mk hPi
  · -- Regular move in `H` (right graph)
    rintro s P ⟨g', e', φ, hφeq, hreg, hblk, htw', hrob'⟩ p v
    let c := (φ.toEquiv v).origin
    obtain ⟨e'', T, hmov, hrob''⟩ := hrob'.copMove p c
    let g'' := twistEdgeFun T g'
    let ψ := twistingIso hmov.2.1.isTwisting g'
    let φ' := φ.trans ψ
    let u := φ'.toEquiv v
    have huo : u.origin = c := by
      simp only [u, φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply, ψ,
        twistingIso_origin, c]
    refine ⟨u, g'', e'', φ',
      fun a b ↦ by
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
        exact (twistingIso_preserves_cfiEquiv hmov.2.1 g' _ _).trans (hφeq a b),
      ?_, ?_, twistsOnlyEdge_twist_gen htw' hmov.1 hmov.2.2.1, ?_⟩
    · intro i a b hi
      by_cases hip : i = p
      · subst hip
        simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
          Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, _⟩ := hi
        rfl
      · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
        have hfix := hmov.2.2.2.1 i a.origin (by simp [Function.update_of_ne hip, boardOfPos, hi])
          a.origin (hr.equiv.refl _)
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
        rw [hreg i a b hi]
        exact (twistingIso_apply_eq_self_iff hmov.2.1.isTwisting g' a).2 hfix
    · intro i a b hi
      by_cases hip : i = p
      · subst hip; simp [BlockingPos.place_apply] at hi
      · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
        intro heq
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply] at heq
        have horig : a.origin = (φ.toEquiv b).origin := by
          have := congrArg CFIVertex.origin heq
          simpa [ψ, twistingIso_origin] using this.symm
        have havoid := hmov.2.2.2.2 i a.origin (symmDiff a.vec (φ.toEquiv b).vec)
          (by simp [Function.update_of_ne hip, boardOfPos, hi, horig])
        have hveq : symmDiff (φ.toEquiv b).vec (twistingLocalSet G T (φ.toEquiv b).origin) =
            a.vec := by
          have := congrArg CFIVertex.vec heq
          simpa [ψ, twistingIso_vec] using this
        rw [← horig] at hveq
        have hloc : twistingLocalSet G T a.origin = symmDiff a.vec (φ.toEquiv b).vec := by
          have := congrArg (fun s ↦ symmDiff (φ.toEquiv b).vec s) hveq
          rw [symmDiff_symmDiff_cancel_left, symmDiff_comm] at this
          exact this
        exact havoid hloc
    · convert hrob'' using 1
      funext i
      by_cases hip : i = p
      · subst hip; simp [boardOfPos, BlockingPos.place_apply, huo]
      · cases hPi : P i with
        | none => simp [boardOfPos, BlockingPos.place_apply, updateRoadblocks,
            Function.update_of_ne hip, hPi]
        | some z =>
          rcases z with ⟨a, b, mk⟩
          rw [show boardOfPos φ' (P.place p u v .regular) i = boardOfPos φ' P i by
            simp [boardOfPos, BlockingPos.place_apply, Function.update_of_ne hip],
            Function.update_of_ne hip]
          exact hboard_step hmov.2.1.isTwisting hip a b mk hPi
  · -- Blocking move `(p, u, v)`
    rintro s P ⟨g', e', φ, hφeq, hreg, hblk, htw', hrob'⟩ p u v
    by_cases horig : u.origin = (φ.toEquiv v).origin
    · -- Same origin `u.origin = (φ v).origin`: announce `N = symmDiff u.vec (φ v).vec`
      let N := symmDiff u.vec (φ.toEquiv v).vec
      have hNsub : N ⊆ Finset.range (G.degree u.origin) :=
        symmDiff_subset_of_subset u.subset_range (horig ▸ (φ.toEquiv v).subset_range)
      have hNev : Even N.card := even_card_symmDiff u.even_card (φ.toEquiv v).even_card
      obtain ⟨e'', T, hmov, hbr⟩ := hrob'.blockMove p u.origin N hNsub hNev
      let g'' := twistEdgeFun T g'
      let ψ := twistingIso hmov.2.1.isTwisting g'
      let φ' := φ.trans ψ
      have hφ'eq : ∀ a b, cfiEquiv r (φ'.toEquiv a) (φ'.toEquiv b) ↔ cfiEquiv r a b :=
        fun a b ↦ by
          simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
          exact (twistingIso_preserves_cfiEquiv hmov.2.1 g' _ _).trans (hφeq a b)
      have hreg_old : ∀ i a b, i ≠ p → P i = some (a, b, .regular) → φ'.toEquiv b = a := by
        intro i a b hip hi
        have hfix := hmov.2.2.2.1 i a.origin (by simp [Function.update_of_ne hip, boardOfPos, hi])
          a.origin (hr.equiv.refl _)
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply]
        rw [hreg i a b hi]
        exact (twistingIso_apply_eq_self_iff hmov.2.1.isTwisting g' a).2 hfix
      have hblk_old : ∀ i a b, i ≠ p → P i = some (a, b, .blocking) → φ'.toEquiv b ≠ a := by
        intro i a b hip hi heq
        simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply] at heq
        have ho : a.origin = (φ.toEquiv b).origin := by
          have := congrArg CFIVertex.origin heq
          simpa [ψ, twistingIso_origin] using this.symm
        have hav := hmov.2.2.2.2 i a.origin (symmDiff a.vec (φ.toEquiv b).vec)
          (by simp [Function.update_of_ne hip, boardOfPos, hi, ho])
        have hveq : symmDiff (φ.toEquiv b).vec (twistingLocalSet G T (φ.toEquiv b).origin) =
            a.vec := by
          have := congrArg CFIVertex.vec heq
          simpa [ψ, twistingIso_vec] using this
        rw [← ho] at hveq
        have hloc : twistingLocalSet G T a.origin = symmDiff a.vec (φ.toEquiv b).vec := by
          have := congrArg (fun s ↦ symmDiff (φ.toEquiv b).vec s) hveq
          rw [symmDiff_symmDiff_cancel_left, symmDiff_comm] at this
          exact this
        exact hav hloc
      rcases hbr with ⟨huse, hrob''⟩ | ⟨hav, hrob''⟩
      · -- `T` uses `N`: `φ'(v) = u`, so mark `(p, u, v)` as `.regular`!
        left
        refine ⟨g'', e'', φ', hφ'eq, ?_, ?_, twistsOnlyEdge_twist_gen htw' hmov.1 hmov.2.2.1, ?_⟩
        · intro i a b hi
          by_cases hip : i = p
          · subst hip
            simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, _⟩ := hi
            apply CFIVertex.ext
            · simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply, ψ,
                twistingIso_origin]
              exact horig.symm
            · simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply, ψ,
                twistingIso_vec]
              rw [← horig, huse]
              dsimp only [N]
              rw [symmDiff_comm u.vec (φ.toEquiv v).vec, symmDiff_symmDiff_cancel_left]
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact hreg_old i a b hip hi
        · intro i a b hi
          by_cases hip : i = p
          · subst hip; simp [BlockingPos.place_apply] at hi
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact hblk_old i a b hip hi
        · convert hrob'' using 1
          funext i
          by_cases hip : i = p
          · subst hip; simp [boardOfPos, BlockingPos.place_apply]
          · cases hPi : P i with
            | none => simp [boardOfPos, BlockingPos.place_apply, updateRoadblocks,
                Function.update_of_ne hip, hPi]
            | some z =>
              rcases z with ⟨a, b, mk⟩
              rw [show boardOfPos φ' (P.place p u v .regular) i = boardOfPos φ' P i by
                simp [boardOfPos, BlockingPos.place_apply, Function.update_of_ne hip],
                Function.update_of_ne hip]
              exact hboard_step hmov.2.1.isTwisting hip a b mk hPi
      · -- `T` avoids `N`: `φ'(v) ≠ u`, so mark `(p, u, v)` as `.blocking`!
        right
        refine ⟨g'', e'', φ', hφ'eq, ?_, ?_, twistsOnlyEdge_twist_gen htw' hmov.1 hmov.2.2.1, ?_⟩
        · intro i a b hi
          by_cases hip : i = p
          · subst hip; simp [BlockingPos.place_apply] at hi
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact hreg_old i a b hip hi
        · intro i a b hi
          by_cases hip : i = p
          · subst hip
            simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, _⟩ := hi
            intro heq
            simp only [φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply] at heq
            have hveq : symmDiff (φ.toEquiv v).vec (twistingLocalSet G T (φ.toEquiv v).origin) =
                u.vec := by
              have := congrArg CFIVertex.vec heq
              simpa [ψ, twistingIso_vec] using this
            rw [← horig] at hveq
            have hloc : twistingLocalSet G T u.origin = N := by
              have := congrArg (fun s ↦ symmDiff (φ.toEquiv v).vec s) hveq
              rw [symmDiff_symmDiff_cancel_left, symmDiff_comm] at this
              exact this
            exact hav hloc
          · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
            exact hblk_old i a b hip hi
        · convert hrob'' using 1
          funext i
          by_cases hip : i = p
          · subst hip
            simp only [boardOfPos, BlockingPos.place_apply, Function.update_self,
              φ', ColoredGraph.Iso.trans_toEquiv, Equiv.trans_apply, ψ,
              twistingIso_origin, twistingIso_vec]
            simp only [← horig, ↓reduceIte]
            congr 2
            dsimp only [N]
            rw [symmDiff_assoc]
          · cases hPi : P i with
            | none => simp [boardOfPos, BlockingPos.place_apply, updateRoadblocks,
                Function.update_of_ne hip, hPi]
            | some z =>
              rcases z with ⟨a, b, mk⟩
              rw [show boardOfPos φ' (P.place p u v .blocking) i = boardOfPos φ' P i by
                simp [boardOfPos, BlockingPos.place_apply, Function.update_of_ne hip],
                Function.update_of_ne hip]
              exact hboard_step hmov.2.1.isTwisting hip a b mk hPi
    · -- Different origins: mark `(p, u, v)` as `.blocking` immediately without moving the robber!
      right
      refine ⟨g', e', φ, hφeq, ?_, ?_, htw', ?_⟩
      · intro i a b hi
        by_cases hip : i = p
        · subst hip; simp [BlockingPos.place_apply] at hi
        · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
          exact hreg i a b hi
      · intro i a b hi
        by_cases hip : i = p
        · subst hip
          simp only [BlockingPos.place_apply, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, _⟩ := hi
          exact fun heq ↦ horig (congrArg CFIVertex.origin heq).symm
        · simp only [BlockingPos.place_apply, Function.update_of_ne hip] at hi
          exact hblk i a b hi
      · have hrem := hrob'.remove p
        convert hrem using 1
        ext i
        by_cases hip : i = p
        · subst hip; simp [boardOfPos, BlockingPos.place_apply, horig]
        · simp [boardOfPos, BlockingPos.place_apply, Function.update_of_ne hip]
  · refine ⟨g, e, ColoredGraph.Iso.refl _,
      fun _ _ ↦ by simp [ColoredGraph.Iso.refl_toEquiv],
      fun _ _ _ h ↦ by simp [BlockingPos.empty_apply] at h,
      fun _ _ _ h ↦ by simp [BlockingPos.empty_apply] at h, htw, ?_⟩
    convert hrob using 1
    ext i; simp [boardOfPos, BlockingPos.empty_apply]

/-- Combined lower-bound transfer (Lemmas `lem:robber-to-duplictor-blocking` and
`lem:precomp-comp-same-number-of-round` Part 3): for `k ≥ 3`, an `(m + 2)`-round robber strategy
in the compressed and blocking `k`-Cops and Robber game yields `compCFI(G, f, r) ≃_B^{k, m}
compCFI(G, g, r)`. -/
theorem blockingEquiv_compCFI_of_robberBlockingWins {k m : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → V → Prop} (hr : IsCompression G r)
    {f g : Sym2 V → Bool} {e : Sym2 V} (htw : TwistsOnlyEdge G f g e)
    (hrob : RobberBlockingWins G r (m + 2) (fun _ : Fin k ↦ none) e) :
    BlockingEquiv k m (compCFI G f hr) (compCFI G g hr) :=
  blockingEquiv_compCFI_of_precomp hk hr (robber_to_duplicator_blocking hr htw hrob)

end TwistingsAndCops

end Papers.arxiv_2407_17947
