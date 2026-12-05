module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import Papers.arxiv_2408_05783.ExactDoubleDomination

/-!
# Subdivision Graphs, Partial Subdivisions, and Subdivision Partitions

Formalization of the 1-subdivision graph $S(G)$, partial subdivision $S_M(H)$, chorded
subdivision $S_{M, C}(H)$, families $\Gamma$ and $\mathcal{G}$, subdivision partitions $\Omega$,
and order and size formulas, corresponding to `main.tex`, lines 125–133 and 199–207, of Ali
Behtoei and Rozhin Zarifian, *Exact double domination in subdivision, Mycielskian and middle
graphs* (arXiv:2408.05783v1).

## Main declarations

- **1-Subdivision graph $S(G)$** (`Papers.arxiv_2408_05783`): `subdivision`, `subdivisionIso`,
  `instDecidableRelSubdivisionAdj`, `isIndepSet_range_inl_subdivision`,
  `isIndepSet_range_inr_subdivision`, `isClique_range_inl_compl_subdivision`,
  `isClique_range_inr_compl_subdivision`, `neighborSet_subdivision_inl`,
  `neighborSet_subdivision_inr`, `ncard_neighborSet_subdivision_inr`,
  `ncard_neighborSet_subdivision_inl`, `isIsolated_subdivision_inl_iff`,
  `not_isIsolated_subdivision_inr`, `natCard_subdivision_verts`, `card_subdivision_verts`,
  `edgeSet_subdivision`, `ncard_edgeSet_subdivision`.
- **Partial subdivision $S_M(H)$, chorded subdivision, families $\Gamma$, $\mathcal{G}$, $\Omega$**:
  `partialSubdivision`, `chordedSubdivision`, `chordedSubdivision_bot`, `HasPerfectMatching`,
  `InSubdivisionFamily`, `inSubdivisionFamily_of_iso_partialSubdivision`,
  `IsSubdivisionPartition`, `HasSubdivisionPartition`,
  `natCard_eq_two_mul_ncard_edgeSet_of_isPerfectMatching`, `natCard_partialSubdivision_verts`,
  `two_mul_natCard_partialSubdivision_verts`, `three_dvd_natCard_partialSubdivision_verts`,
  `ncard_edgeSet_partialSubdivision`.

## Source correspondence

- $S(G)$ and order/size identities (`main.tex`, lines 125–133):
  `subdivision`, `subdivisionIso`, `natCard_subdivision_verts`, `ncard_edgeSet_subdivision`.
- $\Gamma$, $S_M(H)$, $\mathcal{G}$, and identities (`main.tex`, lines 199–207):
  `partialSubdivision`, `chordedSubdivision`, `HasPerfectMatching`, `InSubdivisionFamily`,
  `IsSubdivisionPartition`, `HasSubdivisionPartition`, `natCard_partialSubdivision_verts`,
  `two_mul_natCard_partialSubdivision_verts`, `ncard_edgeSet_partialSubdivision`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

/-! ### 1. 1-Subdivision Graph $S(G)$ and Adjacency API -/

section SubdivisionBasic

variable {V W : Type*}

/-- The **1-subdivision graph** $S(G)$ of `G` on `V`, with vertex type `V ⊕ G.edgeSet`, where
`Sum.inl v` is adjacent to `Sum.inr e` iff `v ∈ (e : Sym2 V)`. -/
def subdivision (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | Sum.inl _, Sum.inl _ => False | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V) | Sum.inr _, Sum.inr _ => False
  symm.symm a b h := by cases a <;> cases b <;> exact h
  loopless.irrefl a h := by cases a <;> exact h

lemma subdivision_def (G : SimpleGraph V) (a b : V ⊕ G.edgeSet) :
    (subdivision G).Adj a b = match a, b with
      | Sum.inl _, Sum.inl _ => False | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V) | Sum.inr _, Sum.inr _ => False := rfl

@[simp, grind =] lemma subdivision_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (subdivision G).Adj (Sum.inl u) (Sum.inl v) ↔ False := Iff.rfl
@[simp, grind =] lemma subdivision_adj_inl_inr (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (subdivision G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] lemma subdivision_adj_inr_inl (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    (subdivision G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] lemma subdivision_adj_inr_inr (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (subdivision G).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False := Iff.rfl

/-- Decidability of adjacency in `subdivision G` when vertex equality is decidable. -/
instance instDecidableRelSubdivisionAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (subdivision G).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl v, Sum.inr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | Sum.inr e, Sum.inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Lift a graph isomorphism `G ≃g H` to an isomorphism `subdivision G ≃g subdivision H`. -/
def subdivisionIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    subdivision G ≃g subdivision H where
  toEquiv := Equiv.sumCongr f.toEquiv f.mapEdgeSet
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

@[simp, grind =] lemma subdivisionIso_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : subdivisionIso f (Sum.inl v) = Sum.inl (f v) := rfl
@[simp, grind =] lemma subdivisionIso_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (e : G.edgeSet) : subdivisionIso f (Sum.inr e) = Sum.inr (f.mapEdgeSet e) := rfl

/-- The original vertices `Set.range Sum.inl` form an independent set in `subdivision G`. -/
theorem isIndepSet_range_inl_subdivision (G : SimpleGraph V) :
    (subdivision G).IsIndepSet (Set.range Sum.inl) := by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _ h; exact h

/-- The subdivision vertices `Set.range Sum.inr` form an independent set in `subdivision G`. -/
theorem isIndepSet_range_inr_subdivision (G : SimpleGraph V) :
    (subdivision G).IsIndepSet (Set.range Sum.inr) := by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _ h; exact h

/-- The original vertices `Set.range Sum.inl` form a clique in `(subdivision G)ᶜ`. -/
theorem isClique_range_inl_compl_subdivision (G : SimpleGraph V) :
    (subdivision G)ᶜ.IsClique (Set.range Sum.inl) := by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h; simp [h]

/-- The subdivision vertices `Set.range Sum.inr` form a clique in `(subdivision G)ᶜ`. -/
theorem isClique_range_inr_compl_subdivision (G : SimpleGraph V) :
    (subdivision G)ᶜ.IsClique (Set.range Sum.inr) := by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ h; simp [h]

/-- Open neighborhood of an original vertex `Sum.inl v` in `subdivision G`. -/
theorem neighborSet_subdivision_inl (G : SimpleGraph V) (v : V) :
    (subdivision G).neighborSet (Sum.inl v) = Sum.inr '' {e : G.edgeSet | v ∈ (e : Sym2 V)} := by
  ext x; cases x <;> simp [eq_comm]

/-- Open neighborhood of a subdivision vertex `Sum.inr e` in `subdivision G`. -/
theorem neighborSet_subdivision_inr (G : SimpleGraph V) (e : G.edgeSet) :
    (subdivision G).neighborSet (Sum.inr e) = Sum.inl '' ((e : Sym2 V) : Set V) := by
  ext x; cases x <;> simp [eq_comm]

/-- Every subdivision vertex `Sum.inr e` has degree `2` in `subdivision G`. -/
theorem ncard_neighborSet_subdivision_inr (G : SimpleGraph V) (e : G.edgeSet) :
    ((subdivision G).neighborSet (Sum.inr e)).ncard = 2 := by
  classical
  rw [neighborSet_subdivision_inr, Set.ncard_image_of_injective _ Sum.inl_injective,
    show ((e : Sym2 V) : Set V) = (e : Sym2 V).toFinset by ext; simp, Set.ncard_coe_finset]
  exact Sym2.card_toFinset_of_not_isDiag (e : Sym2 V) (G.not_isDiag_of_mem_edgeSet e.2)

/-- The degree of an original vertex `Sum.inl v` in `subdivision G` equals $\deg_G(v)$. -/
theorem ncard_neighborSet_subdivision_inl (G : SimpleGraph V) (v : V) :
    ((subdivision G).neighborSet (Sum.inl v)).ncard = (G.neighborSet v).ncard := by
  rw [neighborSet_subdivision_inl, Set.ncard_image_of_injective _ Sum.inr_injective]
  let f : G.neighborSet v → {e : G.edgeSet | v ∈ (e : Sym2 V)} :=
    fun w ↦ ⟨⟨s(v, w.1), w.2⟩, Sym2.mem_mk_left v w.1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun w₁ w₂ h ↦ Subtype.ext (Sym2.congr_right.mp (congrArg (fun x ↦ (x.1 : Sym2 V)) h)),
      fun ⟨e, hv⟩ ↦ ?_⟩
    have hspec : s(v, Sym2.Mem.other hv) = (e : Sym2 V) := Sym2.other_spec hv
    have hadj : G.Adj v (Sym2.Mem.other hv) := by rw [← G.mem_edgeSet, hspec]; exact e.2
    exact ⟨⟨Sym2.Mem.other hv, hadj⟩, Subtype.ext (Subtype.ext hspec)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

/-- An original vertex `Sum.inl v` is isolated in `subdivision G` iff `v` is isolated in `G`. -/
@[simp, grind =] theorem isIsolated_subdivision_inl_iff (G : SimpleGraph V) (v : V) :
    (subdivision G).IsIsolated (Sum.inl v) ↔ G.IsIsolated v := by
  rw [IsIsolated, G.isIsolated_iff_forall_edgeSet_notMem]
  refine ⟨fun h e he ↦ h (Sum.inr ⟨e, he⟩), fun h x ↦ ?_⟩
  cases x with | inl _ => simp | inr e => exact h e.1 e.2

/-- No subdivision vertex `Sum.inr e` is isolated in `subdivision G`. -/
@[simp] theorem not_isIsolated_subdivision_inr (G : SimpleGraph V) (e : G.edgeSet) :
    ¬ (subdivision G).IsIsolated (Sum.inr e) := by
  rcases e with ⟨⟨u, w⟩, _⟩; exact fun hiso ↦ hiso (Sum.inl u) (Sym2.mem_mk_left u w)

end SubdivisionBasic

/-! ### 2. Order, Edge-Set Decomposition, and Size Formulas for $S(G)$ -/

section SubdivisionCardinality

variable {V : Type*}

private lemma mem_incidencePairs_iff {s : Set (Sym2 V)} (a b : V ⊕ s) :
    s(a, b) ∈ {m : Sym2 (V ⊕ s) |
      ∃ (e : s) (v : V), v ∈ (e : Sym2 V) ∧ m = s(Sum.inl v, Sum.inr e)} ↔ match a, b with
        | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V) | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
        | _, _ => False := by
  rw [Set.mem_ofPred_eq]; cases a <;> cases b
  · simp
  · refine ⟨fun ⟨_, _, hv', heq⟩ ↦ ?_, fun hv ↦ ⟨_, _, hv, rfl⟩⟩
    rcases Sym2.eq_iff.mp heq.symm with ⟨hv, he⟩ | ⟨hbad, _⟩
    · cases hv; cases he; exact hv'
    · cases hbad
  · refine ⟨fun ⟨_, _, hv', heq⟩ ↦ ?_, fun hv ↦ ⟨_, _, hv, Sym2.eq_swap⟩⟩
    rcases Sym2.eq_iff.mp heq.symm with ⟨hbad, _⟩ | ⟨hv, he⟩
    · cases hbad
    · cases hv; cases he; exact hv'
  · simp

private lemma ncard_incidencePairs [Finite V] (s : Set (Sym2 V))
    (hs : ∀ e ∈ s, ¬ e.IsDiag) :
    ({m : Sym2 (V ⊕ s) |
      ∃ (e : s) (v : V), v ∈ (e : Sym2 V) ∧ m = s(Sum.inl v, Sum.inr e)}).ncard = 2 * s.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : (Σ e : s, {v : V // v ∈ (e : Sym2 V)}) → Sym2 (V ⊕ s) :=
    fun p ↦ s(Sum.inl p.2.1, Sum.inr p.1)
  have hf_inj : Function.Injective f := by
    rintro ⟨e₁, v₁, _⟩ ⟨e₂, v₂, _⟩ h
    rcases Sym2.eq_iff.mp h with ⟨hv, he⟩ | ⟨hbad, _⟩
    · cases hv; cases he; rfl
    · cases hbad
  have hrange : {m : Sym2 (V ⊕ s) |
      ∃ (e : s) (v : V), v ∈ (e : Sym2 V) ∧ m = s(Sum.inl v, Sum.inr e)} = Set.range f := by
    ext m; exact ⟨fun ⟨e, v, hv, hm⟩ ↦ ⟨⟨e, v, hv⟩, hm.symm⟩,
      fun ⟨⟨e, v, hv⟩, hm⟩ ↦ ⟨e, v, hv, hm.symm⟩⟩
  rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have htwo : ∀ e : s, Fintype.card {v : V // v ∈ (e : Sym2 V)} = 2 := fun e ↦ by
    have hcard : ({v : V | v ∈ (e : Sym2 V)} : Set V).ncard = 2 := by
      rw [show ({v : V | v ∈ (e : Sym2 V)} : Set V) = (e : Sym2 V).toFinset by ext; simp,
        Set.ncard_coe_finset]
      exact Sym2.card_toFinset_of_not_isDiag (e : Sym2 V) (hs e.1 e.2)
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq ({v : V | v ∈ (e : Sym2 V)} : Set V)).trans hcard
  simp only [htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Order formula for the subdivision graph: $|V(S(G))| = |V(G)| + |E(G)|$. -/
theorem natCard_subdivision_verts [Finite V] (G : SimpleGraph V) :
    Nat.card (V ⊕ G.edgeSet) = Nat.card V + G.edgeSet.ncard := by
  rw [Nat.card_sum, Nat.card_coe_set_eq]

/-- `Fintype.card` order formula for the subdivision graph in terms of `edgeFinset`. -/
theorem card_subdivision_verts [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card (V ⊕ G.edgeSet) = Fintype.card V + G.edgeFinset.card := by
  rw [Fintype.card_sum, edgeFinset_card]

/-- Explicit characterization of the edge set of `subdivision G`. -/
theorem edgeSet_subdivision (G : SimpleGraph V) :
    (subdivision G).edgeSet =
      {m | ∃ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) ∧ m = s(Sum.inl v, Sum.inr e)} := by
  ext m; induction m with | h a b =>
  rw [mem_edgeSet, mem_incidencePairs_iff]; cases a <;> cases b <;> rfl

/-- Size formula for the subdivision graph: $|E(S(G))| = 2 |E(G)|$. -/
theorem ncard_edgeSet_subdivision [Finite V] (G : SimpleGraph V) :
    (subdivision G).edgeSet.ncard = 2 * G.edgeSet.ncard := by
  rw [edgeSet_subdivision]
  exact ncard_incidencePairs G.edgeSet fun _ he ↦ G.not_isDiag_of_mem_edgeSet he

end SubdivisionCardinality

/-! ### 3. Partial Subdivision $S_M(H)$, Chorded Subdivision, Families $\Gamma$ and $\mathcal{G}$,
and Subdivision Partitions -/

section PartialSubdivision

universe u v

variable {V : Type u} {W : Type v}

/-- The **partial subdivision** $S_M(H)$ obtained from `H` by 1-subdividing each edge of `M`. -/
def partialSubdivision (H : SimpleGraph W) (M : H.Subgraph) : SimpleGraph (W ⊕ M.edgeSet) where
  Adj
    | Sum.inl u, Sum.inl w => H.Adj u w ∧ ¬ M.Adj u w | Sum.inl w, Sum.inr e => w ∈ (e : Sym2 W)
    | Sum.inr e, Sum.inl w => w ∈ (e : Sym2 W) | Sum.inr _, Sum.inr _ => False
  symm.symm a b h := by
    cases a <;> cases b <;> first | exact h | exact ⟨h.1.symm, fun hm ↦ h.2 hm.symm⟩
  loopless.irrefl a h := by
    cases a with | inl _ => exact H.loopless.irrefl _ h.1 | inr _ => exact h

lemma partialSubdivision_def (H : SimpleGraph W) (M : H.Subgraph) (a b : W ⊕ M.edgeSet) :
    (partialSubdivision H M).Adj a b = match a, b with
      | Sum.inl u, Sum.inl w => H.Adj u w ∧ ¬ M.Adj u w | Sum.inl w, Sum.inr e => w ∈ (e : Sym2 W)
      | Sum.inr e, Sum.inl w => w ∈ (e : Sym2 W) | Sum.inr _, Sum.inr _ => False := rfl

@[simp, grind =] lemma partialSubdivision_adj_inl_inl (H : SimpleGraph W) (M : H.Subgraph)
    (x y : W) :
    (partialSubdivision H M).Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y ∧ ¬ M.Adj x y := Iff.rfl
@[simp, grind =] lemma partialSubdivision_adj_inl_inr (H : SimpleGraph W) (M : H.Subgraph)
    (x : W) (e : M.edgeSet) :
    (partialSubdivision H M).Adj (Sum.inl x) (Sum.inr e) ↔ x ∈ (e : Sym2 W) := Iff.rfl
@[simp, grind =] lemma partialSubdivision_adj_inr_inl (H : SimpleGraph W) (M : H.Subgraph)
    (e : M.edgeSet) (x : W) :
    (partialSubdivision H M).Adj (Sum.inr e) (Sum.inl x) ↔ x ∈ (e : Sym2 W) := Iff.rfl
@[simp, grind =] lemma partialSubdivision_adj_inr_inr (H : SimpleGraph W) (M : H.Subgraph)
    (e₁ e₂ : M.edgeSet) :
    (partialSubdivision H M).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False := Iff.rfl

/-- The **chorded subdivision** $S_{M, C}(H)$ obtained from `H` by subdividing `M` while retaining
chords from `C : H.Subgraph` between original vertices. -/
def chordedSubdivision (H : SimpleGraph W) (M C : H.Subgraph) :
    SimpleGraph (W ⊕ M.edgeSet) where
  Adj
    | Sum.inl u, Sum.inl w => H.Adj u w ∧ (¬ M.Adj u w ∨ C.Adj u w)
    | Sum.inl w, Sum.inr e => w ∈ (e : Sym2 W)
    | Sum.inr e, Sum.inl w => w ∈ (e : Sym2 W) | Sum.inr _, Sum.inr _ => False
  symm.symm a b h := by
    cases a <;> cases b <;> first | exact h |
      exact ⟨h.1.symm, h.2.imp (fun hm hmw ↦ hm hmw.symm) Subgraph.Adj.symm⟩
  loopless.irrefl a h := by
    cases a with | inl _ => exact H.loopless.irrefl _ h.1 | inr _ => exact h

lemma chordedSubdivision_def (H : SimpleGraph W) (M C : H.Subgraph) (a b : W ⊕ M.edgeSet) :
    (chordedSubdivision H M C).Adj a b = match a, b with
      | Sum.inl u, Sum.inl w => H.Adj u w ∧ (¬ M.Adj u w ∨ C.Adj u w)
      | Sum.inl w, Sum.inr e => w ∈ (e : Sym2 W)
      | Sum.inr e, Sum.inl w => w ∈ (e : Sym2 W) | Sum.inr _, Sum.inr _ => False := rfl

@[simp, grind =] lemma chordedSubdivision_adj_inl_inl (H : SimpleGraph W) (M C : H.Subgraph)
    (x y : W) :
    (chordedSubdivision H M C).Adj (Sum.inl x) (Sum.inl y) ↔
      H.Adj x y ∧ (¬ M.Adj x y ∨ C.Adj x y) := Iff.rfl
@[simp, grind =] lemma chordedSubdivision_adj_inl_inr (H : SimpleGraph W) (M C : H.Subgraph)
    (x : W) (e : M.edgeSet) :
    (chordedSubdivision H M C).Adj (Sum.inl x) (Sum.inr e) ↔ x ∈ (e : Sym2 W) := Iff.rfl
@[simp, grind =] lemma chordedSubdivision_adj_inr_inl (H : SimpleGraph W) (M C : H.Subgraph)
    (e : M.edgeSet) (x : W) :
    (chordedSubdivision H M C).Adj (Sum.inr e) (Sum.inl x) ↔ x ∈ (e : Sym2 W) := Iff.rfl
@[simp, grind =] lemma chordedSubdivision_adj_inr_inr (H : SimpleGraph W) (M C : H.Subgraph)
    (e₁ e₂ : M.edgeSet) :
    (chordedSubdivision H M C).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False := Iff.rfl

/-- With empty chord subgraph `⊥`, `chordedSubdivision H M ⊥` equals `partialSubdivision H M`. -/
@[simp] theorem chordedSubdivision_bot (H : SimpleGraph W) (M : H.Subgraph) :
    chordedSubdivision H M ⊥ = partialSubdivision H M := by
  ext a b; cases a <;> cases b <;> simp

/-- The family $\Gamma$ of finite simple graphs admitting a perfect matching. -/
def HasPerfectMatching {W : Type*} (H : SimpleGraph W) : Prop :=
  Finite W ∧ ∃ M : H.Subgraph, M.IsPerfectMatching

lemma hasPerfectMatching_def {W : Type*} (H : SimpleGraph W) :
    HasPerfectMatching H = (Finite W ∧ ∃ M : H.Subgraph, M.IsPerfectMatching) := rfl
@[grind =] lemma hasPerfectMatching_iff {W : Type*} (H : SimpleGraph W) :
    HasPerfectMatching H ↔ Finite W ∧ ∃ M : H.Subgraph, M.IsPerfectMatching := Iff.rfl

/-- The family $\mathcal{G}$ of graphs isomorphic to $S_M(H)$ for some finite graph $H \in \Gamma$
and some perfect matching $M$ of $H$. -/
def InSubdivisionFamily {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (M : H.Subgraph),
    M.IsPerfectMatching ∧ Nonempty (G ≃g partialSubdivision H M)

lemma inSubdivisionFamily_def {V : Type u} (G : SimpleGraph V) :
    InSubdivisionFamily G = (∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (M : H.Subgraph),
      M.IsPerfectMatching ∧ Nonempty (G ≃g partialSubdivision H M)) := rfl
lemma inSubdivisionFamily_iff {V : Type u} (G : SimpleGraph V) :
    InSubdivisionFamily G ↔ ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (M : H.Subgraph),
      M.IsPerfectMatching ∧ Nonempty (G ≃g partialSubdivision H M) := Iff.rfl

/-- Universe-polymorphic membership criterion for `InSubdivisionFamily`. -/
theorem inSubdivisionFamily_of_iso_partialSubdivision {V : Type u} {W : Type v}
    [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {M : H.Subgraph}
    (hM : M.IsPerfectMatching) (e : G ≃g partialSubdivision H M) :
    InSubdivisionFamily G := by
  let incl : W → V := fun w ↦ e.symm (Sum.inl w)
  let φ : W ≃ Set.range incl :=
    Equiv.ofInjective incl (e.symm.injective.comp Sum.inl_injective)
  let H' : SimpleGraph (Set.range incl) := H.comap φ.symm
  let ψ : H ≃g H' := { toEquiv := φ, map_rel_iff' := by simp [H'] }
  obtain ⟨hmatch, hspan⟩ := hM
  have hM' : (M.map ψ.toHom).IsPerfectMatching :=
    ⟨(Subgraph.Iso.isMatching_map ψ).mpr hmatch,
      fun y ↦ ⟨ψ.symm y, hspan (ψ.symm y), ψ.apply_symm_apply y⟩⟩
  let eEdge : M.edgeSet ≃ (M.map ψ.toHom).edgeSet :=
    { toFun := fun x ↦ ⟨(x : Sym2 W).map ψ, by rw [Subgraph.edgeSet_map]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨(y : Sym2 (Set.range incl)).map ψ.symm, by
        rcases y with ⟨e', hy⟩; induction e' with | h a' b' =>
        rw [Subgraph.mem_edgeSet, Subgraph.map_adj] at hy
        obtain ⟨a, b, hab, rfl, rfl⟩ := hy; simpa [Sym2.map_mk] using hab⟩
      left_inv := fun ⟨e, _⟩ ↦ by induction e with | h a b => ext1; simp [Sym2.map_mk]
      right_inv := fun ⟨e', _⟩ ↦ by induction e' with | h a' b' => ext1; simp [Sym2.map_mk] }
  let eSub : partialSubdivision H M ≃g partialSubdivision H' (M.map ψ.toHom) :=
    { toEquiv := Equiv.sumCongr ψ.toEquiv eEdge
      map_rel_iff' := fun {a b} ↦ by
        have hmem : ∀ (x : W) (d : M.edgeSet), ψ x ∈ (d : Sym2 W).map ψ ↔ x ∈ (d : Sym2 W) :=
          fun x d ↦ by
            rw [Sym2.mem_map]
            exact ⟨fun ⟨z, hz, hfz⟩ ↦ ψ.injective hfz ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
        rcases a with x | d <;> rcases b with y | d'
        · have hM_iff : (M.map ψ.toHom).Adj (ψ x) (ψ y) ↔ M.Adj x y := by
            rw [Subgraph.map_adj]
            exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ψ.injective ha ▸ ψ.injective hb ▸ hab,
              fun h ↦ ⟨x, y, h, rfl, rfl⟩⟩
          exact and_congr ψ.map_adj_iff (not_congr hM_iff)
        · exact hmem x d'
        · exact hmem y d
        · simp }
  exact ⟨Set.range incl, Finite.of_equiv W φ, H', M.map ψ.toHom, hM', ⟨e.trans eSub⟩⟩

/-- A **subdivision partition** witness $\Omega \subseteq V(G)$: an independent set of degree-$2$
vertices whose open neighborhoods partition $V(G) \setminus \Omega$. -/
def IsSubdivisionPartition (G : SimpleGraph V) (Ω : Set V) : Prop :=
  G.IsIndepSet Ω ∧ (∀ u ∈ Ω, (G.neighborSet u).ncard = 2) ∧ (∀ w ∉ Ω, ∃! u ∈ Ω, G.Adj u w)

lemma isSubdivisionPartition_def (G : SimpleGraph V) (Ω : Set V) :
    IsSubdivisionPartition G Ω = (G.IsIndepSet Ω ∧ (∀ u ∈ Ω, (G.neighborSet u).ncard = 2) ∧
      (∀ w ∉ Ω, ∃! u ∈ Ω, G.Adj u w)) := rfl
lemma isSubdivisionPartition_iff (G : SimpleGraph V) (Ω : Set V) :
    IsSubdivisionPartition G Ω ↔ G.IsIndepSet Ω ∧ (∀ u ∈ Ω, (G.neighborSet u).ncard = 2) ∧
      (∀ w ∉ Ω, ∃! u ∈ Ω, G.Adj u w) := Iff.rfl

/-- A graph `G` admits a subdivision partition if there exists $\Omega \subseteq V(G)$ satisfying
`IsSubdivisionPartition G Ω`. -/
def HasSubdivisionPartition (G : SimpleGraph V) : Prop := ∃ Ω : Set V, IsSubdivisionPartition G Ω

lemma hasSubdivisionPartition_def (G : SimpleGraph V) :
    HasSubdivisionPartition G = ∃ Ω : Set V, IsSubdivisionPartition G Ω := rfl
lemma hasSubdivisionPartition_iff (G : SimpleGraph V) :
    HasSubdivisionPartition G ↔ ∃ Ω : Set V, IsSubdivisionPartition G Ω := Iff.rfl

/-- For a perfect matching `M` of a finite graph `H` on `W`, $|W| = 2 |E(M)|$. -/
theorem natCard_eq_two_mul_ncard_edgeSet_of_isPerfectMatching [Finite W] {H : SimpleGraph W}
    {M : H.Subgraph} (hM : M.IsPerfectMatching) : Nat.card W = 2 * M.edgeSet.ncard := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨hmatch, hspan⟩ := hM
  have hverts : Nat.card W = Nat.card M.verts := by
    rw [Nat.card_coe_set_eq, hspan.verts_eq_univ, Set.ncard_univ]
  rw [hverts, ← Nat.card_congr (Equiv.sigmaFiberEquiv hmatch.toEdge),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have htwo : ∀ e : M.edgeSet, Fintype.card {x : M.verts // hmatch.toEdge x = e} = 2 := by
    rintro ⟨⟨u, w⟩, huw⟩
    have hne : (⟨u, huw.fst_mem⟩ : M.verts) ≠ ⟨w, huw.snd_mem⟩ :=
      fun h ↦ H.ne_of_adj (M.adj_sub huw) (congrArg Subtype.val h)
    have hpre : ({x : M.verts | hmatch.toEdge x = ⟨s(u, w), huw⟩} : Set M.verts) =
        {⟨u, huw.fst_mem⟩, ⟨w, huw.snd_mem⟩} := hmatch.toEdge_preimage_singleton huw
    have hncard : ({x : M.verts | hmatch.toEdge x = ⟨s(u, w), huw⟩} : Set M.verts).ncard = 2 := by
      rw [hpre, Set.ncard_pair hne]
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq {x : M.verts | hmatch.toEdge x = ⟨s(u, w), huw⟩}).trans hncard
  simp only [htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Order formula for $S_M(H)$: $|V(S_M(H))| = 3 |E(M)|$. -/
theorem natCard_partialSubdivision_verts [Finite W] {H : SimpleGraph W} {M : H.Subgraph}
    (hM : M.IsPerfectMatching) : Nat.card (W ⊕ M.edgeSet) = 3 * M.edgeSet.ncard := by
  rw [Nat.card_sum, Nat.card_coe_set_eq,
    natCard_eq_two_mul_ncard_edgeSet_of_isPerfectMatching hM]; ring

/-- Order identity $2 |V(S_M(H))| = 3 |V(H)|$ (avoiding integer division). -/
theorem two_mul_natCard_partialSubdivision_verts [Finite W] {H : SimpleGraph W} {M : H.Subgraph}
    (hM : M.IsPerfectMatching) : 2 * Nat.card (W ⊕ M.edgeSet) = 3 * Nat.card W := by
  rw [natCard_partialSubdivision_verts hM,
    natCard_eq_two_mul_ncard_edgeSet_of_isPerfectMatching hM]; ring

/-- The order of $S_M(H)$ is divisible by $3$. -/
theorem three_dvd_natCard_partialSubdivision_verts [Finite W] {H : SimpleGraph W} {M : H.Subgraph}
    (hM : M.IsPerfectMatching) : 3 ∣ Nat.card (W ⊕ M.edgeSet) :=
  ⟨M.edgeSet.ncard, natCard_partialSubdivision_verts hM⟩

/-- Size formula for the partial subdivision: $|E(S_M(H))| = |E(H)| + |E(M)|$. -/
theorem ncard_edgeSet_partialSubdivision [Finite W] (H : SimpleGraph W) (M : H.Subgraph) :
    (partialSubdivision H M).edgeSet.ncard = H.edgeSet.ncard + M.edgeSet.ncard := by
  let S₁ : Set (Sym2 (W ⊕ M.edgeSet)) := Sym2.map Sum.inl '' (H.edgeSet \ M.edgeSet)
  let S₂ : Set (Sym2 (W ⊕ M.edgeSet)) :=
    {m | ∃ (e : M.edgeSet) (w : W), w ∈ (e : Sym2 W) ∧ m = s(Sum.inl w, Sum.inr e)}
  have hedge : (partialSubdivision H M).edgeSet = S₁ ∪ S₂ := by
    ext m; induction m with | h a b =>
    rw [mem_edgeSet, Set.mem_union, mem_incidencePairs_iff]
    have hS₁ : s(a, b) ∈ S₁ ↔
        ∃ x y, H.Adj x y ∧ ¬ M.Adj x y ∧ s(Sum.inl x, Sum.inl y) = s(a, b) := by
      simp only [S₁, Set.mem_image, Set.mem_sdiff]
      refine ⟨?_, fun ⟨x, y, hH, hM, heq⟩ ↦ ⟨s(x, y), ⟨hH, hM⟩, heq⟩⟩
      rintro ⟨d, ⟨hH, hM⟩, hd⟩; induction d with | h x y => exact ⟨x, y, hH, hM, hd⟩
    rw [hS₁]; cases a <;> cases b
    · simp only [partialSubdivision_adj_inl_inl, Sym2.eq_iff, Sum.inl.injEq, or_false]
      refine ⟨fun ⟨hH, hM⟩ ↦ ⟨_, _, hH, hM, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨x, y, hH, hM, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hH, hM⟩
      · exact ⟨hH.symm, fun hm ↦ hM hm.symm⟩
    · simp [partialSubdivision_adj_inl_inr]
    · simp [partialSubdivision_adj_inr_inl]
    · simp [partialSubdivision_adj_inr_inr]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨d, _, rfl⟩
    induction d with | h x y => rw [Sym2.map_mk, mem_incidencePairs_iff]; exact id
  rw [hedge, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    ncard_incidencePairs M.edgeSet fun _ he ↦ H.not_isDiag_of_mem_edgeSet (M.edgeSet_subset he),
    ← Set.ncard_sdiff_add_ncard_of_subset M.edgeSet_subset]; ring

end PartialSubdivision

end Papers.arxiv_2408_05783
