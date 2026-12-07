module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2406_09769.Defs
public import Papers.arxiv_2406_09769.DensityMatrixAlg
public import Papers.arxiv_2406_09769.EmbeddingTrees
public import Papers.arxiv_2406_09769.KendallTauDistance
public import Papers.arxiv_2406_09769.KendallTauOrdering

/-!
# Graph Cuts, Recursive Bisection Embedding, Hybrid Approximation, and Witness

Formalization under standard Lean axioms (without `sorry`) of Sections `sec:dm`
(`densitymatrix.tex:51-56`, `alg:embed_tree`), `sec:swap` (`approximation.tex:1-48`), and
`subsec:ovw` (`method.tex:34-61`) of `arXiv:2406.09769v3`:

1. **Graph cuts and recursive bisection embedding (`densitymatrix.tex:51-56`, `alg:embed_tree`)**:
   `cutWeight`, `mincutVertices`, `augmentCutGraph`, `mincutEdgeSets`,
   `bisectionCutObj_eq_cutWeight_augmentCutGraph`, `bestEdgeSetBisection_attains_mincutEdgeSets`,
   `treeEmbedding`, and `treeEmbedding_complete`.
2. **Hybrid approximation & partitioned contraction (`alg:approx_tensor_network`, `alg:ovw`)**:
   `approxIterCount`, `approxIterCount_eq_natCeil`, `reorderBlocks`, `approxTensorNetwork`
   (threading geodesic interval orderings `geodesicPrefixOrder`, embedding trees `buildAnsatzTree`,
   and density-matrix approximations `densityMatrixAlg`), `approxTensorNetwork_of_eq`,
   `approxTensorNetwork_final_ordering`, `approxTensorNetwork_exact_of_fullRank`, and
   `partitionedContract` (combining `algMinKdt` and `approxTensorNetwork`).
3. **Non-degenerate concrete witnesses (`dmPath3Tensor_densityMatrix_witness`,
   `approxTensorNetwork_cycle4_witness`)**: explicit verification of `densityMatrixVertex`,
   `densityMatrixEdge`, `\eqref{eq:dm_cache}`, `qr_svd_gram_equiv`, `mincutEdgeSets`,
   `bestEdgeSetBisection_attains_mincutEdgeSets`, `approxTensorNetwork`, and
   `partitionedContract`.
-/

public section

namespace Papers.arxiv_2406_09769

open SimpleGraph TreeTensorNetwork
open scoped Matrix Kronecker

/-! ### 1. Graph Cuts and Recursive Bisection Embedding (`alg:embed_tree`) -/

section GraphCutsAndEmbedding

/-- Cut weight `cut_G(X, Y) = ∑_{e ∈ E(X, Y)} w(e)` (`densitymatrix.tex:53`). -/
noncomputable def cutWeight {V E : Type*} [Fintype E] [DecidableEq V]
    (G : TensorGraph V E) (s : E → ℕ) (X Y : Finset V) : ℝ :=
  ∑ e ∈ G.edgesBetween X Y, edgeWeight s e

theorem cutWeight_comm {V E : Type*} [Fintype E] [DecidableEq V]
    (G : TensorGraph V E) (s : E → ℕ) (X Y : Finset V) :
    cutWeight G s X Y = cutWeight G s Y X := by
  simp only [cutWeight, G.edgesBetween_comm X Y]

theorem cutWeight_nonneg {V E : Type*} [Fintype E] [DecidableEq V]
    (G : TensorGraph V E) (s : E → ℕ) (hs : ∀ e : E, 1 ≤ s e) (X Y : Finset V) :
    0 ≤ cutWeight G s X Y := by
  refine Finset.sum_nonneg fun e _ ↦ ?_
  rw [edgeWeight_apply]
  exact Real.log_nonneg (Nat.one_le_cast.mpr (hs e))

/-- Minimum cut `mincut_G(u, v)` between distinct vertices `u, v` over bipartitions `(A, B)` of
`V` with `u ∈ A` and `v ∈ B` (`densitymatrix.tex:54-55`, `alg:embed_tree` line 146). -/
noncomputable def mincutVertices {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : TensorGraph V E) (s : E → ℕ) (u v : V) : ℝ :=
  let cuts := (Finset.univ.filter fun p : Finset V × Finset V ↦
    u ∈ p.1 ∧ v ∈ p.2 ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Finset.univ).image
      fun p ↦ cutWeight G s p.1 p.2
  if h : cuts.Nonempty then cuts.inf' h id else 0

theorem mincutVertices_le_cutWeight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : TensorGraph V E) (s : E → ℕ) {u v : V} {A B : Finset V}
    (hu : u ∈ A) (hv : v ∈ B) (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) :
    mincutVertices G s u v ≤ cutWeight G s A B := by
  dsimp only [mincutVertices]
  have hmem : cutWeight G s A B ∈ ((Finset.univ.filter fun p : Finset V × Finset V ↦
      u ∈ p.1 ∧ v ∈ p.2 ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Finset.univ).image
        fun p ↦ cutWeight G s p.1 p.2) :=
    Finset.mem_image.mpr
      ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, hdisj, huniv⟩, rfl⟩
  have hne : ((Finset.univ.filter fun p : Finset V × Finset V ↦
      u ∈ p.1 ∧ v ∈ p.2 ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = Finset.univ).image
        fun p ↦ cutWeight G s p.1 p.2).Nonempty :=
    ⟨_, hmem⟩
  rw [dite_eq_left hne]
  exact Finset.inf'_le id hmem

private def augmentEndpoint {V E : Type*} [DecidableEq E] (E₁ E₂ : Finset E)
    (e : E) : Option V → Option (V ⊕ Bool)
  | some v => some (Sum.inl v)
  | none => if e ∈ E₁ then some (Sum.inr true)
            else if e ∈ E₂ then some (Sum.inr false)
            else none

/-- Augmented tensor network graph attaching auxiliary vertex `Sum.inr true` (`a`) to dangling
edges in `E₁` and `Sum.inr false` (`b`) to dangling edges in `E₂` (`densitymatrix.tex:56`). -/
def augmentCutGraph {V E : Type*} [DecidableEq E] (G : TensorGraph V E) (E₁ E₂ : Finset E) :
    TensorGraph (V ⊕ Bool) E where
  ends e := Sym2.map (augmentEndpoint E₁ E₂ e) (G.ends e)
  no_both_none e he := by
    obtain ⟨v, hv⟩ := G.exists_incident e
    have hmem : some (Sum.inl v) ∈ Sym2.map (augmentEndpoint E₁ E₂ e) (G.ends e) :=
      Sym2.mem_map.mpr ⟨some v, (TensorGraph.incident_iff).mp hv, rfl⟩
    rw [he] at hmem
    rcases Sym2.mem_iff.mp hmem with h1 | h1 <;> cases h1
  no_self_loop e x he := by
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e)
    have hrep : G.ends e = s(a, b) := hab.symm
    have hmap : Sym2.map (augmentEndpoint E₁ E₂ e) (G.ends e) =
        s(augmentEndpoint E₁ E₂ e a, augmentEndpoint E₁ E₂ e b) := by
      rw [hrep]; rfl
    rw [hmap] at he
    have hpa : augmentEndpoint E₁ E₂ e a = some x ∧ augmentEndpoint E₁ E₂ e b = some x := by
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
    rcases a with _ | va <;> rcases b with _ | vb
    · exact G.no_both_none e hrep
    · simp only [augmentEndpoint] at hpa
      split_ifs at hpa
      · have hc := Option.some.inj (hpa.1.trans hpa.2.symm); cases hc
      · have hc := Option.some.inj (hpa.1.trans hpa.2.symm); cases hc
      · cases hpa.1
    · simp only [augmentEndpoint] at hpa
      split_ifs at hpa
      · have hc := Option.some.inj (hpa.1.trans hpa.2.symm); cases hc
      · have hc := Option.some.inj (hpa.1.trans hpa.2.symm); cases hc
      · cases hpa.2
    · simp only [augmentEndpoint, Option.some.injEq] at hpa
      have hvv : va = vb := Sum.inl.inj (hpa.1.trans hpa.2.symm)
      exact G.no_self_loop e va (by rw [hrep, hvv])

/-- Minimum cut `mincut_G(E₁, E₂)` between two uncontracted edge subsets `E₁, E₂` via auxiliary
vertices `Sum.inr true` and `Sum.inr false` (`densitymatrix.tex:56`). -/
noncomputable def mincutEdgeSets {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    (E₁ E₂ : Finset E) : ℝ :=
  mincutVertices (augmentCutGraph G E₁ E₂) s (Sum.inr true) (Sum.inr false)

/-- Cut weight induced by bipartition `(S_L, V \ S_L)` in `augmentCutGraph G E₁ E₂`. -/
noncomputable def bisectionCutObj {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    (E₁ E₂ : Finset E) (S_L : Finset V) : ℝ :=
  cutWeight G s S_L (Finset.univ \ S_L) +
    edgeSetWeight s (E₁ ∩ G.subEdges (Finset.univ \ S_L)) +
    edgeSetWeight s (E₂ ∩ G.subEdges S_L)

private lemma mem_subEdges_iff_of_ends_some_none {V E : Type*} [DecidableEq V] [Fintype E]
    {G : TensorGraph V E} {e : E} {v : V} (he : G.ends e = s(some v, none)) (T : Finset V) :
    e ∈ G.subEdges T ↔ v ∈ T := by
  rw [TensorGraph.mem_subEdges]
  constructor
  · rintro ⟨w, hw, hinc⟩
    rw [TensorGraph.incident_iff, he] at hinc
    rcases Sym2.mem_iff.mp hinc with h1 | h1
    · exact Option.some.inj h1 ▸ hw
    · cases h1
  · intro hv
    exact ⟨v, hv, by rw [TensorGraph.incident_iff, he]; exact Sym2.mem_mk_left _ _⟩

private lemma ends_some_none_of_mem_uncontracted {V E : Type*} {G : TensorGraph V E} {e : E}
    (he : G.isUncontracted e) : ∃ v : V, G.ends e = s(some v, none) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e)
  have hrep : G.ends e = s(a, b) := hab.symm
  rw [TensorGraph.isUncontracted_iff, hrep] at he
  rcases Sym2.mem_iff.mp he with rfl | rfl
  · rcases b with _ | v
    · exact absurd hrep (G.no_both_none e)
    · exact ⟨v, hrep.trans Sym2.eq_swap⟩
  · rcases a with _ | v
    · exact absurd hrep (G.no_both_none e)
    · exact ⟨v, hrep⟩

/-- Exact equivalence between `bisectionCutObj` on `S_L` and `cutWeight` in `augmentCutGraph`
on `(insert (Sum.inr true) (S_L.map inl), insert (Sum.inr false) ((univ \ S_L).map inl))`. -/
theorem bisectionCutObj_eq_cutWeight_augmentCutGraph {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    {E₁ E₂ : Finset E} (hE₁ : E₁ ⊆ G.uncontractedEdges) (hE₂ : E₂ ⊆ G.uncontractedEdges)
    (hdisj : Disjoint E₁ E₂) (S_L : Finset V) :
    let A : Finset (V ⊕ Bool) := insert (Sum.inr true) (S_L.map Function.Embedding.inl)
    let B : Finset (V ⊕ Bool) :=
      insert (Sum.inr false) ((Finset.univ \ S_L).map Function.Embedding.inl)
    cutWeight (augmentCutGraph G E₁ E₂) s A B = bisectionCutObj G s E₁ E₂ S_L := by
  intro A B
  let F₀ := G.edgesBetween S_L (Finset.univ \ S_L)
  let F₁ := E₁ ∩ G.subEdges (Finset.univ \ S_L)
  let F₂ := E₂ ∩ G.subEdges S_L
  have hmem_A (x : V) : Sum.inl x ∈ A ↔ x ∈ S_L := by simp [A]
  have hmem_B (x : V) : Sum.inl x ∈ B ↔ x ∈ Finset.univ \ S_L := by simp [B]
  have hedge : (augmentCutGraph G E₁ E₂).edgesBetween A B = F₀ ∪ (F₁ ∪ F₂) := by
    ext e
    rw [TensorGraph.mem_edgesBetween, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨a, ha, b, hb, he⟩
      by_cases hu : G.isUncontracted e
      · obtain ⟨v, hv⟩ := ends_some_none_of_mem_uncontracted hu
        have haug : (augmentCutGraph G E₁ E₂).ends e =
            s(some (Sum.inl v), augmentEndpoint E₁ E₂ e none) := by
          dsimp [augmentCutGraph]
          rw [hv]
          rfl
        rw [haug] at he
        by_cases he1 : e ∈ E₁
        · simp only [augmentEndpoint, he1, ↓reduceIte] at he
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2
            simp [B] at hb
          · obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2
            right; left; exact Finset.mem_inter.mpr ⟨he1,
              (mem_subEdges_iff_of_ends_some_none hv _).mpr ((hmem_B v).mp hb)⟩
        · by_cases he2 : e ∈ E₂
          · simp only [augmentEndpoint, he1, he2, ↓reduceIte] at he
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2
              right; right; exact Finset.mem_inter.mpr ⟨he2,
                (mem_subEdges_iff_of_ends_some_none hv _).mpr ((hmem_A v).mp ha)⟩
            · obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2
              simp [A] at ha
          · simp only [augmentEndpoint, he1, he2, ↓reduceIte] at he
            exfalso
            have hn : (none : Option (V ⊕ Bool)) ∈ s(some a, some b) := by simp [← he]
            rcases Sym2.mem_iff.mp hn with h1 | h1 <;> cases h1
      · have hc : G.isContracted e := (G.not_isUncontracted_iff_isContracted e).mp hu
        obtain ⟨x, y, _, hxy⟩ := G.exists_endpoints_of_isContracted hc
        have haug : (augmentCutGraph G E₁ E₂).ends e =
            s(some (Sum.inl x), some (Sum.inl y)) := by
          dsimp [augmentCutGraph]
          rw [hxy]
          rfl
        rw [haug] at he
        left; rw [TensorGraph.mem_edgesBetween]
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2
          exact ⟨x, (hmem_A x).mp ha, y, (hmem_B y).mp hb, hxy⟩
        · obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2
          exact ⟨y, (hmem_A y).mp ha, x, (hmem_B x).mp hb, hxy.trans Sym2.eq_swap⟩
    · rintro (h0 | h1 | h2)
      · rcases TensorGraph.mem_edgesBetween.mp h0 with ⟨x, hx, y, hy, hxy⟩
        refine ⟨Sum.inl x, (hmem_A x).mpr hx, Sum.inl y, (hmem_B y).mpr hy, ?_⟩
        dsimp [augmentCutGraph]
        rw [hxy]
        rfl
      · rcases Finset.mem_inter.mp h1 with ⟨he1, hsub⟩
        obtain ⟨v, hv⟩ := ends_some_none_of_mem_uncontracted
          (TensorGraph.mem_uncontractedEdges.mp (hE₁ he1))
        refine ⟨Sum.inr true, by simp [A], Sum.inl v,
          (hmem_B v).mpr ((mem_subEdges_iff_of_ends_some_none hv _).mp hsub), ?_⟩
        dsimp [augmentCutGraph]
        rw [hv]
        simp [augmentEndpoint, he1, Sym2.eq_swap]
      · rcases Finset.mem_inter.mp h2 with ⟨he2, hsub⟩
        have he1 : e ∉ E₁ := Finset.disjoint_right.mp hdisj he2
        obtain ⟨v, hv⟩ := ends_some_none_of_mem_uncontracted
          (TensorGraph.mem_uncontractedEdges.mp (hE₂ he2))
        refine ⟨Sum.inl v, (hmem_A v).mpr ((mem_subEdges_iff_of_ends_some_none hv _).mp hsub),
          Sum.inr false, by simp [B], ?_⟩
        dsimp [augmentCutGraph]
        rw [hv]
        simp [augmentEndpoint, he1, he2]
  have hF12 : Disjoint F₁ F₂ :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hF0_12 : Disjoint F₀ (F₁ ∪ F₂) := by
    rw [Finset.disjoint_left]
    intro e he0 he12
    rcases TensorGraph.mem_edgesBetween.mp he0 with ⟨x, _, y, _, hxy⟩
    have hc : G.isContracted e := by
      rw [TensorGraph.isContracted_iff, hxy]
      rintro h; rcases Sym2.mem_iff.mp h with h1 | h1 <;> cases h1
    rw [← TensorGraph.not_isUncontracted_iff_isContracted] at hc
    rcases Finset.mem_union.mp he12 with h1 | h2
    · exact hc (TensorGraph.mem_uncontractedEdges.mp (hE₁ (Finset.mem_inter.mp h1).1))
    · exact hc (TensorGraph.mem_uncontractedEdges.mp (hE₂ (Finset.mem_inter.mp h2).1))
  rw [cutWeight, hedge, Finset.sum_union hF0_12, Finset.sum_union hF12]
  simp only [bisectionCutObj, cutWeight, edgeSetWeight_def]
  ring

/-- Optimal vertex bipartition `(S_L, S_R)` of `V` separating open edge sets `E₁` and `E₂`
(`alg:embed_tree`, `densitymatrix.tex:146, 149`). -/
noncomputable def bestEdgeSetBisection {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    (E₁ E₂ : Finset E) : Finset V × Finset V :=
  let hmin := Finset.exists_min_image Finset.univ (bisectionCutObj G s E₁ E₂) Finset.univ_nonempty
  let S_L := Classical.choose hmin
  (S_L, Finset.univ \ S_L)

theorem bestEdgeSetBisection_union {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ) (E₁ E₂ : Finset E) :
    (bestEdgeSetBisection G s E₁ E₂).1 ∪ (bestEdgeSetBisection G s E₁ E₂).2 = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

theorem bestEdgeSetBisection_disjoint {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ) (E₁ E₂ : Finset E) :
    Disjoint (bestEdgeSetBisection G s E₁ E₂).1 (bestEdgeSetBisection G s E₁ E₂).2 :=
  Finset.disjoint_sdiff

/-- `bestEdgeSetBisection` achieves the exact minimum cut `mincutEdgeSets G s E₁ E₂`
(`alg:embed_tree`, `densitymatrix.tex:146, 149`) for disjoint uncontracted edge sets `E₁, E₂`. -/
theorem bestEdgeSetBisection_attains_mincutEdgeSets {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    {E₁ E₂ : Finset E} (hE₁ : E₁ ⊆ G.uncontractedEdges) (hE₂ : E₂ ⊆ G.uncontractedEdges)
    (hdisj : Disjoint E₁ E₂) :
    let p := bestEdgeSetBisection G s E₁ E₂
    let A : Finset (V ⊕ Bool) := insert (Sum.inr true) (p.1.map Function.Embedding.inl)
    let B : Finset (V ⊕ Bool) := insert (Sum.inr false) (p.2.map Function.Embedding.inl)
    cutWeight (augmentCutGraph G E₁ E₂) s A B = mincutEdgeSets G s E₁ E₂ := by
  classical
  let hmin := Finset.exists_min_image (Finset.univ : Finset (Finset V))
    (bisectionCutObj G s E₁ E₂) Finset.univ_nonempty
  let S_L := Classical.choose hmin
  have hS_L : ∀ S : Finset V, bisectionCutObj G s E₁ E₂ S_L ≤ bisectionCutObj G s E₁ E₂ S :=
    fun S ↦ (Classical.choose_spec hmin).2 S (Finset.mem_univ S)
  intro p A B
  have hp1 : p.1 = S_L := rfl
  have hp2 : p.2 = Finset.univ \ S_L := rfl
  have hA_mem : Sum.inr true ∈ A := by simp [A]
  have hB_mem : Sum.inr false ∈ B := by simp [B]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_insert, Finset.mem_map, Function.Embedding.inl_apply] at hxA
    simp only [B, Finset.mem_insert, Finset.mem_map, Function.Embedding.inl_apply] at hxB
    rcases hxA with rfl | ⟨v, hv, rfl⟩
    · rcases hxB with h | ⟨_, _, h⟩ <;> cases h
    · rcases hxB with h | ⟨w, hw, h⟩
      · cases h
      · have hvw : v = w := Sum.inl.inj h.symm
        subst hvw
        exact Finset.disjoint_left.mp (bestEdgeSetBisection_disjoint G s E₁ E₂) hv hw
  have hAB_univ : A ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.inl_apply]
    rcases x with v | b
    · have hun := bestEdgeSetBisection_union G s E₁ E₂
      have hv : v ∈ p.1 ∪ p.2 := hun ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact Or.inl (Or.inr ⟨v, h1, rfl⟩)
      · exact Or.inr (Or.inr ⟨v, h2, rfl⟩)
    · cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
  have hle : mincutEdgeSets G s E₁ E₂ ≤ cutWeight (augmentCutGraph G E₁ E₂) s A B :=
    mincutVertices_le_cutWeight (augmentCutGraph G E₁ E₂) s hA_mem hB_mem hAB_disj hAB_univ
  have hge : cutWeight (augmentCutGraph G E₁ E₂) s A B ≤ mincutEdgeSets G s E₁ E₂ := by
    rw [mincutEdgeSets, mincutVertices]
    let cuts := (Finset.univ.filter fun q : Finset (V ⊕ Bool) × Finset (V ⊕ Bool) ↦
      Sum.inr true ∈ q.1 ∧ Sum.inr false ∈ q.2 ∧ Disjoint q.1 q.2 ∧
        q.1 ∪ q.2 = Finset.univ).image fun q ↦ cutWeight (augmentCutGraph G E₁ E₂) s q.1 q.2
    have hne : cuts.Nonempty := ⟨cutWeight (augmentCutGraph G E₁ E₂) s A B,
      Finset.mem_image.mpr ⟨(A, B), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hA_mem, hB_mem, hAB_disj, hAB_univ⟩, rfl⟩⟩
    rw [dite_eq_left hne]
    rw [Finset.le_inf'_iff]
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨A', B'⟩, hq, rfl⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨htrue, hfalse, hdisj', huniv'⟩
    let S' : Finset V := Finset.univ.filter fun v : V ↦ Sum.inl v ∈ A'
    have hA' : A' = insert (Sum.inr true) (S'.map Function.Embedding.inl) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.inl_apply,
        Finset.mem_filter, Finset.mem_univ, true_and, S']
      rcases x with v | b
      · exact ⟨fun hx ↦ Or.inr ⟨v, hx, rfl⟩,
          fun h ↦ h.elim (fun h ↦ by cases h) fun ⟨w, hw, hwv⟩ ↦ (Sum.inl.inj hwv) ▸ hw⟩
      · cases b
        · refine ⟨fun hx ↦ absurd hx (Finset.disjoint_right.mp hdisj' hfalse),
            fun h ↦ h.elim (fun h ↦ by cases h) fun ⟨_, _, h⟩ ↦ by cases h⟩
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ htrue⟩
    have hB' : B' = insert (Sum.inr false) ((Finset.univ \ S').map Function.Embedding.inl) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.inl_apply,
        Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S']
      rcases x with v | b
      · constructor
        · intro hx
          exact Or.inr ⟨v, fun ha ↦ Finset.disjoint_left.mp hdisj' ha hx, rfl⟩
        · rintro (h | ⟨w, hw, hwv⟩)
          · cases h
          · obtain rfl : w = v := Sum.inl.inj hwv
            have hun : Sum.inl w ∈ A' ∪ B' := huniv' ▸ Finset.mem_univ _
            exact (Finset.mem_union.mp hun).resolve_left hw
      · cases b
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hfalse⟩
        · refine ⟨fun hx ↦ absurd hx (Finset.disjoint_left.mp hdisj' htrue),
            fun h ↦ h.elim (fun h ↦ by cases h) fun ⟨_, _, h⟩ ↦ by cases h⟩
    rw [hA', hB', bisectionCutObj_eq_cutWeight_augmentCutGraph G s hE₁ hE₂ hdisj S']
    have hcwA : cutWeight (augmentCutGraph G E₁ E₂) s A B = bisectionCutObj G s E₁ E₂ S_L := by
      simpa [A, B, hp1, hp2] using
        bisectionCutObj_eq_cutWeight_augmentCutGraph G s hE₁ hE₂ hdisj S_L
    rw [hcwA]
    exact hS_L S'
  exact le_antisymm hge hle

/-- Recursive bisection embedding `tree_embedding(G, T)` (`alg:embed_tree`,
`densitymatrix.tex:134-155`), assigning every vertex of `G` to a node of `T`. -/
noncomputable def treeEmbedding {V E L : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    (leafEdges : L → Finset E) :
    (T : RootedBinaryTree L) → V → TreePath L T
  | .leaf _ => fun _ ↦ .here
  | .node l r => fun v ↦ by
    classical
    let E_L := (l.leaves.map leafEdges).foldr (· ∪ ·) ∅
    let E_R := (r.leaves.map leafEdges).foldr (· ∪ ·) ∅
    let p := bestEdgeSetBisection G s E_L E_R
    by_cases hvL : v ∈ p.1
    · exact .left (treeEmbedding (G.inducedSubgraph p.1) (fun e ↦ s e.1)
        (fun x ↦ Finset.univ.filter fun e ↦ e.1 ∈ leafEdges x) l ⟨v, hvL⟩)
    · have hvR : v ∈ p.2 := by
        have huniv : v ∈ p.1 ∪ p.2 := by rw [bestEdgeSetBisection_union]; exact Finset.mem_univ v
        exact (Finset.mem_union.mp huniv).resolve_left hvL
      let G_R := G.inducedSubgraph p.2
      let E'_L : Finset {e : E // e ∈ G.subEdges p.2} :=
        Finset.univ.filter fun e ↦ e.1 ∈ G.edgesBetween p.1 p.2
      let E'_R : Finset {e : E // e ∈ G.subEdges p.2} :=
        Finset.univ.filter fun e ↦ e.1 ∈ E_R
      let p' := bestEdgeSetBisection G_R (fun e ↦ s e.1) E'_L E'_R
      by_cases hv'L : ⟨v, hvR⟩ ∈ p'.1
      · exact .here
      · have hv'R : ⟨v, hvR⟩ ∈ p'.2 := by
          have huniv' : ⟨v, hvR⟩ ∈ p'.1 ∪ p'.2 := by
            rw [bestEdgeSetBisection_union]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp huniv').resolve_left hv'L
        exact .right (treeEmbedding (G_R.inducedSubgraph p'.2) (fun e ↦ s e.1.1)
          (fun x ↦ Finset.univ.filter fun e ↦ e.1.1 ∈ leafEdges x) r ⟨⟨v, hvR⟩, hv'R⟩)

@[simp] theorem treeEmbedding_leaf {V E L : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    (leafEdges : L → Finset E) (x : L) (v : V) :
    treeEmbedding G s leafEdges (.leaf x) v = .here := by
  simp only [treeEmbedding]

/-- Completeness of `treeEmbedding`: every vertex in the source graph `G` is assigned to a well-
defined vertex in the embedding tree `T`. -/
theorem treeEmbedding_complete {V E L : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : TensorGraph V E) (s : E → ℕ)
    (leafEdges : L → Finset E) (T : RootedBinaryTree L) (v : V) :
    ∃ t : TreePath L T, treeEmbedding G s leafEdges T v = t :=
  ⟨treeEmbedding G s leafEdges T v, rfl⟩

end GraphCutsAndEmbedding

/-! ### 2. Hybrid Approximation & Partitioned Contraction (`alg:approx_tensor_network`,
  `alg:ovw`) -/

section HybridApproxAndOverview

/-- Target binary tree topology ansatz (`approximation.tex:9`, `method.tex:39`). -/
inductive AnsatzKind : Type
  | mps : AnsatzKind
  | comb : AnsatzKind
  deriving DecidableEq, Repr

/-- Constructs the MPS or comb embedding tree (`def:embed_mps`, `def:embed_comb`). -/
def buildAnsatzTree {L : Type*} (ansatz : AnsatzKind)
    (hd : L × List L) (tl : List (L × List L)) : RootedBinaryTree L :=
  match ansatz with
  | .mps => mpsEmbeddingTree hd tl
  | .comb => combEmbeddingTree hd tl

/-- Permutes edge-set block orderings `{σ^(E') : E' ∈ E_s}` according to `σ : S ≃ Fin k`
(`approximation.tex:19`). -/
def reorderBlocks {S L : Type*} {k : ℕ} (hk : 0 < k) (σ : S ≃ Fin k)
    (edgeOrders : S → L × List L) : (L × List L) × List (L × List L) :=
  (edgeOrders (σ.symm ⟨0, hk⟩),
    (List.finRange (k - 1)).map fun i ↦ edgeOrders (σ.symm ⟨i.1 + 1, by omega⟩))

/-- Number of density-matrix iterations `n = ⌈d / r⌉` in `alg:approx_tensor_network`
(`approximation.tex:14`). -/
def approxIterCount (d r : ℕ) : ℕ :=
  if r = 0 then 0 else (d + r - 1) / r

@[simp] theorem approxIterCount_zero (r : ℕ) : approxIterCount 0 r = 0 := by
  by_cases hr : r = 0
  · simp [approxIterCount, hr]
  · simp only [approxIterCount, hr, ↓reduceIte, zero_add]
    exact Nat.div_eq_of_lt (by omega)

/-- Exact equality `approxIterCount d r = ⌈(d : ℝ) / (r : ℝ)⌉₊` for `0 < r`
(`approximation.tex:14, 44`). -/
theorem approxIterCount_eq_natCeil (d r : ℕ) (hr : 0 < r) :
    approxIterCount d r = Nat.ceil ((d : ℝ) / (r : ℝ)) := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  simp only [approxIterCount, hr0, ↓reduceIte]
  rcases eq_or_ne ((d + r - 1) / r) 0 with h0 | hne
  · have hlt : d + r - 1 < r := (Nat.div_eq_zero_iff.mp h0).resolve_left hr0
    have hd : d = 0 := by omega
    subst hd
    rw [h0, Nat.ceil_eq_zero.mpr (by simp)]
  · symm
    rw [Nat.ceil_eq_iff hne]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hlt_add : d + r - 1 < ((d + r - 1) / r) * r + r := Nat.lt_div_mul_add hr
    have hle_mul : ((d + r - 1) / r) * r ≤ d + r - 1 := Nat.div_mul_le_self _ _
    have h2 : ((d + r - 1) / r) * r < d + r := by omega
    have h1 : d ≤ ((d + r - 1) / r) * r := by omega
    constructor
    · rw [lt_div_iff₀ hr_pos]
      have hmul : ((d + r - 1) / r - 1) * r + r = ((d + r - 1) / r) * r := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      exact_mod_cast (by omega : ((d + r - 1) / r - 1) * r < d)
    · rw [div_le_iff₀ hr_pos]
      exact_mod_cast h1

theorem approxIterCount_eq_zero_of_eq {S : Type*} [Fintype S] {k : ℕ}
    (σ : S ≃ Fin k) (r : ℕ) :
    approxIterCount (ktDist σ σ) r = 0 := by
  rw [ktDist_self, approxIterCount_zero]

theorem approxIterCount_eq_one_of_le {d r : ℕ} (hd : 0 < d) (hdr : d ≤ r) :
    approxIterCount d r = 1 := by
  have hr : r ≠ 0 := by omega
  simp only [approxIterCount, hr, ↓reduceIte]
  have hle : 1 * r ≤ d + r - 1 := by omega
  have hlt : d + r - 1 < 2 * r := by omega
  exact le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hr)).mpr hlt))
    ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mpr hle)

theorem le_approxIterCount_mul (d r : ℕ) (hr : 0 < r) :
    d ≤ approxIterCount d r * r := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  simp only [approxIterCount, hr0, ↓reduceIte]
  have hlt := Nat.lt_div_mul_add (a := d + r - 1) hr
  omega

/-- Hybrid swap + density matrix approximation (`alg:approx_tensor_network`,
`approximation.tex:4-26`): computes `d = ktDist τ σ`, `n = ⌈d / r⌉`, and performs `n` sequential
density-matrix approximations along the equally-spaced geodesic interval orderings
`geodesicPrefixOrder τ σ (min ((i + 1) * r) d)` and their induced MPS/comb embedding trees. -/
noncomputable def approxTensorNetwork {S L : Type*} [Fintype S] {k b : ℕ}
    (hk : 0 < k) (τ σ : S ≃ Fin k) (edgeOrders : S → L × List L)
    (embedState : RootedBinaryTree L → (Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ) →
      DensityMatrixTree b)
    (ansatz : AnsatzKind) (χ r : ℕ) (X₀ : Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ) :
    Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ :=
  let d := ktDist τ σ
  let n := approxIterCount d r
  (List.finRange n).foldl
    (fun acc i ↦
      let σ_i := geodesicPrefixOrder τ σ (min ((i.1 + 1) * r) d)
      let blocks := reorderBlocks hk σ_i edgeOrders
      let T_i := buildAnsatzTree ansatz blocks.1 blocks.2
      densityMatrixAlg χ (embedState T_i acc))
    X₀

/-- When `τ = σ`, `d = 0`, so `n = 0` and `approxTensorNetwork` returns `X₀` unchanged. -/
theorem approxTensorNetwork_of_eq {S L : Type*} [Fintype S] {k b : ℕ}
    (hk : 0 < k) (σ : S ≃ Fin k) (edgeOrders : S → L × List L)
    (embedState : RootedBinaryTree L → (Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ) →
      DensityMatrixTree b)
    (ansatz : AnsatzKind) (χ r : ℕ) (X₀ : Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ) :
    approxTensorNetwork hk σ σ edgeOrders embedState ansatz χ r X₀ = X₀ := by
  have h0 : approxIterCount (ktDist σ σ) r = 0 := approxIterCount_eq_zero_of_eq σ r
  dsimp only [approxTensorNetwork]
  rw [h0, List.finRange_zero, List.foldl_nil]

/-- At the end of the `n = ⌈d / r⌉` geodesic batch steps (`0 < r`), the final interval ordering
`geodesicPrefixOrder τ σ (min (n * r) d)` reaches `σ`. -/
theorem approxTensorNetwork_final_ordering {S : Type*} [Fintype S] {k : ℕ}
    (τ σ : S ≃ Fin k) {r : ℕ} (hr : 0 < r) :
    let d := ktDist τ σ
    let n := approxIterCount d r
    geodesicPrefixOrder τ σ (min (n * r) d) = σ := by
  intro d n
  rw [min_eq_right (le_approxIterCount_mul d r hr)]
  exact geodesicPrefixOrder_of_le τ σ le_rfl

/-- Lossless exactness of `approxTensorNetwork`: if `embedState` faithfully encodes the previous
state `acc` with all bond dimensions at most `χ`, `approxTensorNetwork` recovers `X₀` identically.
-/
theorem approxTensorNetwork_exact_of_fullRank {S L : Type*} [Fintype S] {k b : ℕ}
    (hk : 0 < k) (τ σ : S ≃ Fin k) (edgeOrders : S → L × List L)
    (embedState : RootedBinaryTree L → (Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ) →
      DensityMatrixTree b)
    (ansatz : AnsatzKind) (χ r : ℕ) (X₀ : Σ m : ℕ, Matrix (Fin m) (Fin b) ℝ)
    (hcontract : ∀ T, (embedState T X₀).contract = X₀)
    (hdims : ∀ T, (embedState T X₀).AllDimsLe χ) :
    approxTensorNetwork hk τ σ edgeOrders embedState ansatz χ r X₀ = X₀ := by
  unfold approxTensorNetwork
  have hfold : ∀ (L_i : List (Fin (approxIterCount (ktDist τ σ) r))),
      L_i.foldl (fun acc i ↦
        let σ_i := geodesicPrefixOrder τ σ (min ((i.1 + 1) * r) (ktDist τ σ))
        let blocks := reorderBlocks hk σ_i edgeOrders
        let T_i := buildAnsatzTree ansatz blocks.1 blocks.2
        densityMatrixAlg χ (embedState T_i acc)) X₀ = X₀ := by
    intro L_i
    induction L_i with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      have hstep : densityMatrixAlg χ (embedState
          (buildAnsatzTree ansatz
            (reorderBlocks hk (geodesicPrefixOrder τ σ (min ((i.1 + 1) * r) (ktDist τ σ)))
              edgeOrders).1
            (reorderBlocks hk (geodesicPrefixOrder τ σ (min ((i.1 + 1) * r) (ktDist τ σ)))
              edgeOrders).2) X₀) = X₀ := by
        rw [densityMatrixAlg_exact_of_fullRank χ _ (hdims _), hcontract _]
      rw [hstep]
      exact ih
  exact hfold _

/-- Recursive partitioned contraction driver (`alg:ovw`, `method.tex:34-61`): at leaves returns
`leafState S`; at internal contractions `(l, rTree)`, selects the constraint-optimal edge-set
ordering `σ^(E_s) := algMinKdt hT_c τ_s` (`alg:min_kdt`), combines the contracted child states,
and runs `approxTensorNetwork` (`alg:approx_tensor_network`). -/
noncomputable def partitionedContract {V : Type*} [DecidableEq V]
    {S L : Type*} [DecidableEq S]
    (T_c : ConstraintTree S) (hT_c : T_c.Valid)
    (nodeOrder : Finset V → Finset V →
      ({x : S // x ∈ T_c.leaves} ≃ Fin T_c.leaves.length) × (S → L × List L))
    (hk_c : 0 < T_c.leaves.length)
    (leafState : Finset V → Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ)
    (combineStates : Finset V → Finset V →
      (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ)
    (embedState : RootedBinaryTree L → (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      DensityMatrixTree 1)
    (ansatz : AnsatzKind) (χ r : ℕ) :
    ContractionTree V → Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ
  | .leaf S_v => leafState S_v
  | .node l rTree =>
    let leftRes := partitionedContract T_c hT_c nodeOrder hk_c leafState combineStates
      embedState ansatz χ r l
    let rightRes := partitionedContract T_c hT_c nodeOrder hk_c leafState combineStates
      embedState ansatz χ r rTree
    let X_in := combineStates l.verts rTree.verts leftRes rightRes
    let τ_s := (nodeOrder l.verts rTree.verts).1
    let σ_s := algMinKdt hT_c τ_s
    let edgeOrders := (nodeOrder l.verts rTree.verts).2
    approxTensorNetwork hk_c τ_s σ_s (fun x ↦ edgeOrders x.1) embedState ansatz χ r X_in

@[simp] theorem partitionedContract_leaf {V : Type*} [DecidableEq V]
    {S L : Type*} [DecidableEq S]
    (T_c : ConstraintTree S) (hT_c : T_c.Valid)
    (nodeOrder : Finset V → Finset V →
      ({x : S // x ∈ T_c.leaves} ≃ Fin T_c.leaves.length) × (S → L × List L))
    (hk_c : 0 < T_c.leaves.length)
    (leafState : Finset V → Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ)
    (combineStates : Finset V → Finset V →
      (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ)
    (embedState : RootedBinaryTree L → (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      DensityMatrixTree 1)
    (ansatz : AnsatzKind) (χ r : ℕ) (S_v : Finset V) :
    partitionedContract T_c hT_c nodeOrder hk_c leafState combineStates embedState ansatz χ r
      (.leaf S_v) = leafState S_v := by
  simp only [partitionedContract]

@[simp] theorem partitionedContract_node {V : Type*} [DecidableEq V]
    {S L : Type*} [DecidableEq S]
    (T_c : ConstraintTree S) (hT_c : T_c.Valid)
    (nodeOrder : Finset V → Finset V →
      ({x : S // x ∈ T_c.leaves} ≃ Fin T_c.leaves.length) × (S → L × List L))
    (hk_c : 0 < T_c.leaves.length)
    (leafState : Finset V → Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ)
    (combineStates : Finset V → Finset V →
      (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ)
    (embedState : RootedBinaryTree L → (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
      DensityMatrixTree 1)
    (ansatz : AnsatzKind) (χ r : ℕ) (l rTree : ContractionTree V) :
    partitionedContract T_c hT_c nodeOrder hk_c leafState combineStates embedState ansatz χ r
      (.node l rTree) =
      let leftRes := partitionedContract T_c hT_c nodeOrder hk_c leafState combineStates
        embedState ansatz χ r l
      let rightRes := partitionedContract T_c hT_c nodeOrder hk_c leafState combineStates
        embedState ansatz χ r rTree
      let τ_s := (nodeOrder l.verts rTree.verts).1
      approxTensorNetwork hk_c τ_s (algMinKdt hT_c τ_s)
        (fun x ↦ (nodeOrder l.verts rTree.verts).2 x.1) embedState ansatz χ r
        (combineStates l.verts rTree.verts leftRes rightRes) := by
  simp only [partitionedContract]

end HybridApproxAndOverview

/-! ### 3. Non-Degenerate Concrete Witnesses -/

section ConcreteWitness

/-- Non-trivial 3-vertex path tree tensor network (`pathGraph 3`, physical vertices `{0, 2}`,
internal vertex `1`, physical and bond dimensions `2`). -/
noncomputable def dmPath3Tensor :
    TreeTensor (SimpleGraph.pathGraph 3) ({0, 2} : Finset (Fin 3)) (fun _ ↦ 2) (fun _ ↦ 2) ℝ where
  extCore x i α := if hx : (SimpleGraph.pathGraph 3).Adj x.1 1 then
      if i = α ⟨1, hx⟩ then (if x.1 = 0 then 2 else 1) else 0 else 0
  intCore x α :=
    if hx : (SimpleGraph.pathGraph 3).Adj x.1 0 ∧ (SimpleGraph.pathGraph 3).Adj x.1 2 then
      if α ⟨0, hx.1⟩ = α ⟨2, hx.2⟩ then 1 else 0 else 0

/-- Unconditional non-degenerate witness verifying `densityMatrixVertex`, `densityMatrixEdge`,
the recursive Kronecker cache relation (`\eqref{eq:dm_cache}`), and QR-SVD Gram equivalence
(`qr_svd_gram_equiv`) on concrete matrices. -/
theorem dmPath3Tensor_densityMatrix_witness :
    let T := SimpleGraph.pathGraph 3
    let h12 : T.Adj 1 2 := by simp [T, SimpleGraph.pathGraph_adj]
    dmPath3Tensor.eval (fun _ ↦ 0) = 2 ∧
    densityMatrixVertex dmPath3Tensor 0 =
      vertexCoreMat dmPath3Tensor 0 *
        piKronecker (fun u : T.neighborSet 0 ↦
          castEdgeMat (T := SimpleGraph.pathGraph 3) (r₁ := fun _ ↦ 2) (r₂ := fun _ ↦ 2) u.2
            (densityMatrixEdge dmPath3Tensor u.1 0 ((T.mem_neighborSet 0 u.1).mp u.2).symm)) *
        (vertexCoreMat dmPath3Tensor 0)ᵀ ∧
    densityMatrixEdge dmPath3Tensor 1 2 h12 =
      edgeCoreMat dmPath3Tensor 1 2 h12 *
        ((1 : Matrix (VertexOpenIdx ({0, 2} : Finset (Fin 3)) (fun _ ↦ 2) 1)
            (VertexOpenIdx ({0, 2} : Finset (Fin 3)) (fun _ ↦ 2) 1) ℝ) ⊗ₖ
          piKronecker fun u : {u : T.neighborSet 1 // u.1 ≠ 2} ↦
            castEdgeMat (T := SimpleGraph.pathGraph 3) (r₁ := fun _ ↦ 2) (r₂ := fun _ ↦ 2) u.1.2
              (densityMatrixEdge dmPath3Tensor u.1.1 1
                ((T.mem_neighborSet 1 u.1.1).mp u.1.2).symm)) *
        (edgeCoreMat dmPath3Tensor 1 2 h12)ᵀ ∧
    (let Q : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
     let R : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 3]
     let L : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
     Qᵀ * Q = 1 ∧ (Q * R) * L * (Q * R)ᵀ = Q * (R * L * Rᵀ) * Qᵀ) := by
  intro T h12
  have h01' : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12' : (SimpleGraph.pathGraph 3).Adj 1 2 := h12
  have h10' : (SimpleGraph.pathGraph 3).Adj 1 0 := h01'.symm
  have h21' : (SimpleGraph.pathGraph 3).Adj 2 1 := h12'.symm
  have hedge (e : T.edgeSet) : e = ⟨s(0, 1), h01'⟩ ∨ e = ⟨s(1, 2), h12⟩ := by
    rcases e with ⟨e, hab⟩
    induction e using Sym2.ind with | _ a b =>
    have hab' : (SimpleGraph.pathGraph 3).Adj a b := hab
    fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj] at hab'
    exacts [Or.inl (Subtype.ext rfl), Or.inl (Subtype.ext Sym2.eq_swap),
      Or.inr (Subtype.ext rfl), Or.inr (Subtype.ext Sym2.eq_swap)]
  have heval : dmPath3Tensor.eval (fun _ ↦ 0) = 2 := by
    rw [TreeTensor.eval_def]
    let α₀ : (e : T.edgeSet) → Fin 2 := fun _ ↦ 0
    let eExt : Bool ≃ ({0, 2} : Finset (Fin 3)) :=
      { toFun := fun b ↦ if b then ⟨0, by simp⟩ else ⟨2, by simp⟩
        invFun := fun x ↦ x.1 == 0
        left_inv := fun b ↦ by cases b <;> simp
        right_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp at hx ⊢ }
    let eInt : Unit ≃ {w : Fin 3 // w ∉ ({0, 2} : Finset (Fin 3))} :=
      { toFun := fun _ ↦ ⟨1, by simp⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp at hx ⊢ }
    rw [Finset.sum_eq_single α₀]
    · rw [← eExt.prod_comp, Fintype.prod_bool, ← eInt.prod_comp, Fintype.prod_unique]
      simp [eExt, eInt, dmPath3Tensor, h01', h10', h12', h21', restrictBond_apply, α₀]
    · intro α _ hne
      obtain ⟨e, he⟩ := Function.ne_iff.mp hne
      have he1 : α e = 1 := Fin.eq_one_of_ne_zero _ he
      rw [← eExt.prod_comp, Fintype.prod_bool]
      rcases hedge e with rfl | rfl
      · simp [eExt, dmPath3Tensor, h01', restrictBond_apply, he1]
      · simp [eExt, dmPath3Tensor, h21', restrictBond_apply, Sym2.eq_swap, he1]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
  refine ⟨heval, densityMatrixVertex_eq_kronecker dmPath3Tensor hT 0,
    densityMatrixEdge_eq_kronecker dmPath3Tensor hT 1 2 h12, ?_⟩
  intro Q R L
  refine ⟨?_, qr_svd_gram_equiv (Q * R) Q R L rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Fin.sum_univ_three]

/-- Unconditional non-degenerate 4-vertex path witness verifying positive `mincutEdgeSets`,
`bestEdgeSetBisection_attains_mincutEdgeSets`, `approxTensorNetwork` with `d > 0`
swap iterations, and `partitionedContract`. -/
theorem approxTensorNetwork_cycle4_witness :
    let G : TensorGraph (Fin 4) (Fin 5) :=
      { ends := fun e ↦ match e with
          | 0 => s(some 0, none)
          | 1 => s(some 0, some 1)
          | 2 => s(some 1, some 2)
          | 3 => s(some 2, some 3)
          | 4 => s(some 3, none)
        no_both_none := fun e ↦ by fin_cases e <;> decide
        no_self_loop := fun e v ↦ by fin_cases e <;> fin_cases v <;> decide }
    let s : Fin 5 → ℕ := fun _ ↦ 2
    let E₁ : Finset (Fin 5) := {0}
    let E₂ : Finset (Fin 5) := {4}
    let p := bestEdgeSetBisection G s E₁ E₂
    let A : Finset (Fin 4 ⊕ Bool) := insert (Sum.inr true) (p.1.map Function.Embedding.inl)
    let B : Finset (Fin 4 ⊕ Bool) := insert (Sum.inr false) (p.2.map Function.Embedding.inl)
    cutWeight (augmentCutGraph G E₁ E₂) s A B = mincutEdgeSets G s E₁ E₂ ∧
    mincutEdgeSets G s E₁ E₂ = Real.log 2 ∧
    0 < mincutEdgeSets G s E₁ E₂ ∧
    (let T_c : ConstraintTree (Fin 3) :=
      .node .ordered [.node .unordered [.leaf 0, .leaf 1], .leaf 2]
     ∃ (hT_c : T_c.Valid) (τ σ : {x : Fin 3 // x ∈ T_c.leaves} ≃ Fin T_c.leaves.length),
      ktDist τ σ = 1 ∧
      approxIterCount (ktDist τ σ) 1 = 1 ∧
      let X₀ : Σ m : ℕ, Matrix (Fin m) (Fin 2) ℝ := ⟨2, !![3, 1; 4, 2]⟩
      let embedState : RootedBinaryTree ℕ → (Σ m : ℕ, Matrix (Fin m) (Fin 2) ℝ) →
          DensityMatrixTree 2 := fun _ st ↦ .leaf st.1 2 st.snd
      approxTensorNetwork (by simp [T_c]) τ σ (fun x ↦ (x.1.1, [])) embedState .comb 2 1 X₀ =
        X₀ ∧
      let embedState1 : RootedBinaryTree ℕ → (Σ m : ℕ, Matrix (Fin m) (Fin 1) ℝ) →
          DensityMatrixTree 1 := fun _ st ↦ .leaf st.1 1 st.snd
      partitionedContract T_c hT_c (fun _ _ ↦ (τ, fun x ↦ (x.1, []))) (by simp [T_c])
        (fun _ ↦ ⟨1, !![5]⟩)
        (fun _ _ l _ ↦ l) embedState1 .comb 2 1 (.node (.leaf {0, 1}) (.leaf {2, 3})) =
        ⟨1, !![5]⟩) := by
  intro G s E₁ E₂ p A B
  have hE₁ : E₁ ⊆ G.uncontractedEdges := by
    intro e he
    rw [Finset.mem_singleton.mp he, TensorGraph.mem_uncontractedEdges,
      TensorGraph.isUncontracted_iff]
    decide
  have hE₂ : E₂ ⊆ G.uncontractedEdges := by
    intro e he
    rw [Finset.mem_singleton.mp he, TensorGraph.mem_uncontractedEdges,
      TensorGraph.isUncontracted_iff]
    decide
  have hdisj : Disjoint E₁ E₂ := by simp [E₁, E₂]
  have hatt := bestEdgeSetBisection_attains_mincutEdgeSets G s hE₁ hE₂ hdisj
  change cutWeight (augmentCutGraph G E₁ E₂) s A B = mincutEdgeSets G s E₁ E₂ at hatt
  have hpos_log2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hedge_le : ∀ (F : Finset (Fin 5)) (e : Fin 5), e ∈ F →
      Real.log 2 ≤ edgeSetWeight s F := by
    intro F e he
    have h1 : Real.log 2 = edgeWeight s e := by
      rw [edgeWeight_apply]
      norm_num [s]
    rw [edgeSetWeight_def, h1]
    refine Finset.single_le_sum (f := edgeWeight s) ?_ he
    intro x _
    rw [edgeWeight_apply]
    exact hpos_log2.le
  have hset_nn : ∀ (F : Finset (Fin 5)), 0 ≤ edgeSetWeight s F := by
    intro F
    rw [edgeSetWeight_def]
    refine Finset.sum_nonneg ?_
    intro x _
    rw [edgeWeight_apply]
    exact hpos_log2.le
  have hbis_ge : ∀ S : Finset (Fin 4), Real.log 2 ≤ bisectionCutObj G s E₁ E₂ S := by
    intro S
    by_cases h0 : (0 : Fin 4) ∈ S
    · by_cases h1 : (1 : Fin 4) ∈ S
      · by_cases h2 : (2 : Fin 4) ∈ S
        · by_cases h3 : (3 : Fin 4) ∈ S
          · have h4 : (4 : Fin 5) ∈ E₂ ∩ G.subEdges S := by
              rw [Finset.mem_inter, TensorGraph.mem_subEdges]
              refine ⟨Finset.mem_singleton_self 4, 3, h3, ?_⟩
              rw [TensorGraph.incident_iff]
              exact Sym2.mem_mk_left _ _
            have hle := hedge_le (E₂ ∩ G.subEdges S) 4 h4
            have h0_nn : 0 ≤ cutWeight G s S (Finset.univ \ S) :=
              cutWeight_nonneg G s (fun _ ↦ by norm_num) _ _
            have h1_nn := hset_nn (E₁ ∩ G.subEdges (Finset.univ \ S))
            dsimp only [bisectionCutObj]
            linarith
          · have h3mem : (3 : Fin 5) ∈ G.edgesBetween S (Finset.univ \ S) := by
              rw [TensorGraph.mem_edgesBetween]
              exact ⟨2, h2, 3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩, rfl⟩
            have hle : Real.log 2 ≤ cutWeight G s S (Finset.univ \ S) := by
              rw [cutWeight, ← edgeSetWeight_def]
              exact hedge_le (G.edgesBetween S (Finset.univ \ S)) 3 h3mem
            have h1_nn := hset_nn (E₁ ∩ G.subEdges (Finset.univ \ S))
            have h2_nn := hset_nn (E₂ ∩ G.subEdges S)
            dsimp only [bisectionCutObj]
            linarith
        · have h2mem : (2 : Fin 5) ∈ G.edgesBetween S (Finset.univ \ S) := by
            rw [TensorGraph.mem_edgesBetween]
            exact ⟨1, h1, 2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
          have hle : Real.log 2 ≤ cutWeight G s S (Finset.univ \ S) := by
            rw [cutWeight, ← edgeSetWeight_def]
            exact hedge_le (G.edgesBetween S (Finset.univ \ S)) 2 h2mem
          have h1_nn := hset_nn (E₁ ∩ G.subEdges (Finset.univ \ S))
          have h2_nn := hset_nn (E₂ ∩ G.subEdges S)
          dsimp only [bisectionCutObj]
          linarith
      · have h1mem : (1 : Fin 5) ∈ G.edgesBetween S (Finset.univ \ S) := by
          rw [TensorGraph.mem_edgesBetween]
          exact ⟨0, h0, 1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        have hle : Real.log 2 ≤ cutWeight G s S (Finset.univ \ S) := by
          rw [cutWeight, ← edgeSetWeight_def]
          exact hedge_le (G.edgesBetween S (Finset.univ \ S)) 1 h1mem
        have h1_nn := hset_nn (E₁ ∩ G.subEdges (Finset.univ \ S))
        have h2_nn := hset_nn (E₂ ∩ G.subEdges S)
        dsimp only [bisectionCutObj]
        linarith
    · have h0mem : (0 : Fin 5) ∈ E₁ ∩ G.subEdges (Finset.univ \ S) := by
        rw [Finset.mem_inter, TensorGraph.mem_subEdges]
        refine ⟨Finset.mem_singleton_self 0, 0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩, ?_⟩
        rw [TensorGraph.incident_iff]
        exact Sym2.mem_mk_left _ _
      have hle := hedge_le (E₁ ∩ G.subEdges (Finset.univ \ S)) 0 h0mem
      have h0_nn : 0 ≤ cutWeight G s S (Finset.univ \ S) :=
        cutWeight_nonneg G s (fun _ ↦ by norm_num) _ _
      have h2_nn := hset_nn (E₂ ∩ G.subEdges S)
      dsimp only [bisectionCutObj]
      linarith
  have hS01 : bisectionCutObj G s E₁ E₂ ({0, 1} : Finset (Fin 4)) = Real.log 2 := by
    have hEB : G.edgesBetween ({0, 1} : Finset (Fin 4))
        (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2} := by
      ext e
      rw [TensorGraph.mem_edgesBetween, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, y, hy, he⟩
        have hx01 : x = 0 ∨ x = 1 := by simpa using hx
        have hy01 : ¬ (y = 0 ∨ y = 1) := by simpa using hy
        fin_cases e
        · dsimp [G] at he
          rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
        · dsimp [G] at he
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (Or.inr (Option.some.inj h2.symm)) hy01
          · exact absurd (Or.inl (Option.some.inj h1.symm)) hy01
        · rfl
        · dsimp [G] at he
          rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
          · rcases hx01 with rfl | rfl <;> cases h1
          · rcases hx01 with rfl | rfl <;> cases h2
        · dsimp [G] at he
          rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · rintro rfl
        exact ⟨1, by decide, 2, by decide, rfl⟩
    have hE1_empty : E₁ ∩ G.subEdges (Finset.univ \ ({0, 1} : Finset (Fin 4))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_inter.mp he with ⟨he1, hesub⟩
      rw [Finset.mem_singleton] at he1
      subst he1
      rw [TensorGraph.mem_subEdges] at hesub
      rcases hesub with ⟨v, hv, hinc⟩
      rw [TensorGraph.incident_iff] at hinc
      have hv01 : ¬ (v = 0 ∨ v = 1) := by simpa using hv
      dsimp [G] at hinc
      rcases Sym2.mem_iff.mp hinc with h1 | h1
      · exact hv01 (Or.inl (Option.some.inj h1))
      · cases h1
    have hE2_empty : E₂ ∩ G.subEdges ({0, 1} : Finset (Fin 4)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_inter.mp he with ⟨he2, hesub⟩
      rw [Finset.mem_singleton] at he2
      subst he2
      rw [TensorGraph.mem_subEdges] at hesub
      rcases hesub with ⟨v, hv, hinc⟩
      rw [TensorGraph.incident_iff] at hinc
      have hv01 : v = 0 ∨ v = 1 := by simpa using hv
      dsimp [G] at hinc
      rcases Sym2.mem_iff.mp hinc with h1 | h1
      · rcases hv01 with rfl | rfl <;> cases h1
      · cases h1
    simp [bisectionCutObj, cutWeight, edgeSetWeight_def, hEB, hE1_empty, hE2_empty, s]
  have hmincut_eq : mincutEdgeSets G s E₁ E₂ = Real.log 2 := by
    refine le_antisymm ?_ ?_
    · rw [← hS01, ← bisectionCutObj_eq_cutWeight_augmentCutGraph G s hE₁ hE₂ hdisj {0, 1}]
      refine mincutVertices_le_cutWeight (augmentCutGraph G E₁ E₂) s (by simp) (by simp) ?_ ?_
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.inl_apply] at hx1 hx2
        rcases hx1 with rfl | ⟨v, hv, rfl⟩
        · rcases hx2 with h | ⟨_, _, h⟩ <;> cases h
        · rcases hx2 with h | ⟨w, hw, h⟩
          · cases h
          · obtain rfl : v = w := Sum.inl.inj h.symm
            exact (Finset.mem_sdiff.mp hw).2 (by simpa using hv)
      · ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.inl_apply]
        rcases x with v | b
        · by_cases hv : v ∈ ({0, 1} : Finset (Fin 4))
          · refine Or.inl (Or.inr ⟨v, ?_, rfl⟩)
            simpa using hv
          · refine Or.inr (Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
            simpa using hv
        · cases b
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
    · have hp2 : p.2 = Finset.univ \ p.1 := rfl
      have hatt_eq : cutWeight (augmentCutGraph G E₁ E₂) s A B =
          bisectionCutObj G s E₁ E₂ p.1 := by
        simpa [A, B, hp2] using
          bisectionCutObj_eq_cutWeight_augmentCutGraph G s hE₁ hE₂ hdisj p.1
      rw [← hatt, hatt_eq]
      exact hbis_ge p.1
  refine ⟨hatt, hmincut_eq, hmincut_eq ▸ hpos_log2, ?_⟩
  let T_c : ConstraintTree (Fin 3) :=
    .node .ordered [.node .unordered [.leaf 0, .leaf 1], .leaf 2]
  have hl : T_c.leaves = [0, 1, 2] := by simp [T_c]
  have hT_c : T_c.Valid :=
    (ConstraintTree.valid_iff T_c).mpr ⟨by simp [T_c], by rw [hl]; decide⟩
  let τ : {x : Fin 3 // x ∈ T_c.leaves} ≃ Fin T_c.leaves.length :=
    listToOrder [0, 1, 2] (by rw [hl]) hT_c.leaves_nodup
  let σ : {x : Fin 3 // x ∈ T_c.leaves} ≃ Fin T_c.leaves.length :=
    listToOrder [1, 0, 2] (by rw [hl]; decide) hT_c.leaves_nodup
  have hkt : ktDist τ σ = 1 := by
    have heq := listKtDist_eq_ktDist [0, 1, 2] [1, 0, 2]
      (by rw [hl]) (by rw [hl]; decide) hT_c.leaves_nodup
    rw [← heq]
    simp [listKtDist_cons, listKtDist_nil]
  have hcnt : approxIterCount (ktDist τ σ) 1 = 1 := by rw [hkt]; decide
  refine ⟨hT_c, τ, σ, hkt, hcnt, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · exact approxTensorNetwork_exact_of_fullRank _ τ σ _
      (fun _ st ↦ .leaf st.1 2 st.snd) .comb 2 1 ⟨2, !![3, 1; 4, 2]⟩
      (fun _ ↦ by simp)
      (fun _ ↦ by simp)
  · simp only [partitionedContract_node, partitionedContract_leaf]
    exact approxTensorNetwork_exact_of_fullRank _ τ (algMinKdt hT_c τ) _
      (fun _ st ↦ .leaf st.1 1 st.snd) .comb 2 1 ⟨1, !![5]⟩
      (fun _ ↦ by simp)
      (fun _ ↦ by simp)

end ConcreteWitness

end Papers.arxiv_2406_09769
