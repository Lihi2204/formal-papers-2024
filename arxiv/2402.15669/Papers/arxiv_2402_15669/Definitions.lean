module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic API for Graph Laplacian Ratios

Core definitions, canonical-carrier bridges, and structural API for the formalization of
T. Wu, X. Dong, H.-J. Lai, and X. Zeng, *Solution to an open problem on Laplacian ratio*
(`arXiv:2402.15669v1`, CC BY 4.0), proved unconditionally under standard Lean axioms.

## Main declarations

* `degreeProd`, `laplacianRatio`, `Iso.degreeProd_eq`, `Iso.laplacianRatio_eq`: degree product
  `PD(G)` and Laplacian ratio `π(G) = per L(G) / PD(G)` on finite simple graphs.
* `lapMinor`, `lapMinorPerm`, `lapMinorPerm_empty`, `lapMinorPerm_congr`: principal submatrix
  `L_S(G)` and its permanent over an arbitrary commutative ring.
* `matchingDegreeProd`, `laplacianRatioK`: matching weight `d_G(μ)` and `k`-matching sum
  `π_k(G)` built on `SimpleGraph.matchingFinsets`.
* `IsCycleSubgraph`, `cycleSubgraphsThroughVertex`, `cycleSubgraphsThroughEdge`: undirected
  cycle subgraphs through a vertex or edge (empty for trees).
* `graftTree`, `attachLeaves`, `doubleStarGraph`, `broomGraph`, `card_broomGraph_vertex`,
  `qMatrix`, `thm1LowerBound`: canonical constructions (`B(n,k)`, `DS(p,q)`, `Q_k`, and Theorem 1.1
  lower bound).

## Source correspondence

* Section 1 (`lines 72-112`): `degreeProd`, `laplacianRatio`, `doubleStarGraph`, `broomGraph`,
  `thm1LowerBound`.
* Section 2 (`lines 126-130, 202, 263-274, 285-288, 670-675`): `lapMinor`, `lapMinorPerm`,
  `IsCycleSubgraph`, `cycleSubgraphsThroughVertex`, `cycleSubgraphsThroughEdge`,
  `matchingDegreeProd`, `laplacianRatioK`, `graftTree`, `attachLeaves`, `qMatrix`.

## Formalization Notes

In Lemma 2.11 (`line 671`), the matrix `Q_k` is defined in the source as obtained from
`L(P_{n+1})` by deleting row 1 and column 1, which is a typographical slip for `L(P_{k+1})`.
We define `qMatrix k` from `pathGraph (k + 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Matrix Finset

/-! ### 1. Degree Product, Laplacian Ratio, and Principal Submatrices -/

section LaplacianRatioDefs

variable {V W : Type*}

/-- The product of vertex degrees `PD(G) = ∏ v, d_G(v)` of a finite simple graph. -/
noncomputable def degreeProd [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact ∏ v : V, G.degree v

lemma degreeProd_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeProd G = ∏ v : V, G.degree v := by
  classical
  simp only [degreeProd]
  exact Finset.prod_congr rfl fun v _ ↦ by convert rfl

/-- Every vertex of a nontrivial finite tree has positive degree, hence `0 < degreeProd T`. -/
theorem degreeProd_pos_of_isTree [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) : 0 < degreeProd T := by
  classical
  rw [degreeProd_def]
  refine Finset.prod_pos fun v _ ↦ ?_
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    rw [SimpleGraph.degree_pos_iff_exists_adj]
    exact ⟨u, hadj⟩

/-- Graph isomorphism preserves `degreeProd`. -/
theorem Iso.degreeProd_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : degreeProd G = degreeProd H := by
  classical
  rw [degreeProd_def, degreeProd_def]
  exact Fintype.prod_equiv e.toEquiv _ _ fun v ↦ (e.degree_eq v).symm

/-- The Laplacian ratio `π(G) = per L(G) / PD(G)` of a finite simple graph. -/
noncomputable def laplacianRatio [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact (G.lapMatrix ℝ).permanent / (degreeProd G : ℝ)

lemma laplacianRatio_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacianRatio G = (G.lapMatrix ℝ).permanent / (degreeProd G : ℝ) := by
  classical
  simp only [laplacianRatio]
  rw [degreeProd_def]
  convert rfl

/-- Graph isomorphism preserves the Laplacian matrix permanent over any commutative ring. -/
theorem Iso.permanent_lapMatrix_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (R : Type*) [CommRing R] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    (G.lapMatrix R).permanent = (H.lapMatrix R).permanent := by
  have hsub : G.lapMatrix R = (H.lapMatrix R).submatrix e.toEquiv e.toEquiv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, e.degree_eq]
    · have hij' : e i ≠ e j := e.injective.ne hij
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij, hij',
        e.map_adj_iff]
  rw [hsub]
  simp only [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.permCongr e.toEquiv) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e.toEquiv _ _ fun i ↦ ?_
  simp only [Matrix.submatrix_apply, Equiv.permCongr_apply, RelIso.coe_fn_toEquiv]
  congr 3
  exact (e.symm_apply_apply i).symm

/-- Graph isomorphism preserves the Laplacian ratio `π(G)`. -/
theorem Iso.laplacianRatio_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : laplacianRatio G = laplacianRatio H := by
  classical
  rw [laplacianRatio_def, laplacianRatio_def, Iso.permanent_lapMatrix_eq ℝ e,
    Iso.degreeProd_eq e]

/-- Principal submatrix `L_S(G)` obtained from `L(G)` by deleting rows and columns in `S`. -/
noncomputable def lapMinor [Fintype V] (R : Type*) [AddGroupWithOne R]
    (G : SimpleGraph V) (S : Set V) : Matrix {x : V // x ∉ S} {x : V // x ∉ S} R := by
  classical exact (G.lapMatrix R).submatrix Subtype.val Subtype.val

lemma lapMinor_apply [Fintype V] [DecidableEq V] (R : Type*) [AddGroupWithOne R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (x y : {x : V // x ∉ S}) :
    lapMinor R G S x y = G.lapMatrix R x.1 y.1 := by
  classical
  simp only [lapMinor, Matrix.submatrix_apply]
  congr

/-- The permanent of the principal submatrix `L_S(G)` without typeclass diamond issues. -/
noncomputable def lapMinorPerm [Fintype V] (R : Type*) [CommRing R]
    (G : SimpleGraph V) (S : Set V) : R := by
  classical exact (lapMinor R G S).permanent

lemma lapMinorPerm_eq_permanent [Fintype V] (R : Type*) [CommRing R]
    (G : SimpleGraph V) (S : Set V)
    [Fintype {x : V // x ∉ S}] [DecidableEq {x : V // x ∉ S}] :
    lapMinorPerm R G S = (lapMinor R G S).permanent := by
  classical
  simp only [lapMinorPerm]
  convert rfl

/-- Replacing `S` with an equal set preserves `lapMinorPerm`. -/
theorem lapMinorPerm_congr [Fintype V] (R : Type*) [CommRing R]
    (G : SimpleGraph V) {S T : Set V} (h : S = T) :
    lapMinorPerm R G S = lapMinorPerm R G T := by
  subst h; rfl

/-- Deleting no vertices gives `per L_∅(G) = per L(G)`. -/
@[simp]
theorem lapMinorPerm_empty [Fintype V] [DecidableEq V] (R : Type*) [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapMinorPerm R G ∅ = (G.lapMatrix R).permanent := by
  classical
  rw [lapMinorPerm_eq_permanent]
  let e : {x : V // x ∉ (∅ : Set V)} ≃ V :=
    ⟨Subtype.val, fun x ↦ ⟨x, Set.notMem_empty x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp only [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  rw [lapMinor_apply]
  simp [e, Equiv.permCongr_apply]

/-- Deleting all vertices gives `per L_univ(G) = 1`. -/
@[simp]
theorem lapMinorPerm_univ [Fintype V] (R : Type*) [CommRing R] (G : SimpleGraph V) :
    lapMinorPerm R G Set.univ = 1 := by
  classical
  rw [lapMinorPerm_eq_permanent]
  have : IsEmpty {x : V // x ∉ (Set.univ : Set V)} := ⟨fun x ↦ x.2 (Set.mem_univ x.1)⟩
  exact Matrix.permanent_isEmpty

/-- Permuting/relabeling vertices via a graph isomorphism preserves `lapMinorPerm`. -/
theorem Iso.lapMinorPerm_eq [Fintype V] [Fintype W] (R : Type*) [CommRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    lapMinorPerm R G S = lapMinorPerm R H (e '' S) := by
  classical
  rw [lapMinorPerm_eq_permanent, lapMinorPerm_eq_permanent]
  let φ : {x : V // x ∉ S} ≃ {y : W // y ∉ e '' S} :=
    { toFun := fun x ↦ ⟨e x.1, by rintro ⟨a, ha, h⟩; exact x.2 (e.injective h ▸ ha)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 ⟨e.symm y.1, h, e.apply_symm_apply y.1⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  simp only [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.permCongr φ) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv φ _ _ fun x ↦ ?_
  rw [lapMinor_apply, lapMinor_apply]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, φ]
  by_cases h : σ x = x
  · simp [h, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, e.degree_eq]
  · have hne : (σ x).1 ≠ x.1 := fun h1 ↦ h (Subtype.ext h1)
    have hne' : e (σ x).1 ≠ e x.1 := e.injective.ne hne
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hne, hne',
      e.map_adj_iff]

end LaplacianRatioDefs

/-! ### 2. Matchings and Degree-Weighted Matching Sums -/

section MatchingWeights

variable {V W : Type*}

/-- Degree product `d_G(μ) = ∏_{uv ∈ μ} d_G(u) d_G(v)` of a matching `μ` (equals `1` for `∅`). -/
noncomputable def matchingDegreeProd [Fintype V] (G : SimpleGraph V)
    (μ : Finset (Sym2 V)) : ℕ := by
  classical
  exact ∏ e ∈ μ, Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ mul_comm _ _⟩ e

lemma matchingDegreeProd_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Finset (Sym2 V)) :
    matchingDegreeProd G μ =
      ∏ e ∈ μ, Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  simp only [matchingDegreeProd]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e with | h u v =>
  simp only [Sym2.lift_mk]
  convert rfl

@[simp]
lemma matchingDegreeProd_empty [Fintype V] (G : SimpleGraph V) :
    matchingDegreeProd G ∅ = 1 := by
  classical simp [matchingDegreeProd]

lemma matchingDegreeProd_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    matchingDegreeProd G {s(u, v)} = G.degree u * G.degree v := by
  rw [matchingDegreeProd_def, Finset.prod_singleton, Sym2.lift_mk]

lemma matchingDegreeProd_insert [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {e : Sym2 V} {μ : Finset (Sym2 V)} (he : e ∉ μ) :
    matchingDegreeProd G (insert e μ) =
      matchingDegreeProd G {e} * matchingDegreeProd G μ := by
  classical
  rw [matchingDegreeProd_def, Finset.prod_insert he, matchingDegreeProd_def,
    matchingDegreeProd_def, Finset.prod_singleton]

/-- Every edge in a matching connects vertices of positive degree,
so `0 < matchingDegreeProd G μ`. -/
theorem matchingDegreeProd_pos [Fintype V] {G : SimpleGraph V}
    {μ : Finset (Sym2 V)} (hμ : G.IsMatchingSet (μ : Set (Sym2 V))) :
    0 < matchingDegreeProd G μ := by
  classical
  rw [matchingDegreeProd_def]
  refine Finset.prod_pos fun e he ↦ ?_
  have heG : e ∈ G.edgeSet := hμ.1 (Finset.mem_coe.mpr he)
  induction e with | h u v =>
  rw [SimpleGraph.mem_edgeSet] at heG
  rw [Sym2.lift_mk]
  have hu : 0 < G.degree u := by rw [SimpleGraph.degree_pos_iff_exists_adj]; exact ⟨v, heG⟩
  have hv : 0 < G.degree v := by rw [SimpleGraph.degree_pos_iff_exists_adj]; exact ⟨u, heG.symm⟩
  exact Nat.mul_pos hu hv

/-- The `k`-matching term `π_k(G) = ∑_{μ ∈ G_k(G)} 1 / d_G(μ)` in Brualdi–Goldwasser's sum. -/
noncomputable def laplacianRatioK [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ := by
  classical
  exact ∑ μ ∈ G.matchingFinsets.filter (fun μ ↦ μ.card = k),
    (1 : ℝ) / (matchingDegreeProd G μ : ℝ)

lemma laplacianRatioK_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    laplacianRatioK G k = by
      classical
      exact ∑ μ ∈ G.matchingFinsets.filter (fun μ ↦ μ.card = k),
        (1 : ℝ) / (matchingDegreeProd G μ : ℝ) := rfl

@[simp]
lemma laplacianRatioK_zero [Fintype V] (G : SimpleGraph V) :
    laplacianRatioK G 0 = 1 := by
  classical
  have hfilt : G.matchingFinsets.filter (fun μ ↦ μ.card = 0) = {∅} := by
    ext μ
    simp only [Finset.mem_filter, mem_matchingFinsets, Finset.card_eq_zero, Finset.mem_singleton]
    refine ⟨fun h ↦ h.2, fun h ↦ ?_⟩
    subst h
    exact ⟨⟨by simp, by simp⟩, rfl⟩
  rw [laplacianRatioK_def, hfilt, Finset.sum_singleton, matchingDegreeProd_empty]
  norm_num

lemma laplacianRatioK_nonneg [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ laplacianRatioK G k := by
  classical
  rw [laplacianRatioK_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Graph isomorphism preserves `matchingDegreeProd` on mapped matchings. -/
theorem Iso.matchingDegreeProd_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (μ : Finset (Sym2 V)) :
    matchingDegreeProd H (μ.map e.toEquiv.toEmbedding.sym2Map) = matchingDegreeProd G μ := by
  classical
  rw [matchingDegreeProd_def, matchingDegreeProd_def, Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  induction x with | h u v =>
  simp [e.degree_eq]

/-- Graph isomorphism preserves `laplacianRatioK G k`. -/
theorem Iso.laplacianRatioK_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : laplacianRatioK G k = laplacianRatioK H k := by
  classical
  simp only [laplacianRatioK_def]
  refine Finset.sum_bij (fun μ _ ↦ μ.map e.toEquiv.toEmbedding.sym2Map) ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, mem_matchingFinsets] at hμ ⊢
    refine ⟨?_, by rw [Finset.card_map, hμ.2]⟩
    simpa [Finset.coe_map] using (e.isMatchingSet_image_iff (μ : Set (Sym2 V))).mpr hμ.1
  · intro μ₁ _ μ₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding.sym2Map h
  · intro ν hν
    simp only [Finset.mem_filter, mem_matchingFinsets] at hν
    refine ⟨ν.map e.symm.toEquiv.toEmbedding.sym2Map, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_matchingFinsets, Finset.card_map]
      refine ⟨?_, hν.2⟩
      simpa [Finset.coe_map] using (e.symm.isMatchingSet_image_iff (ν : Set (Sym2 W))).mpr hν.1
    · rw [Finset.map_map]; ext x; simp [Sym2.map_map]
  · intro μ _
    rw [Iso.matchingDegreeProd_map e μ]

end MatchingWeights

/-! ### 3. Undirected Cycle Subgraphs -/

section CycleSubgraphs

variable {V : Type*}

/-- An undirected simple cycle subgraph `C ≤ G`: nonempty, connected, and 2-regular on `C.verts`.
Every such finite subgraph has `|V(C)| ≥ 3` and is isomorphic to `cycleGraph |V(C)|`. -/
def IsCycleSubgraph (G : SimpleGraph V) (C : G.Subgraph) : Prop :=
  C.verts.Nonempty ∧ C.coe.Connected ∧ ∀ x : C.verts, (C.coe.neighborSet x).ncard = 2

lemma isCycleSubgraph_def (G : SimpleGraph V) (C : G.Subgraph) :
    IsCycleSubgraph G C =
      (C.verts.Nonempty ∧ C.coe.Connected ∧ ∀ x : C.verts, (C.coe.neighborSet x).ncard = 2) :=
  rfl

lemma IsCycleSubgraph.nonempty {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) : C.verts.Nonempty := hC.1

lemma IsCycleSubgraph.connected {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) : C.coe.Connected := hC.2.1

lemma IsCycleSubgraph.ncard_neighborSet_eq_two {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) (x : C.verts) : (C.coe.neighborSet x).ncard = 2 := hC.2.2 x

lemma IsCycleSubgraph.degree_eq_two {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) [Fintype C.verts] [DecidableRel C.coe.Adj] (x : C.verts) :
    C.coe.degree x = 2 := by
  rw [← ncard_neighborSet]
  exact hC.ncard_neighborSet_eq_two x

/-- Every cycle subgraph on a finite graph has at least `3` vertices. -/
theorem IsCycleSubgraph.three_le_ncard [Finite V] {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsCycleSubgraph G C) : 3 ≤ C.verts.ncard := by
  classical
  let _ : Fintype C.verts := Fintype.ofFinite C.verts
  obtain ⟨x, hx⟩ := hC.nonempty
  have hdeg : C.coe.degree ⟨x, hx⟩ = 2 := by
    rw [← ncard_neighborSet]
    exact hC.ncard_neighborSet_eq_two ⟨x, hx⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have hle : (C.coe.neighborFinset ⟨x, hx⟩).card + 1 ≤ Fintype.card C.verts := by
    have hsub : insert ⟨x, hx⟩ (C.coe.neighborFinset ⟨x, hx⟩) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot : (⟨x, hx⟩ : C.verts) ∉ C.coe.neighborFinset ⟨x, hx⟩ := by simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_univ] at hcard
    exact hcard
  have hnc : Fintype.card C.verts = C.verts.ncard :=
    (Nat.card_eq_fintype_card (α := C.verts)).symm.trans (Nat.card_coe_set_eq C.verts)
  omega

/-- A finite acyclic graph contains no cycle subgraphs. -/
theorem IsAcyclic.not_isCycleSubgraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (C : G.Subgraph) : ¬ IsCycleSubgraph G C := by
  classical
  intro hC
  let _ : Fintype C.verts := Fintype.ofFinite C.verts
  have htree : C.coe.IsTree := ⟨hC.connected, hG.subgraph C⟩
  have h3 := hC.three_le_ncard
  have : Nontrivial C.verts := by
    have hnc : Fintype.card C.verts = C.verts.ncard :=
      (Nat.card_eq_fintype_card (α := C.verts)).symm.trans (Nat.card_coe_set_eq C.verts)
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := htree.exists_vert_degree_one_of_nontrivial
  have h2 := hC.degree_eq_two x
  omega

/-- The finset of cycle subgraphs of `G` containing vertex `v`. -/
noncomputable def cycleSubgraphsThroughVertex [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset G.Subgraph := by
  classical exact Finset.univ.filter fun C ↦ IsCycleSubgraph G C ∧ v ∈ C.verts

lemma mem_cycleSubgraphsThroughVertex [Fintype V] {G : SimpleGraph V} {v : V} {C : G.Subgraph} :
    C ∈ cycleSubgraphsThroughVertex G v ↔ IsCycleSubgraph G C ∧ v ∈ C.verts := by
  classical simp [cycleSubgraphsThroughVertex]

/-- The finset of cycle subgraphs of `G` containing edge `s(u, v)`. -/
noncomputable def cycleSubgraphsThroughEdge [Fintype V] (G : SimpleGraph V) (u v : V) :
    Finset G.Subgraph := by
  classical exact Finset.univ.filter fun C ↦ IsCycleSubgraph G C ∧ C.Adj u v

lemma mem_cycleSubgraphsThroughEdge [Fintype V] {G : SimpleGraph V} {u v : V} {C : G.Subgraph} :
    C ∈ cycleSubgraphsThroughEdge G u v ↔ IsCycleSubgraph G C ∧ C.Adj u v := by
  classical simp [cycleSubgraphsThroughEdge]

@[simp]
theorem IsAcyclic.cycleSubgraphsThroughVertex_eq_empty [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (v : V) : cycleSubgraphsThroughVertex G v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  exact IsAcyclic.not_isCycleSubgraph hG C (mem_cycleSubgraphsThroughVertex.mp hC).1

@[simp]
theorem IsAcyclic.cycleSubgraphsThroughEdge_eq_empty [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (u v : V) : cycleSubgraphsThroughEdge G u v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  exact IsAcyclic.not_isCycleSubgraph hG C (mem_cycleSubgraphsThroughEdge.mp hC).1

end CycleSubgraphs

/-! ### 4. Grafted Trees, Pendant-Leaf Attachments, Double Stars, Brooms, and `Q_k` -/

section Constructions

variable {V₁ V₂ : Type*}

/-- Join disjoint graphs `H` and `T₂` by a single bridge edge linking `u ∈ V(H)` to `v ∈ V(T₂)`
(`G₁` in Lemma 2.8). -/
def graftTree (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inr x, .inr y => T₂.Adj x y
    | .inl x, .inr y => x = u ∧ y = v
    | .inr x, .inl y => x = v ∧ y = u
  symm := ⟨fun x y h ↦ by rcases x with x | x <;> rcases y with y | y <;> simp_all [Adj.symm]⟩
  loopless := ⟨fun x h ↦ by rcases x with x | x <;> simp_all⟩

@[simp, grind =] lemma graftTree_adj_inl_inl (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (x y : V₁) :
    (graftTree H T₂ u v).Adj (.inl x) (.inl y) ↔ H.Adj x y := Iff.rfl

@[simp, grind =] lemma graftTree_adj_inr_inr (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (x y : V₂) :
    (graftTree H T₂ u v).Adj (.inr x) (.inr y) ↔ T₂.Adj x y := Iff.rfl

@[simp, grind =] lemma graftTree_adj_inl_inr (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (x : V₁) (y : V₂) :
    (graftTree H T₂ u v).Adj (.inl x) (.inr y) ↔ x = u ∧ y = v := Iff.rfl

@[simp, grind =] lemma graftTree_adj_inr_inl (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (x : V₂) (y : V₁) :
    (graftTree H T₂ u v).Adj (.inr x) (.inl y) ↔ x = v ∧ y = u := Iff.rfl

instance instDecidableRelGraftTreeAdj (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel H.Adj] [DecidableRel T₂.Adj]
    (u : V₁) (v : V₂) : DecidableRel (graftTree H T₂ u v).Adj
  | .inl _, .inl _ => inferInstanceAs <| Decidable (H.Adj _ _)
  | .inr _, .inr _ => inferInstanceAs <| Decidable (T₂.Adj _ _)
  | .inl _, .inr _ => inferInstanceAs <| Decidable (_ ∧ _)
  | .inr _, .inl _ => inferInstanceAs <| Decidable (_ ∧ _)

/-- Grafting two trees along an edge yields a tree. -/
theorem isTree_graftTree {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hH : H.IsTree) (hT : T₂.IsTree) (u : V₁) (v : V₂) :
    (graftTree H T₂ u v).IsTree := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨.inl u⟩
  have hreach₁ : ∀ x : V₁, (graftTree H T₂ u v).Reachable (.inl x) (.inl u) := fun x ↦ by
    obtain ⟨w⟩ := hH.connected x u
    exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
  have hreach₂ : ∀ y : V₂, (graftTree H T₂ u v).Reachable (.inr y) (.inl u) := fun y ↦ by
    obtain ⟨w⟩ := hT.connected y v
    have hw : (graftTree H T₂ u v).Reachable (.inr y) (.inr v) := ⟨w.map ⟨Sum.inr, fun h ↦ h⟩⟩
    have hbr : (graftTree H T₂ u v).Adj (.inr v) (.inl u) := ⟨rfl, rfl⟩
    exact hw.trans hbr.reachable
  have hconn : (graftTree H T₂ u v).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    rcases a with x | y <;> rcases b with x' | y'
    · exact (hreach₁ x).trans (hreach₁ x').symm
    · exact (hreach₁ x).trans (hreach₂ y').symm
    · exact (hreach₂ y).trans (hreach₁ x').symm
    · exact (hreach₂ y).trans (hreach₂ y').symm
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | x <;> rcases b with y | y
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hab
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ (isBridge_iff.mp hbr) ?_
    have hproj : ∀ {c d : V₁ ⊕ V₂},
        ((graftTree H T₂ u v).deleteEdges {s(Sum.inl x, Sum.inl y)}).Walk c d →
        (H.deleteEdges {s(x, y)}).Reachable (Sum.elim id (fun _ ↦ u) c)
          (Sum.elim id (fun _ ↦ u) d) := fun q ↦ by
      induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with a₁ | _ <;> rcases p₂ with a₂ | _
        · have hne : s(a₁, a₂) ∉ ({s(x, y)} : Set (Sym2 V₁)) := fun he ↦ h2 <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at he ⊢
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hadj : (H.deleteEdges {s(x, y)}).Adj a₁ a₂ := deleteEdges_adj.mpr ⟨h1, hne⟩
          exact hadj.reachable.trans ih
        · obtain ⟨rfl, _⟩ := h1; exact ih
        · obtain ⟨_, rfl⟩ := h1; exact ih
        · exact ih
    exact hproj w
  · obtain ⟨hx, hy⟩ := hab
    subst x y
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
    have hside : ∀ {c d : V₁ ⊕ V₂},
        ((graftTree H T₂ u v).deleteEdges {s(Sum.inl u, Sum.inr v)}).Walk c d →
        c.isLeft = d.isLeft := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with a₁ | b₁ <;> rcases p₂ with a₂ | b₂
        · exact ih
        · obtain ⟨ha, hb⟩ := h1; subst a₁ b₂; exact absurd rfl h2
        · obtain ⟨hb, ha⟩ := h1; subst b₁ a₂; exact absurd Sym2.eq_swap h2
        · exact ih
    have h := hside w
    simp at h
  · obtain ⟨hx, hy⟩ := hab
    subst x y
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
    have hside : ∀ {c d : V₁ ⊕ V₂},
        ((graftTree H T₂ u v).deleteEdges {s(Sum.inr v, Sum.inl u)}).Walk c d →
        c.isLeft = d.isLeft := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with a₁ | b₁ <;> rcases p₂ with a₂ | b₂
        · exact ih
        · obtain ⟨ha, hb⟩ := h1; subst a₁ b₂; exact absurd Sym2.eq_swap h2
        · obtain ⟨hb, ha⟩ := h1; subst b₁ a₂; exact absurd rfl h2
        · exact ih
    have h := hside w
    simp at h
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ (isBridge_iff.mp hbr) ?_
    have hproj : ∀ {c d : V₁ ⊕ V₂},
        ((graftTree H T₂ u v).deleteEdges {s(Sum.inr x, Sum.inr y)}).Walk c d →
        (T₂.deleteEdges {s(x, y)}).Reachable (Sum.elim (fun _ ↦ v) id c)
          (Sum.elim (fun _ ↦ v) id d) := fun q ↦ by
      induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with _ | b₁ <;> rcases p₂ with _ | b₂
        · exact ih
        · obtain ⟨_, rfl⟩ := h1; exact ih
        · obtain ⟨rfl, _⟩ := h1; exact ih
        · have hne : s(b₁, b₂) ∉ ({s(x, y)} : Set (Sym2 V₂)) := fun he ↦ h2 <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at he ⊢
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hadj : (T₂.deleteEdges {s(x, y)}).Adj b₁ b₂ := deleteEdges_adj.mpr ⟨h1, hne⟩
          exact hadj.reachable.trans ih
    exact hproj w

/-- Attach `r` pendant leaves directly to vertex `u` of `H` (`G₂` in Lemma 2.8, and leaf-attachment
steps in Lemma 2.9). -/
def attachLeaves (H : SimpleGraph V₁) (u : V₁) (r : ℕ) : SimpleGraph (V₁ ⊕ Fin r) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inl x, .inr _ => x = u
    | .inr _, .inl y => y = u
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by rcases x with x | x <;> rcases y with y | y <;> simp_all [Adj.symm]⟩
  loopless := ⟨fun x h ↦ by rcases x with x | x <;> simp_all⟩

@[simp, grind =] lemma attachLeaves_adj_inl_inl (H : SimpleGraph V₁) (u : V₁) (r : ℕ)
    (x y : V₁) : (attachLeaves H u r).Adj (.inl x) (.inl y) ↔ H.Adj x y := Iff.rfl

@[simp, grind =] lemma attachLeaves_adj_inl_inr (H : SimpleGraph V₁) (u : V₁) (r : ℕ)
    (x : V₁) (k : Fin r) : (attachLeaves H u r).Adj (.inl x) (.inr k) ↔ x = u := Iff.rfl

@[simp, grind =] lemma attachLeaves_adj_inr_inl (H : SimpleGraph V₁) (u : V₁) (r : ℕ)
    (k : Fin r) (y : V₁) : (attachLeaves H u r).Adj (.inr k) (.inl y) ↔ y = u := Iff.rfl

@[simp, grind =] lemma attachLeaves_adj_inr_inr (H : SimpleGraph V₁) (u : V₁) (r : ℕ)
    (k l : Fin r) : (attachLeaves H u r).Adj (.inr k) (.inr l) ↔ False := Iff.rfl

instance instDecidableRelAttachLeavesAdj (H : SimpleGraph V₁) [DecidableEq V₁]
    [DecidableRel H.Adj] (u : V₁) (r : ℕ) : DecidableRel (attachLeaves H u r).Adj
  | .inl _, .inl _ => inferInstanceAs <| Decidable (H.Adj _ _)
  | .inl _, .inr _ => inferInstanceAs <| Decidable (_ = u)
  | .inr _, .inl _ => inferInstanceAs <| Decidable (_ = u)
  | .inr _, .inr _ => isFalse False.elim

/-- Attaching `r` pendant leaves to any vertex of a tree yields a tree. -/
theorem isTree_attachLeaves {H : SimpleGraph V₁} (hH : H.IsTree) (u : V₁) (r : ℕ) :
    (attachLeaves H u r).IsTree := by
  have : Nonempty (V₁ ⊕ Fin r) := ⟨.inl u⟩
  have hreach : ∀ a : V₁ ⊕ Fin r, (attachLeaves H u r).Reachable a (.inl u)
    | .inl x => by obtain ⟨w⟩ := hH.connected x u; exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
    | .inr k => (by simp : (attachLeaves H u r).Adj (.inr k) (.inl u)).reachable
  refine ⟨⟨fun a b ↦ (hreach a).trans (hreach b).symm⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | k <;> rcases b with y | l
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hab
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ (isBridge_iff.mp hbr) ?_
    have hproj : ∀ {c d : V₁ ⊕ Fin r},
        ((attachLeaves H u r).deleteEdges {s(Sum.inl x, Sum.inl y)}).Walk c d →
        (H.deleteEdges {s(x, y)}).Reachable (Sum.elim id (fun _ ↦ u) c)
          (Sum.elim id (fun _ ↦ u) d) := fun q ↦ by
      induction q with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        rcases p₁ with a₁ | _ <;> rcases p₂ with a₂ | _
        · have hne : s(a₁, a₂) ∉ ({s(x, y)} : Set (Sym2 V₁)) := fun he ↦ h2 <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at he ⊢
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hadj : (H.deleteEdges {s(x, y)}).Adj a₁ a₂ := deleteEdges_adj.mpr ⟨h1, hne⟩
          exact hadj.reachable.trans ih
        · have h1' : a₁ = u := h1; subst a₁; exact ih
        · have h1' : a₂ = u := h1; subst a₂; exact ih
        · exact False.elim h1
    exact hproj w
  · have hxu : x = u := hab
    subst x
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
    have hne : ∀ {c d : V₁ ⊕ Fin r},
        ((attachLeaves H u r).deleteEdges {s(Sum.inl u, Sum.inr l)}).Walk c d →
        d = .inr l → c = .inr l := fun q hd ↦ by
      induction q with
      | nil => exact hd
      | @cons p₁ p₂ _ hstep _ ih =>
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        have hp₂ : p₂ = .inr l := ih hd
        subst hp₂
        rcases p₁ with a₁ | k₁
        · have h1' : a₁ = u := h1; subst a₁; exact absurd rfl h2
        · exact False.elim h1
    exact absurd (hne w rfl) Sum.inl_ne_inr
  · have hyu : y = u := hab
    subst y
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
    have hne : ∀ {c d : V₁ ⊕ Fin r},
        ((attachLeaves H u r).deleteEdges {s(Sum.inr k, Sum.inl u)}).Walk c d →
        c = .inr k → d = .inr k := fun q hc ↦ by
      induction q with
      | nil => exact hc
      | @cons p₁ p₂ _ hstep q' ih =>
        subst hc
        obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hstep
        rcases p₂ with a₂ | l₂
        · have h1' : a₂ = u := h1; subst a₂; exact absurd rfl h2
        · exact False.elim h1
    exact absurd (hne w rfl) Sum.inl_ne_inr
  · exact False.elim hab

/-- Degrees in `attachLeaves H u r`: leaves have degree `1`, `u` gains `r`, others unchanged. -/
theorem degree_attachLeaves_inr [Fintype V₁] [DecidableEq V₁] (H : SimpleGraph V₁)
    [DecidableRel H.Adj] (u : V₁) (r : ℕ) (k : Fin r) :
    (attachLeaves H u r).degree (.inr k) = 1 := by
  have hset : (attachLeaves H u r).neighborFinset (.inr k) = {.inl u} := by
    ext (x | l) <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]

theorem degree_attachLeaves_inl_of_ne [Fintype V₁] [DecidableEq V₁] (H : SimpleGraph V₁)
    [DecidableRel H.Adj] {u x : V₁} (hxu : x ≠ u) (r : ℕ) :
    (attachLeaves H u r).degree (.inl x) = H.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ match a with | .inl y => y | .inr _ => u) ?_ ?_ ?_
  · rintro (y | k) hy
    · simpa [mem_neighborFinset] using hy
    · simp [mem_neighborFinset, hxu] at hy
  · rintro (y₁ | k₁) hy₁ (y₂ | k₂) hy₂ heq
    · exact congrArg Sum.inl heq
    · simp [mem_neighborFinset, hxu] at hy₂
    · simp [mem_neighborFinset, hxu] at hy₁
    · simp [mem_neighborFinset, hxu] at hy₁
  · intro y hy
    exact ⟨.inl y, by simpa [mem_neighborFinset] using hy, rfl⟩

theorem degree_attachLeaves_inl_self [Fintype V₁] [DecidableEq V₁] (H : SimpleGraph V₁)
    [DecidableRel H.Adj] (u : V₁) (r : ℕ) :
    (attachLeaves H u r).degree (.inl u) = H.degree u + r := by
  classical
  have hset : (attachLeaves H u r).neighborFinset (.inl u) =
      (H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin r)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (x | k) <;> simp [mem_neighborFinset]
  have hdisj : Disjoint ((H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (Fin r)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree, Finset.card_univ,
    Fintype.card_fin]

/-- Double-star `DS(p, q)` on `p + q` vertices (`p, q ≥ 1`), obtained by joining centers of
`S_p` and `S_q`: coincides with `SimpleGraph.doubleStar (p - 1) (q - 1)` from `PaperLib`. -/
def doubleStarGraph (p q : ℕ) : SimpleGraph (Option (Fin (p - 1)) ⊕ Option (Fin (q - 1))) :=
  SimpleGraph.doubleStar (p - 1) (q - 1)

/-- The broom graph `B(n, k)` obtained by attaching `n - k` pendant leaves to endvertex `0` of
`pathGraph k`. On `Fin k ⊕ Fin (n - k)` (total order `n` when `k ≤ n`). -/
def broomGraph (n k : ℕ) : SimpleGraph (Fin k ⊕ Fin (n - k)) where
  Adj
    | .inl i, .inl j => (pathGraph k).Adj i j
    | .inl i, .inr _ => i.val = 0
    | .inr _, .inl j => j.val = 0
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | _ <;> rcases y with j | _ <;> simp_all [Adj.symm]⟩
  loopless := ⟨fun x h ↦ by rcases x with i | _ <;> simp_all⟩

@[simp, grind =] lemma broomGraph_adj_inl_inl (n k : ℕ) (i j : Fin k) :
    (broomGraph n k).Adj (.inl i) (.inl j) ↔ (pathGraph k).Adj i j := Iff.rfl

@[simp, grind =] lemma broomGraph_adj_inl_inr (n k : ℕ) (i : Fin k) (l : Fin (n - k)) :
    (broomGraph n k).Adj (.inl i) (.inr l) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] lemma broomGraph_adj_inr_inl (n k : ℕ) (l : Fin (n - k)) (j : Fin k) :
    (broomGraph n k).Adj (.inr l) (.inl j) ↔ j.val = 0 := Iff.rfl

@[simp, grind =] lemma broomGraph_adj_inr_inr (n k : ℕ) (l₁ l₂ : Fin (n - k)) :
    (broomGraph n k).Adj (.inr l₁) (.inr l₂) ↔ False := Iff.rfl

instance instDecidableRelBroomGraphAdj (n k : ℕ) : DecidableRel (broomGraph n k).Adj
  | .inl _, .inl _ => inferInstanceAs <| Decidable ((pathGraph k).Adj _ _)
  | .inl _, .inr _ => inferInstanceAs <| Decidable (_ = 0)
  | .inr _, .inl _ => inferInstanceAs <| Decidable (_ = 0)
  | .inr _, .inr _ => isFalse False.elim

/-- `broomGraph n k` equals `attachLeaves (pathGraph k) ⟨0, hk⟩ (n - k)` for `0 < k`. -/
theorem broomGraph_eq_attachLeaves {n k : ℕ} (hk : 0 < k) :
    broomGraph n k = attachLeaves (pathGraph k) ⟨0, hk⟩ (n - k) := by
  ext (i | l₁) (j | l₂) <;> simp [Fin.ext_iff]

/-- For `1 ≤ k`, `broomGraph n k` is isomorphic to `SimpleGraph.caterpillarGraph` with `n - k`
leaves at spine index `0` and `0` leaves elsewhere. -/
def broomGraphIsoCaterpillar (n k : ℕ) (hk : 0 < k) :
    broomGraph n k ≃g
      SimpleGraph.caterpillarGraph (fun i : Fin k ↦ if i.val = 0 then n - k else 0) where
  toFun
    | .inl i => .inl i
    | .inr l => .inr ⟨⟨0, hk⟩, by simpa using l⟩
  invFun
    | .inl i => .inl i
    | .inr ⟨i, l⟩ => .inr (by
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceIte] at l; exact l
        · simp only [hi, ↓reduceIte] at l; exact Fin.elim0 l)
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨i, l⟩ => by
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
        subst hi0
        rfl
      · simp only [hi, ↓reduceIte] at l
        exact Fin.elim0 l
  map_rel_iff' := by
    rintro (i | l₁) (j | l₂)
    · simp
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff, eq_comm]
    · simp

/-- For `1 ≤ k`, `broomGraph n k` is a tree. -/
theorem isTree_broomGraph {n k : ℕ} (hk : 1 ≤ k) : (broomGraph n k).IsTree := by
  rw [broomGraph_eq_attachLeaves hk]
  exact isTree_attachLeaves (isTree_pathGraph.mpr (by omega)) ⟨0, hk⟩ (n - k)

/-- For `k ≤ n`, `broomGraph n k` has exactly `n` vertices. -/
theorem card_broomGraph_vertex {n k : ℕ} (hkn : k ≤ n) :
    Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
  simp; omega

/-- When `2 ≤ k` and `k < n`, `broomGraph n k` has diameter `k`. -/
theorem diam_broomGraph {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    (broomGraph n k).diam = k := by
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k ⊕ Fin (n - k)) := ⟨.inl ⟨0, hk0⟩⟩
  have htree : (broomGraph n k).IsTree := isTree_broomGraph (by omega)
  have hed : (broomGraph n k).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp htree.connected
  have hdist_inl_inl : ∀ i j : Fin k,
      (broomGraph n k).edist (.inl i) (.inl j) ≤ (Int.natAbs ((i.val : ℤ) - j.val) : ℕ) := by
    intro i j
    rw [← SimpleGraph.edist_pathGraph i j]
    exact SimpleGraph.Hom.edist_le (⟨Sum.inl, fun h ↦ h⟩ : pathGraph k →g broomGraph n k) i j
  have hdist_inl_zero : ∀ i : Fin k,
      (broomGraph n k).edist (.inl i) (.inl ⟨0, hk0⟩) ≤ i.val := by
    intro i
    simpa using hdist_inl_inl i ⟨0, hk0⟩
  have hdist_inr_zero : ∀ l : Fin (n - k),
      (broomGraph n k).edist (.inr l) (.inl ⟨0, hk0⟩) ≤ 1 := by
    intro l
    exact edist_le_one_iff_adj_or_eq.mpr (Or.inl rfl)
  have hupper : (broomGraph n k).ediam ≤ k := by
    refine ediam_le_of_edist_le fun a b ↦ ?_
    rcases a with i | l₁ <;> rcases b with j | l₂
    · refine (hdist_inl_inl i j).trans ?_
      rw [Nat.cast_le]
      omega
    · calc (broomGraph n k).edist (.inl i) (.inr l₂)
          ≤ (broomGraph n k).edist (.inl i) (.inl ⟨0, hk0⟩) +
              (broomGraph n k).edist (.inl ⟨0, hk0⟩) (.inr l₂) := SimpleGraph.edist_triangle
        _ ≤ (i.val : ℕ∞) + 1 := add_le_add (hdist_inl_zero i)
            (by rw [SimpleGraph.edist_comm]; exact hdist_inr_zero l₂)
        _ ≤ k := by norm_cast; omega
    · calc (broomGraph n k).edist (.inr l₁) (.inl j)
          ≤ (broomGraph n k).edist (.inr l₁) (.inl ⟨0, hk0⟩) +
              (broomGraph n k).edist (.inl ⟨0, hk0⟩) (.inl j) := SimpleGraph.edist_triangle
        _ ≤ 1 + (j.val : ℕ∞) := add_le_add (hdist_inr_zero l₁)
            (by rw [SimpleGraph.edist_comm]; exact hdist_inl_zero j)
        _ ≤ k := by norm_cast; omega
    · calc (broomGraph n k).edist (.inr l₁) (.inr l₂)
          ≤ (broomGraph n k).edist (.inr l₁) (.inl ⟨0, hk0⟩) +
              (broomGraph n k).edist (.inl ⟨0, hk0⟩) (.inr l₂) := SimpleGraph.edist_triangle
        _ ≤ (1 : ℕ∞) + 1 := add_le_add (hdist_inr_zero l₁)
            (by rw [SimpleGraph.edist_comm]; exact hdist_inr_zero l₂)
        _ ≤ k := by norm_cast
  let coord : Fin k ⊕ Fin (n - k) → ℕ
    | .inl i => i.val + 1
    | .inr _ => 0
  have hwalk_bound : ∀ {a b : Fin k ⊕ Fin (n - k)} (w : (broomGraph n k).Walk a b),
      Int.natAbs ((coord a : ℤ) - coord b) ≤ w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy q ih =>
      have hstep : Int.natAbs ((coord x : ℤ) - coord y) ≤ 1 := by
        rcases x with i | l₁ <;> rcases y with j | l₂
        · simp only [broomGraph_adj_inl_inl, pathGraph_adj] at hxy
          simp only [coord]
          omega
        · simp only [broomGraph_adj_inl_inr] at hxy
          simp [coord, hxy]
        · simp only [broomGraph_adj_inr_inl] at hxy
          simp [coord, hxy]
        · exact False.elim hxy
      rw [Walk.length_cons]
      omega
  have hlower : (k : ℕ∞) ≤ (broomGraph n k).ediam := by
    let l0 : Fin (n - k) := ⟨0, by omega⟩
    let vk : Fin k := ⟨k - 1, by omega⟩
    have hreach := htree.connected (.inr l0) (.inl vk)
    have hlen : k ≤ (broomGraph n k).dist (.inr l0) (.inl vk) := by
      rw [dist_eq_sInf]
      refine le_csInf ⟨_, ⟨hreach.some, rfl⟩⟩ ?_
      rintro d ⟨w, rfl⟩
      have hb := hwalk_bound w
      simp only [coord, l0, vk] at hb
      omega
    calc (k : ℕ∞) ≤ ((broomGraph n k).dist (.inr l0) (.inl vk) : ℕ) := Nat.cast_le.mpr hlen
      _ = (broomGraph n k).edist (.inr l0) (.inl vk) := hreach.coe_dist_eq_edist
      _ ≤ (broomGraph n k).ediam := edist_le_ediam
  rw [diam]
  have heq : (broomGraph n k).ediam = k := le_antisymm hupper hlower
  rw [heq, ENat.toNat_natCast]

/-- Exact degree product of `broomGraph n k`: `PD(B(n, k)) = 2 ^ (k - 2) * (n - k + 1)`
for `2 ≤ k`. -/
theorem degreeProd_broomGraph {n k : ℕ} (hk : 2 ≤ k) :
    degreeProd (broomGraph n k) = 2 ^ (k - 2) * (n - k + 1) := by
  classical
  have hk0 : 0 < k := by omega
  have h1 : (∏ l : Fin (n - k), (broomGraph n k).degree (.inr l)) = 1 := by
    refine Finset.prod_eq_one fun l _ ↦ ?_
    have hset : (broomGraph n k).neighborFinset (.inr l) = {.inl ⟨0, hk0⟩} := by
      ext (i | l') <;> simp [mem_neighborFinset, Fin.ext_iff]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have h0_deg : (broomGraph n k).degree (.inl ⟨0, hk0⟩) = n - k + 1 := by
    have hset : (broomGraph n k).neighborFinset (.inl ⟨0, hk0⟩) =
        insert (.inl ⟨1, by omega⟩)
          ((Finset.univ : Finset (Fin (n - k))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext (i | l)
      · simp only [mem_neighborFinset, broomGraph_adj_inl_inl, pathGraph_adj, Finset.mem_insert,
          Finset.mem_map, reduceCtorEq, and_false, exists_false, or_false, Sum.inl.injEq,
          Fin.ext_iff]
        omega
      · simp [mem_neighborFinset]
    have hnotmem : (.inl ⟨1, by omega⟩ : Fin k ⊕ Fin (n - k)) ∉
        (Finset.univ : Finset (Fin (n - k))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      simp
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnotmem,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hlast_deg : (broomGraph n k).degree (.inl ⟨k - 1, by omega⟩) = 1 := by
    have hset : (broomGraph n k).neighborFinset (.inl ⟨k - 1, by omega⟩) =
        {.inl ⟨k - 2, by omega⟩} := by
      ext (i | l)
      · simp only [mem_neighborFinset, broomGraph_adj_inl_inl, pathGraph_adj,
          Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
        omega
      · simp only [mem_neighborFinset, broomGraph_adj_inl_inr, Finset.mem_singleton, reduceCtorEq,
          iff_false]
        omega
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hint_deg : ∀ i : Fin k, i.val ≠ 0 → i.val ≠ k - 1 →
      (broomGraph n k).degree (.inl i) = 2 := by
    intro i hi0 hik
    have hset : (broomGraph n k).neighborFinset (.inl i) =
        {.inl ⟨i.val - 1, by omega⟩, .inl ⟨i.val + 1, by omega⟩} := by
      ext (j | l)
      · simp only [mem_neighborFinset, broomGraph_adj_inl_inl, pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
        omega
      · simp [mem_neighborFinset, hi0]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair (by simp [Fin.ext_iff])]
  let v0 : Fin k := ⟨0, hk0⟩
  let vk : Fin k := ⟨k - 1, by omega⟩
  have hne0k : v0 ≠ vk := by simp [v0, vk, Fin.ext_iff]; omega
  have hsplit : (∏ i : Fin k, (broomGraph n k).degree (.inl i)) =
      (broomGraph n k).degree (.inl v0) * ((broomGraph n k).degree (.inl vk) *
        ∏ i ∈ (Finset.univ.erase v0).erase vk, (broomGraph n k).degree (.inl i)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v0)]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne0k.symm, Finset.mem_univ vk⟩)]
  have hinter : ∏ i ∈ (Finset.univ.erase v0).erase vk, (broomGraph n k).degree (.inl i) =
      2 ^ (k - 2) := by
    have hconst : ∀ i ∈ (Finset.univ.erase v0).erase vk,
        (broomGraph n k).degree (.inl i) = 2 := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      exact hint_deg i (fun h ↦ hi.2.1 (Fin.ext h)) (fun h ↦ hi.1 (Fin.ext h))
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcard : ((Finset.univ.erase v0).erase vk).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0k.symm, Finset.mem_univ vk⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard]
  rw [degreeProd_def, Fintype.prod_sum_type, h1, mul_one, hsplit, h0_deg, hlast_deg, hinter]
  ring

/-- The matrix `Q_k` obtained from `L(P_{k+1})` by deleting row `0` and column `0`
(Lemma 2.11, correcting the source typo `L(P_{n+1})` to `L(P_{k+1})`). -/
def qMatrix (R : Type*) [AddGroupWithOne R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  ((pathGraph (k + 1)).lapMatrix R).submatrix Fin.succ Fin.succ

lemma qMatrix_def (R : Type*) [AddGroupWithOne R] (k : ℕ) :
    qMatrix R k = ((pathGraph (k + 1)).lapMatrix R).submatrix Fin.succ Fin.succ := rfl

/-- The explicit lower bound expression appearing in Theorem 1.1:
`(1 + √2 - √2 / (2(n - k + 1))) ((1 + √2)/2)^{k-2}`
`+ (1 - √2 + √2 / (2(n - k + 1))) ((1 - √2)/2)^{k-2}`. -/
noncomputable def thm1LowerBound (n k : ℕ) : ℝ :=
  (1 + Real.sqrt 2 - Real.sqrt 2 / (2 * ((n : ℝ) - k + 1))) *
      ((1 + Real.sqrt 2) / 2) ^ (k - 2) +
    (1 - Real.sqrt 2 + Real.sqrt 2 / (2 * ((n : ℝ) - k + 1))) *
      ((1 - Real.sqrt 2) / 2) ^ (k - 2)

theorem thm1LowerBound_def (n k : ℕ) :
    thm1LowerBound n k =
      (1 + Real.sqrt 2 - Real.sqrt 2 / (2 * ((n : ℝ) - k + 1))) *
          ((1 + Real.sqrt 2) / 2) ^ (k - 2) +
        (1 - Real.sqrt 2 + Real.sqrt 2 / (2 * ((n : ℝ) - k + 1))) *
          ((1 - Real.sqrt 2) / 2) ^ (k - 2) := rfl

/-- The edge-weight sum `ψ` from equation `(29)` of Lemma 2.8 on `G₁ = graftTree H T₂ u v`:
sum of `1 / (d_{G₁}(x) d_{G₁}(y))` over the bridge edge `uv` and all edges of `T₂`. -/
noncomputable def psiCoeff [Fintype V₁] [Fintype V₂] (H : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂) : ℝ := by
  classical
  exact (1 : ℝ) /
      ((graftTree H T₂ u v).degree (.inl u) * (graftTree H T₂ u v).degree (.inr v) : ℝ) +
    ∑ e ∈ T₂.edgeFinset, (1 : ℝ) /
      (matchingDegreeProd (graftTree H T₂ u v) {e.map Sum.inr} : ℝ)

theorem psiCoeff_def [Fintype V₁] [Fintype V₂] (H : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    [DecidableRel (graftTree H T₂ u v).Adj] [DecidableRel T₂.Adj] :
    psiCoeff H T₂ u v =
      (1 : ℝ) /
          ((graftTree H T₂ u v).degree (.inl u) * (graftTree H T₂ u v).degree (.inr v) : ℝ) +
        ∑ e ∈ T₂.edgeFinset, (1 : ℝ) /
          (matchingDegreeProd (graftTree H T₂ u v) {e.map Sum.inr} : ℝ) := by
  classical
  unfold psiCoeff
  congr!

/-- The edge-weight sum `θ` from equation `(29)` of Lemma 2.8 on `G₂ = attachLeaves H u r`:
`r / (d_{G₁}(u) + r - 1)` (equals `∑_{i=1}^r 1 / d_{G₂}(e_i)`). -/
noncomputable def thetaCoeff [Fintype V₁] [Fintype V₂] (H : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂) : ℝ := by
  classical
  exact (Fintype.card V₂ : ℝ) /
    (((graftTree H T₂ u v).degree (.inl u) + Fintype.card V₂ - 1 : ℕ) : ℝ)

theorem thetaCoeff_def [Fintype V₁] [Fintype V₂] (H : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    [DecidableRel (graftTree H T₂ u v).Adj] :
    thetaCoeff H T₂ u v =
      (Fintype.card V₂ : ℝ) /
        (((graftTree H T₂ u v).degree (.inl u) + Fintype.card V₂ - 1 : ℕ) : ℝ) := by
  classical
  unfold thetaCoeff
  congr!

end Constructions

end Papers.arxiv_2402_15669
