module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.EdgeTriples
public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# The Fourteen Six-Vertex Induced Subgraphs (Figure 6 and Tables 1--2)

This module defines the 14 six-vertex graphs $G_1, \dots, G_{14}$ shown in Figure 6
(`\label{fig6}`) and Tables 1--2 of Reimbay Reimbayev, *"The Lower Bound for Number of Hexagons
in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"* (`arXiv:2409.10620v1`),
proves their pairwise non-isomorphism, identifies $G_{12} \cong C_6$ (`n_{12} = p_6`), and
computes their adjacency determinants $\det A(G_i)$ and 3-edge cover counts $\mathrm{cov}(G_i)$
(matching Tables 1 and 2).

## Main declarations

- `fig6Graph`, `fig6Graph_adj_iff`: the 14 six-vertex graphs indexed by `Fin 14` (`0` corresponds
  to `num. 1`, ..., `13` corresponds to `num. 14`) and their adjacency characterization.
- `fig6Count`, `fig6Count_def`, `fig6Count_eq_zero_of_lt`: induced subgraph count
  $n_{i+1} = \mathrm{ind}(G_{i+1}, G)$.
- `sixVertexCoverCount`, `sixVertexCoverCount_def`: number of 3-edge subsets of a 6-vertex graph
  covering all 6 vertices (`cov.`), proved equal to `H.matchingCount 6`.
- `fig6Graph_not_iso`: pairwise non-isomorphism of `fig6Graph i` and `fig6Graph j` for `i ≠ j`.
- `fig6Graph_eleven_iso_cycleGraph_six`, `fig6Count_eleven_eq_polyCount_six`: $G_{12} \cong C_6$,
  hence `fig6Count G 11 = polyCount G 6`.
- `fig6Graph_det`, `fig6Graph_sixVertexCoverCount`, `fig6Graph_det_add_cover`: exact values of
  $\det A(G_i)$, $\mathrm{cov}(G_i)$, and $\det A(G_i) + \mathrm{cov}(G_i)$ from Tables 1--2.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Table 1 (`Connected subgraphs`, lines 241--266): `fig6Graph` (`0`..`11`), `fig6Graph_det`,
    `fig6Graph_sixVertexCoverCount`.
  - Table 2 (`Disconnected subgraphs`, lines 270--282): `fig6Graph` (`12`, `13`) and the three
    cancelling disconnected subgraphs (`3 K_2`, `K_2 ⊔ P_4`, `K_2 ⊔ T_2`).
  - Figure 6 (`\label{fig6}`, lines 293--298): `fig6Graph`, `fig6Count`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

section Fig6Definitions

variable {V : Type*}

/-- Edge pairs defining the fourteen canonical six-vertex graphs. -/
@[expose]
def fig6EdgePairs (idx : Fin 14) : List (Fin 6 × Fin 6) :=
  match idx with
  | 0  => [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
  | 1  => [(0,1),(1,2),(2,3),(3,0),(0,4),(1,4),(1,5),(2,5)]
  | 2  => [(0,1),(1,2),(2,3),(3,0),(0,4),(1,4),(2,5),(3,5)]
  | 3  => [(0,1),(1,2),(2,0),(0,4),(4,5),(5,1),(2,3),(3,4)]
  | 4  => [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(2,3)]
  | 5  => [(0,1),(1,2),(2,3),(3,0),(2,4),(3,4),(4,5)]
  | 6  => [(0,1),(1,2),(2,3),(3,0),(2,4),(2,5),(4,5)]
  | 7  => [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,5)]
  | 8  => [(0,1),(1,2),(2,3),(3,0),(3,5),(2,4),(5,4)]
  | 9  => [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,2)]
  | 10 => [(0,1),(1,2),(2,3),(3,0),(2,4),(4,5)]
  | 11 => [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]
  | 12 => [(0,1),(2,3),(3,4),(4,5),(5,2)]
  | 13 => [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]

/-- Boolean adjacency predicate for `fig6Graph idx`. -/
@[expose]
def fig6AdjBool (idx : Fin 14) (u v : Fin 6) : Bool :=
  (fig6EdgePairs idx).any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- The fourteen canonical six-vertex graphs indexed by `0 .. 13`. -/
@[expose]
def fig6Graph (idx : Fin 14) : SimpleGraph (Fin 6) where
  Adj u v := fig6AdjBool idx u v = true
  symm := ⟨fun u v h ↦ by
    have hs : ∀ a b : Fin 6, fig6AdjBool idx a b = fig6AdjBool idx b a := by
      intro a b; fin_cases idx <;> fin_cases a <;> fin_cases b <;> decide
    exact (hs u v).symm.trans h⟩
  loopless := ⟨fun u h ↦ by
    have hl : ∀ a : Fin 6, fig6AdjBool idx a a = false := by
      intro a; fin_cases idx <;> fin_cases a <;> decide
    exact Bool.false_ne_true ((hl u).symm.trans h)⟩

/-- Adjacency characterization for `fig6Graph idx`. -/
@[simp]
theorem fig6Graph_adj_iff (idx : Fin 14) (u v : Fin 6) :
    (fig6Graph idx).Adj u v ↔ fig6AdjBool idx u v = true :=
  Iff.rfl

/-- Decidable adjacency relation on `fig6Graph idx`. -/
instance instDecidableRelFig6GraphAdj (idx : Fin 14) : DecidableRel (fig6Graph idx).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig6AdjBool idx u v = true))

/-- Number of six-vertex induced subgraphs of `G` isomorphic to `fig6Graph idx`. -/
noncomputable def fig6Count [Fintype V] (G : SimpleGraph V) (idx : Fin 14) : ℕ :=
  inducedSubgraphCount (fig6Graph idx) G

/-- Definitional unfolding of `fig6Count`. -/
theorem fig6Count_def [Fintype V] (G : SimpleGraph V) (idx : Fin 14) :
    fig6Count G idx = inducedSubgraphCount (fig6Graph idx) G := by
  unfold fig6Count; rfl

/-- If `G` has fewer than six vertices, `fig6Count G idx` vanishes. -/
theorem fig6Count_eq_zero_of_lt [Fintype V] (G : SimpleGraph V) (idx : Fin 14)
    (h : Fintype.card V < 6) : fig6Count G idx = 0 := by
  rw [fig6Count_def]
  exact inducedSubgraphCount_eq_zero_of_lt (fig6Graph idx) G (by simpa using h)

/-- Number of 3-edge subsets of a 6-vertex graph `H` whose endpoints cover all 6 vertices. -/
def sixVertexCoverCount (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] : ℕ :=
  ((H.edgeFinset.powersetCard 3).filter fun T ↦
    T.biUnion Sym2.toFinset = Finset.univ).card

/-- Definitional unfolding of `sixVertexCoverCount`. -/
theorem sixVertexCoverCount_def (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] :
    sixVertexCoverCount H =
      ((H.edgeFinset.powersetCard 3).filter fun T ↦
        T.biUnion Sym2.toFinset = Finset.univ).card := by
  unfold sixVertexCoverCount; rfl

private lemma card_sym2_toFinset_le_two {α : Type*} [DecidableEq α] (e : Sym2 α) :
    e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with | _ a b =>
  have heq : s(a, b).toFinset = {a, b} := by
    ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
  rw [heq]
  exact Finset.card_le_two

/-- A 3-edge subset of a 6-vertex graph covers all 6 vertices if and only if it is a 6-vertex
matching. -/
theorem sixVertexCoverCount_eq_matchingCount (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] :
    sixVertexCoverCount H = H.matchingCount 6 := by
  classical
  rw [sixVertexCoverCount_def, matchingCount_def]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_kMatchings_iff]
  constructor
  · rintro ⟨⟨hsub, hcard3⟩, huniv⟩
    rw [isKMatching_iff]
    refine ⟨fun e he ↦ mem_edgeFinset.mp (hsub he), ?_, by rw [huniv, Finset.card_fin]⟩
    intro e₁ he₁ e₂ he₂ hne
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hv1, hv2⟩ := hnd
    have hle5 : (T.biUnion Sym2.toFinset).card ≤ 5 := by
      have hpair : ({e₁, e₂} : Finset (Sym2 (Fin 6))) ⊆ T :=
        Finset.insert_subset he₁ (Finset.singleton_subset_iff.mpr he₂)
      have hT3 : T = {e₁, e₂} ∪ (T \ {e₁, e₂}) := (Finset.union_sdiff_of_subset hpair).symm
      have hrem_card : (T \ {e₁, e₂}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hpair, hcard3, Finset.card_pair hne]
      obtain ⟨e₃, he₃_eq⟩ := Finset.card_eq_one.mp hrem_card
      have hTeq : T = {e₁, e₂, e₃} := by
        rw [hT3, he₃_eq]; ext x; simp
      rw [hTeq]
      have hc12 : (e₁.toFinset ∪ e₂.toFinset).card ≤ 3 := by
        have h1 : e₁.toFinset.card ≤ 2 := card_sym2_toFinset_le_two e₁
        have h2 : e₂.toFinset.card ≤ 2 := card_sym2_toFinset_le_two e₂
        have hinter : 1 ≤ (e₁.toFinset ∩ e₂.toFinset).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
        have hun := Finset.card_union_add_card_inter e₁.toFinset e₂.toFinset
        omega
      have hc3 : e₃.toFinset.card ≤ 2 := card_sym2_toFinset_le_two e₃
      have hsub_u : ({e₁, e₂, e₃} : Finset (Sym2 (Fin 6))).biUnion Sym2.toFinset ⊆
          (e₁.toFinset ∪ e₂.toFinset) ∪ e₃.toFinset := by
        intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union] at hx ⊢
        rcases hx with ⟨_, rfl | rfl | rfl, hx'⟩ <;> tauto
      exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans (by omega))
    rw [huniv, Finset.card_fin] at hle5
    omega
  · intro hM
    have h2c := hM.two_mul_card_eq
    refine ⟨⟨fun e he ↦ mem_edgeFinset.mpr (hM.mem_edgeSet he), by omega⟩, ?_⟩
    exact Finset.eq_univ_of_card _ (hM.card_biUnion.trans (Fintype.card_fin 6).symm)

/-- Graph isomorphisms on six vertices preserve `sixVertexCoverCount`. -/
theorem Iso.sixVertexCoverCount_eq {H₁ H₂ : SimpleGraph (Fin 6)}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (φ : H₁ ≃g H₂) :
    sixVertexCoverCount H₁ = sixVertexCoverCount H₂ := by
  rw [sixVertexCoverCount_def, sixVertexCoverCount_def]
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  refine Finset.card_bij (fun T _ ↦ T.image (Sym2.map φ)) ?_
    (fun _ _ _ _ h ↦ Finset.image_injective hinj h) ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hsub, hc3⟩, huniv⟩ := hT
    refine ⟨⟨fun e he ↦ ?_, by rw [Finset.card_image_of_injective _ hinj, hc3]⟩, ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      have he₀E := hsub he₀
      induction e₀ using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset] at he₀E ⊢
      exact φ.map_rel_iff.mpr he₀E
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, iff_true]
      have hmem : φ.symm v ∈ T.biUnion Sym2.toFinset := by
        rw [huniv]; exact Finset.mem_univ _
      obtain ⟨e₀, he₀, hv₀⟩ := Finset.mem_biUnion.mp hmem
      refine ⟨Sym2.map φ e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
      induction e₀ using Sym2.ind with | _ a b =>
      change v ∈ (s(φ a, φ b)).toFinset
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hv₀ ⊢
      rcases hv₀ with ha | hb
      · exact Or.inl (φ.apply_symm_apply v ▸ congrArg φ ha)
      · exact Or.inr (φ.apply_symm_apply v ▸ congrArg φ hb)
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hsub, hc3⟩, huniv⟩ := hT
    have hinj' : Function.Injective (Sym2.map φ.symm) := Sym2.map.injective φ.symm.injective
    refine ⟨T.image (Sym2.map φ.symm), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun e he ↦ ?_, by rw [Finset.card_image_of_injective _ hinj', hc3]⟩, ?_⟩
      · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        have he₀E := hsub he₀
        induction e₀ using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he₀E ⊢
        exact φ.symm.map_rel_iff.mpr he₀E
      · ext v
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, iff_true]
        have hmem : φ v ∈ T.biUnion Sym2.toFinset := by
          rw [huniv]; exact Finset.mem_univ _
        obtain ⟨e₀, he₀, hv₀⟩ := Finset.mem_biUnion.mp hmem
        refine ⟨Sym2.map φ.symm e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
        induction e₀ using Sym2.ind with | _ a b =>
        change v ∈ (s(φ.symm a, φ.symm b)).toFinset
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hv₀ ⊢
        rcases hv₀ with ha | hb
        · exact Or.inl (φ.symm_apply_apply v ▸ congrArg φ.symm ha)
        · exact Or.inr (φ.symm_apply_apply v ▸ congrArg φ.symm hb)
    · ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
        simpa [Sym2.map_map] using he₀
      · intro he
        exact ⟨Sym2.map φ.symm e, ⟨e, he, rfl⟩, by simp [Sym2.map_map]⟩

/-- Isomorphism between `fig6Graph 11` and the hexagon `cycleGraph 6`. -/
def fig6Graph_eleven_iso_cycleGraph_six : fig6Graph 11 ≃g cycleGraph 6 where
  toEquiv := Equiv.refl (Fin 6)
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

/-- The induced subgraph count `fig6Count G 11` equals the induced hexagon count `polyCount G 6`. -/
theorem fig6Count_eleven_eq_polyCount_six [Fintype V] (G : SimpleGraph V) :
    fig6Count G 11 = polyCount G 6 := by
  rw [fig6Count_def, polyCount_def]
  exact inducedSubgraphCount_congr fig6Graph_eleven_iso_cycleGraph_six Iso.refl

private theorem fig6Graph_adjMatrix_real_det_eq (idx : Fin 14) :
    ((fig6Graph idx).adjMatrix ℝ).det = (((fig6Graph idx).adjMatrix ℤ).det : ℝ) := by
  have hmap : (fig6Graph idx).adjMatrix ℝ =
      (Int.castRingHom ℝ).mapMatrix ((fig6Graph idx).adjMatrix ℤ) := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [hmap, ← RingHom.map_det]
  rfl

/-- Explicit $3 \times 3$ determinant formula on 9 scalars. -/
@[expose]
def det3Scalar {R : Type*} [Ring R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- Explicit $4 \times 4$ determinant formula on 16 scalars. -/
@[expose]
def det4Scalar {R : Type*} [Ring R]
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : R) : R :=
  a00 * det3Scalar a11 a12 a13 a21 a22 a23 a31 a32 a33 -
  a01 * det3Scalar a10 a12 a13 a20 a22 a23 a30 a32 a33 +
  a02 * det3Scalar a10 a11 a13 a20 a21 a23 a30 a31 a33 -
  a03 * det3Scalar a10 a11 a12 a20 a21 a22 a30 a31 a32

/-- Explicit $5 \times 5$ determinant formula on 25 scalars. -/
@[expose]
def det5Scalar {R : Type*} [Ring R]
    (a00 a01 a02 a03 a04
     a10 a11 a12 a13 a14
     a20 a21 a22 a23 a24
     a30 a31 a32 a33 a34
     a40 a41 a42 a43 a44 : R) : R :=
  a00 * det4Scalar a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 -
  a01 * det4Scalar a10 a12 a13 a14 a20 a22 a23 a24 a30 a32 a33 a34 a40 a42 a43 a44 +
  a02 * det4Scalar a10 a11 a13 a14 a20 a21 a23 a24 a30 a31 a33 a34 a40 a41 a43 a44 -
  a03 * det4Scalar a10 a11 a12 a14 a20 a21 a22 a24 a30 a31 a32 a34 a40 a41 a42 a44 +
  a04 * det4Scalar a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a40 a41 a42 a43

/-- Fast $6 \times 6$ determinant evaluating `M i j` once per entry. -/
@[expose]
def det6Fast {R : Type*} [Ring R] (M : Fin 6 → Fin 6 → R) : R :=
  let a00 := M 0 0; let a01 := M 0 1; let a02 := M 0 2
  let a03 := M 0 3; let a04 := M 0 4; let a05 := M 0 5
  let a10 := M 1 0; let a11 := M 1 1; let a12 := M 1 2
  let a13 := M 1 3; let a14 := M 1 4; let a15 := M 1 5
  let a20 := M 2 0; let a21 := M 2 1; let a22 := M 2 2
  let a23 := M 2 3; let a24 := M 2 4; let a25 := M 2 5
  let a30 := M 3 0; let a31 := M 3 1; let a32 := M 3 2
  let a33 := M 3 3; let a34 := M 3 4; let a35 := M 3 5
  let a40 := M 4 0; let a41 := M 4 1; let a42 := M 4 2
  let a43 := M 4 3; let a44 := M 4 4; let a45 := M 4 5
  let a50 := M 5 0; let a51 := M 5 1; let a52 := M 5 2
  let a53 := M 5 3; let a54 := M 5 4; let a55 := M 5 5
  a00 * det5Scalar a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 -
  a01 * det5Scalar a10 a12 a13 a14 a15 a20 a22 a23 a24 a25 a30 a32 a33 a34 a35
          a40 a42 a43 a44 a45 a50 a52 a53 a54 a55 +
  a02 * det5Scalar a10 a11 a13 a14 a15 a20 a21 a23 a24 a25 a30 a31 a33 a34 a35
          a40 a41 a43 a44 a45 a50 a51 a53 a54 a55 -
  a03 * det5Scalar a10 a11 a12 a14 a15 a20 a21 a22 a24 a25 a30 a31 a32 a34 a35
          a40 a41 a42 a44 a45 a50 a51 a52 a54 a55 +
  a04 * det5Scalar a10 a11 a12 a13 a15 a20 a21 a22 a23 a25 a30 a31 a32 a33 a35
          a40 a41 a42 a43 a45 a50 a51 a52 a53 a55 -
  a05 * det5Scalar a10 a11 a12 a13 a14 a20 a21 a22 a23 a24 a30 a31 a32 a33 a34
          a40 a41 a42 a43 a44 a50 a51 a52 a53 a54

private lemma det3_eq_det3Scalar {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det = det3Scalar (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2)
      (M 2 0) (M 2 1) (M 2 2) := by
  rw [Matrix.det_fin_three, det3Scalar]
  ring

private lemma det4_eq_det4Scalar {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = det4Scalar
      (M 0 0) (M 0 1) (M 0 2) (M 0 3)
      (M 1 0) (M 1 1) (M 1 2) (M 1 3)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3)
      (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [det3_eq_det3Scalar, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  dsimp only [det4Scalar]
  norm_num
  ring

private lemma det5_eq_det5Scalar {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det = det5Scalar
      (M 0 0) (M 0 1) (M 0 2) (M 0 3) (M 0 4)
      (M 1 0) (M 1 1) (M 1 2) (M 1 3) (M 1 4)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3) (M 2 4)
      (M 3 0) (M 3 1) (M 3 2) (M 3 3) (M 3 4)
      (M 4 0) (M 4 1) (M 4 2) (M 4 3) (M 4 4) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [det4_eq_det4Scalar, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  dsimp only [det5Scalar]
  norm_num
  ring

/-- Every $6 \times 6$ matrix determinant over a commutative ring equals `det6Fast`. -/
theorem det_eq_det6Fast {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) :
    M.det = det6Fast (fun i j ↦ M i j) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [det5_eq_det5Scalar, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  dsimp only [det6Fast]
  norm_num
  ring

private theorem fig6Graph_det_int (idx : Fin 14) :
    ((fig6Graph idx).adjMatrix ℤ).det =
      (![0, -4, 0, -1, 3, 0, 0, -4, -1, 0, 0, -4, 0, 4] : Fin 14 → ℤ) idx := by
  have hmat : (fun u v : Fin 6 ↦ ((fig6Graph idx).adjMatrix ℤ) u v) =
      (fun u v ↦ if fig6AdjBool idx u v then 1 else 0) := by
    ext u v
    rw [SimpleGraph.adjMatrix_apply]
    rfl
  refine (det_eq_det6Fast _).trans ((congrArg det6Fast hmat).trans ?_)
  fin_cases idx <;> decide

/-- Adjacency matrix determinants of the fourteen graphs `fig6Graph idx`. -/
theorem fig6Graph_det (idx : Fin 14) :
    ((fig6Graph idx).adjMatrix ℝ).det =
      ![0, -4, 0, -1, 3, 0, 0, -4, -1, 0, 0, -4, 0, 4] idx := by
  rw [fig6Graph_adjMatrix_real_det_eq, fig6Graph_det_int]
  fin_cases idx <;> norm_num

/-- Exact 3-edge cover counts of the fourteen graphs `fig6Graph idx`. -/
theorem fig6Graph_sixVertexCoverCount (idx : Fin 14) :
    sixVertexCoverCount (fig6Graph idx) =
      ![4, 2, 2, 3, 1, 2, 2, 2, 3, 2, 2, 2, 2, 0] idx := by
  unfold sixVertexCoverCount
  fin_cases idx <;> decide

/-- Sum of the adjacency determinant and 3-edge cover count for each `fig6Graph idx`. -/
theorem fig6Graph_det_add_cover (idx : Fin 14) :
    ((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ) =
      ![4, -2, 2, 2, 4, 2, 2, -2, 2, 2, 2, -2, 2, 4] idx := by
  rw [fig6Graph_det, fig6Graph_sixVertexCoverCount]
  fin_cases idx <;> norm_num

private def adjPairSum (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] : ℕ :=
  ∑ u : Fin 6, ∑ v : Fin 6, if H.Adj u v then 1 else 0

private def triTripleSum (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] : ℕ :=
  ∑ u : Fin 6, ∑ v : Fin 6, ∑ w : Fin 6,
    if H.Adj u v ∧ H.Adj u w ∧ H.Adj v w then 1 else 0

private def degCubeSum (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] : ℕ :=
  ∑ u : Fin 6, (∑ v : Fin 6, if H.Adj u v then 1 else 0) ^ 3

private lemma fig6_adjPairSum (idx : Fin 14) :
    adjPairSum (fig6Graph idx) =
      ![18, 16, 16, 16, 14, 14, 14, 14, 14, 14, 12, 12, 10, 12] idx := by
  unfold adjPairSum
  fin_cases idx <;> decide

private lemma fig6_triTripleSum (idx : Fin 14) :
    triTripleSum (fig6Graph idx) =
      ![12, 12, 12, 6, 12, 6, 6, 6, 0, 0, 0, 0, 0, 12] idx := by
  unfold triTripleSum
  fin_cases idx <;> decide

private lemma fig6_degCubeSum (idx : Fin 14) :
    degCubeSum (fig6Graph idx) =
      ![162, 142, 124, 124, 86, 98, 104, 86, 86, 86, 60, 48, 34, 48] idx := by
  unfold degCubeSum
  fin_cases idx <;> decide

/-- Pairwise non-isomorphism of `fig6Graph i` and `fig6Graph j` for `i ≠ j`. -/
theorem fig6Graph_not_iso {i j : Fin 14} (hij : i ≠ j) :
    IsEmpty (fig6Graph i ≃g fig6Graph j) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdet : ((fig6Graph i).adjMatrix ℤ).det = ((fig6Graph j).adjMatrix ℤ).det := by
    have hperm : (fig6Graph i).adjMatrix ℤ =
        ((fig6Graph j).adjMatrix ℤ).submatrix φ.toEquiv φ.toEquiv := by
      ext u v
      simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
      exact if_congr φ.map_rel_iff.symm rfl rfl
    rw [hperm, Matrix.det_submatrix_equiv_self]
  have hcov : sixVertexCoverCount (fig6Graph i) = sixVertexCoverCount (fig6Graph j) :=
    Iso.sixVertexCoverCount_eq φ
  have hedges : adjPairSum (fig6Graph i) = adjPairSum (fig6Graph j) := by
    unfold adjPairSum
    simp only [← φ.map_rel_iff]
    refine Eq.trans ?_ (φ.toEquiv.sum_comp
      (fun u ↦ ∑ v : Fin 6, if (fig6Graph j).Adj u v then 1 else 0))
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact φ.toEquiv.sum_comp (fun v ↦ if (fig6Graph j).Adj (φ u) v then 1 else 0)
  have htri : triTripleSum (fig6Graph i) = triTripleSum (fig6Graph j) := by
    unfold triTripleSum
    simp only [← φ.map_rel_iff]
    refine Eq.trans ?_ (φ.toEquiv.sum_comp (fun u ↦ ∑ v : Fin 6, ∑ w : Fin 6,
      if (fig6Graph j).Adj u v ∧ (fig6Graph j).Adj u w ∧
        (fig6Graph j).Adj v w then 1 else 0))
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Eq.trans ?_ (φ.toEquiv.sum_comp (fun v ↦ ∑ w : Fin 6,
      if (fig6Graph j).Adj (φ u) v ∧ (fig6Graph j).Adj (φ u) w ∧
        (fig6Graph j).Adj v w then 1 else 0))
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact φ.toEquiv.sum_comp (fun w ↦
      if (fig6Graph j).Adj (φ u) (φ v) ∧ (fig6Graph j).Adj (φ u) w ∧
        (fig6Graph j).Adj (φ v) w then 1 else 0)
  have hdeg3 : degCubeSum (fig6Graph i) = degCubeSum (fig6Graph j) := by
    unfold degCubeSum
    simp only [← φ.map_rel_iff]
    refine Eq.trans ?_ (φ.toEquiv.sum_comp
      (fun u ↦ (∑ v : Fin 6, if (fig6Graph j).Adj u v then 1 else 0) ^ 3))
    refine Finset.sum_congr rfl fun u _ ↦ congrArg (· ^ 3) ?_
    exact φ.toEquiv.sum_comp (fun v ↦ if (fig6Graph j).Adj (φ u) v then 1 else 0)
  clear φ
  rw [fig6Graph_det_int, fig6Graph_det_int] at hdet
  rw [fig6Graph_sixVertexCoverCount, fig6Graph_sixVertexCoverCount] at hcov
  rw [fig6_adjPairSum, fig6_adjPairSum] at hedges
  rw [fig6_triTripleSum, fig6_triTripleSum] at htri
  rw [fig6_degCubeSum, fig6_degCubeSum] at hdeg3
  fin_cases i <;> fin_cases j <;> dsimp only at hij hdet hcov hedges htri hdeg3 <;>
    first
    | exact hij rfl
    | exact absurd hdet (by decide)
    | exact absurd hcov (by decide)
    | exact absurd hedges (by decide)
    | exact absurd htri (by decide)
    | exact absurd hdeg3 (by decide)

end Fig6Definitions

end Papers.arxiv_2409_10620
