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

public import PaperLib.Combinatorics.FlagAlgebra.Inducibility
public import Papers.arxiv_2409_10620.Basic

import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Induced Cycles ($C_3$, $C_4$) and `0 1 2 2 1 0` Walks in SRGs with $\lambda = 1, \mu = 2$

This module formalizes Proposition 3 and the setup for Theorem 1 in Section 2
(`\section{Preliminary Study}`) of Reimbay Reimbayev, *"The Lower Bound for Number of Hexagons in
Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"* (`arXiv:2409.10620v1`),
computing the exact counts $p_3$ and $p_4$ of induced triangles and quadrilaterals and setting up
the `0 1 2 2 1 0` closed walks and model subgraphs $T_1$ (house) and $T_2$ (paw). The remaining
Theorem 1 proofs and Corollary 1 live in `Pentagons.lean`, `PentagonCount.lean`, and
`EdgeTriples.lean`.

## Main declarations

- `polyCount`, `polyCount_def`, `polyCount_three_eq_card_cliqueFinset`: number $p_m$ of induced
  $m$-cycles in a finite graph $G$, defined canonically via
  `SimpleGraph.inducedSubgraphCount (cycleGraph m) G`, and equivalence with `3`-cliques for
  $m = 3$.
- `IsUniqueTriangleQuad.six_mul_polyCount_three`,
  `IsUniqueTriangleQuad.eight_mul_polyCount_four`,
  `IsUniqueTriangleQuad.polyCount_three_real`,
  `IsUniqueTriangleQuad.polyCount_four_real`: Proposition 3 ($p_3 = \frac{1}{6}nk$ and
  $p_4 = \frac{1}{8}nk(k-2)$).
- `walks012210`, `mem_walks012210_iff`, `houseGraph`, `pawGraph`, `t1Count`, `t2Count`,
  `IsUniqueTriangleQuad.card_walks012210`: the $2nk(k-2)^2$ closed walks coded `0 1 2 2 1 0` and
  the induced subgraph counts $t_1, t_2$ for $T_1$ and $T_2$ (Figure 2), used in `Pentagons.lean`
  and `PentagonCount.lean` to complete Theorem 1.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Induced polygon counts $p_m$ (line 125): `polyCount`, `polyCount_def`,
    `polyCount_three_eq_card_cliqueFinset`.
  - Proposition 3 (lines 127--137): `IsUniqueTriangleQuad.six_mul_polyCount_three`,
    `IsUniqueTriangleQuad.eight_mul_polyCount_four`, `IsUniqueTriangleQuad.polyCount_three_real`,
    `IsUniqueTriangleQuad.polyCount_four_real`.
  - Theorem 1 setup & Figure 2 (`\label{fig2}`, lines 142--166): `walks012210`,
    `mem_walks012210_iff`, `houseGraph`, `pawGraph`, `t1Count`, `t2Count`,
    `IsUniqueTriangleQuad.card_walks012210` (remaining Theorem 1 proofs and Corollary 1 are in
    `Pentagons.lean`, `PentagonCount.lean`, and `EdgeTriples.lean`).
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

/-! ### 1. Induced Polygon Counts and Proposition 3 ($p_3$ and $p_4$) -/

section PolyCountAndProp3

variable {V : Type*}

/-- The number `p_m` of induced `m`-cycles in a finite simple graph `G`, i.e., `m`-element vertex
subsets whose induced subgraph is isomorphic to `cycleGraph m`. -/
noncomputable def polyCount [Fintype V] (G : SimpleGraph V) (m : ℕ) : ℕ :=
  inducedSubgraphCount (cycleGraph m) G

/-- Definitional unfolding of `polyCount`. -/
theorem polyCount_def [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    polyCount G m = inducedSubgraphCount (cycleGraph m) G := by rfl

private lemma cycleGraph_three_iso_iff_isClique {G : SimpleGraph V} {S : Finset V}
    (hcard : S.card = 3) :
    Nonempty (cycleGraph 3 ≃g G.induce (S : Set V)) ↔ G.IsClique (S : Set V) := by
  classical
  constructor
  · rintro ⟨φ⟩ x hx y hy hxy
    have hij : φ.symm ⟨x, hx⟩ ≠ φ.symm ⟨y, hy⟩ :=
      fun h ↦ hxy (congrArg Subtype.val (φ.symm.injective h))
    have htop : (⊤ : SimpleGraph (Fin 3)).Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) := hij
    rw [← cycleGraph_three_eq_top] at htop
    simpa using φ.map_adj_iff.mpr htop
  · intro hcliq
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    have e : (⊤ : SimpleGraph (Fin 3)) ≃g G.induce (({u, v, w} : Finset V) : Set V) :=
      { toFun := ![⟨u, by simp⟩, ⟨v, by simp⟩, ⟨w, by simp⟩]
        invFun := fun x ↦ if x.1 = u then 0 else if x.1 = v then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> simp [huv.symm, huw.symm, hvw.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [huv.symm, huw.symm, hvw.symm]
        map_rel_iff' := by
          intro i j
          fin_cases i <;> fin_cases j <;> dsimp only <;>
            first
            | exact iff_of_true (by
                simp [comap_adj, hcliq (by simp) (by simp) huv,
                  hcliq (by simp) (by simp) huv.symm,
                  hcliq (by simp) (by simp) huw,
                  hcliq (by simp) (by simp) huw.symm,
                  hcliq (by simp) (by simp) hvw,
                  hcliq (by simp) (by simp) hvw.symm]) (by decide)
            | exact iff_of_false (by simp) (by decide) }
    rw [cycleGraph_three_eq_top]
    exact ⟨e⟩

/-- `polyCount G 3` equals `(G.cliqueFinset 3).card`. -/
theorem polyCount_three_eq_card_cliqueFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    polyCount G 3 = (G.cliqueFinset 3).card := by
  classical
  rw [polyCount_def, inducedSubgraphCount_def, Fintype.card_fin]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    mem_cliqueFinset_iff, isNClique_iff]
  exact ⟨fun ⟨hc, hφ⟩ ↦ ⟨(cycleGraph_three_iso_iff_isClique hc).mp hφ, hc⟩,
    fun ⟨hcl, hc⟩ ↦ ⟨hc, (cycleGraph_three_iso_iff_isClique hc).mpr hcl⟩⟩

/-- Every triangle `S ∈ G.cliqueFinset 3` contains `3` edges of `G`. -/
private lemma card_edges_in_triangle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hS : S ∈ G.cliqueFinset 3) :
    (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S).card = 3 := by
  rw [mem_cliqueFinset_iff, is3Clique_iff] at hS
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hS
  have heq : (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ ({u, v, w} : Finset V)) =
      {s(u, v), s(u, w), s(v, w)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨hab, ha, hb⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd hab G.irrefl
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact absurd hab G.irrefl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact absurd hab G.irrefl
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨huv, by simp, by simp⟩
      · exact ⟨huv.symm, by simp, by simp⟩
      · exact ⟨huw, by simp, by simp⟩
      · exact ⟨huw.symm, by simp, by simp⟩
      · exact ⟨hvw, by simp, by simp⟩
      · exact ⟨hvw.symm, by simp, by simp⟩
  rw [heq]
  have h1 : s(u, v) ∉ ({s(u, w), s(v, w)} : Finset (Sym2 V)) := by
    simp [huv.ne, huv.ne.symm, huw.ne, hvw.ne]
  have h2 : s(u, w) ≠ s(v, w) := by
    simp [huv.ne, huw.ne, hvw.ne.symm]
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]

/-- **Proposition 3 (triangles)**: in a `k`-regular graph satisfying Conditions I--II,
`6 * p₃ = n * k` (i.e. `3 * p₃ = |E(G)|`). -/
theorem IsUniqueTriangleQuad.six_mul_polyCount_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    6 * polyCount G 3 = Fintype.card V * k := by
  classical
  have huniq := (isUniqueTriangleQuad_iff_unique_induced.mp hG).1
  have hbi : (G.cliqueFinset 3).biUnion (fun S ↦ G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S) =
      G.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, he, _⟩; exact he
    · intro he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at he
      obtain ⟨S, ⟨huS, hvS, hcardS, hφ⟩, _⟩ := huniq he
      refine ⟨S, ?_, (mem_edgeFinset).mpr he, ?_⟩
      · rw [mem_cliqueFinset_iff, isNClique_iff]
        exact ⟨(cycleGraph_three_iso_iff_isClique hcardS).mp hφ, hcardS⟩
      · intro x hx
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
  have hdisj : ((G.cliqueFinset 3 : Set (Finset V))).PairwiseDisjoint
      (fun S ↦ G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S) := by
    intro S₁ hS₁ S₂ hS₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, mem_edgeFinset] at he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    have hu1 : u ∈ S₁ := he₁.2 u (Sym2.mem_mk_left u v)
    have hv1 : v ∈ S₁ := he₁.2 v (Sym2.mem_mk_right u v)
    have hu2 : u ∈ S₂ := he₂.2 u (Sym2.mem_mk_left u v)
    have hv2 : v ∈ S₂ := he₂.2 v (Sym2.mem_mk_right u v)
    rw [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_iff] at hS₁ hS₂
    obtain ⟨_, _, hS_u⟩ := huniq he₁.1
    have h1 := hS_u S₁ ⟨hu1, hv1, hS₁.2, (cycleGraph_three_iso_iff_isClique hS₁.2).mpr hS₁.1⟩
    have h2 := hS_u S₂ ⟨hu2, hv2, hS₂.2, (cycleGraph_three_iso_iff_isClique hS₂.2).mpr hS₂.1⟩
    exact hne (h1.trans h2.symm)
  have h3e : 3 * (G.cliqueFinset 3).card = G.edgeFinset.card := by
    conv_rhs => rw [← hbi, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (fun S hS ↦ card_edges_in_triangle hS), Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hdeg := G.sum_degrees_eq_twice_card_edges
  simp only [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdeg
  rw [polyCount_three_eq_card_cliqueFinset]
  omega

/-- Each induced `C₄` contains exactly `2` unordered non-adjacent pairs of vertices. -/
private lemma card_nonadj_pairs_in_quad [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : Nonempty (cycleGraph 4 ≃g G.induce (S : Set V)) ∧ S.card = 4) :
    (S.sym2.filter fun e ↦ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ G.Adj a b).card = 2 := by
  classical
  obtain ⟨⟨φ⟩, hcard⟩ := hS
  let v₀ := (φ 0).1
  let v₁ := (φ 1).1
  let v₂ := (φ 2).1
  let v₃ := (φ 3).1
  have hinj : Function.Injective (fun i : Fin 4 ↦ (φ i).1) :=
    Subtype.val_injective.comp φ.injective
  have hna02 : ¬ G.Adj v₀ v₂ := fun h ↦
    (by decide : ¬ (cycleGraph 4).Adj 0 2) (φ.map_adj_iff.mp h)
  have hna13 : ¬ G.Adj v₁ v₃ := fun h ↦
    (by decide : ¬ (cycleGraph 4).Adj 1 3) (φ.map_adj_iff.mp h)
  have hS_eq : S = Finset.univ.image (fun i : Fin 4 ↦ (φ i).1) := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact (φ i).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]
  have hfilt : (S.sym2.filter fun e ↦ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ G.Adj a b) =
      {s(v₀, v₂), s(v₁, v₃)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      Sym2.mk_isDiag_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne, hna⟩
      rw [hS_eq, Finset.mem_image] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, rfl⟩ := hb
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun k : Fin 4 ↦ (φ k).1) h)
      have hna_ij : ¬ (cycleGraph 4).Adj i j := fun hadj ↦
        hna _ _ rfl (φ.map_adj_iff.mpr hadj)
      have hcases : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) :=
        (by decide : ∀ i j : Fin 4, i ≠ j → ¬ (cycleGraph 4).Adj i j →
          (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) i j hij hna_ij
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
    · rintro (he | he)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨(φ 0).2, (φ 2).2⟩, hinj.ne (by decide : (0 : Fin 4) ≠ 2), fun x y hxy hadj ↦ by
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hna02 hadj
            · exact hna02 hadj.symm⟩
        · exact ⟨⟨(φ 2).2, (φ 0).2⟩, hinj.ne (by decide : (2 : Fin 4) ≠ 0), fun x y hxy hadj ↦ by
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hna02 hadj.symm
            · exact hna02 hadj⟩
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨(φ 1).2, (φ 3).2⟩, hinj.ne (by decide : (1 : Fin 4) ≠ 3), fun x y hxy hadj ↦ by
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hna13 hadj
            · exact hna13 hadj.symm⟩
        · exact ⟨⟨(φ 3).2, (φ 1).2⟩, hinj.ne (by decide : (3 : Fin 4) ≠ 1), fun x y hxy hadj ↦ by
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hna13 hadj.symm
            · exact hna13 hadj⟩
  rw [hfilt, Finset.card_pair]
  simp only [ne_eq, Sym2.eq_iff]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · exact (by decide : (0 : Fin 4) ≠ 1) (hinj h1)
  · exact (by decide : (0 : Fin 4) ≠ 3) (hinj h1)

/-- **Proposition 3 (quadrilaterals)**: in a nonempty `k`-regular graph satisfying Conditions
I--II, `8 * p₄ = n * k * (k - 2)`. -/
theorem IsUniqueTriangleQuad.eight_mul_polyCount_four [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    8 * polyCount G 4 = Fintype.card V * k * (k - 2) := by
  classical
  have hprop2 := hG.two_mul_card_eq_sq_add_two hreg
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hc1 : Fintype.card V = 1 := by
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      have := Fintype.card_pos (α := V)
      omega
    rw [hc1] at hprop2
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · nlinarith
    have hp4 : polyCount G 4 = 0 := by
      rw [polyCount_def]
      exact inducedSubgraphCount_eq_zero_of_lt _ _ (by rw [hc1, Fintype.card_fin]; omega)
    rw [hc1, hk0, hp4]
  have hk2 : 2 ≤ k := hG.two_le_degree_of_nontrivial hreg
  have huniq := (isUniqueTriangleQuad_iff_unique_induced.mp hG).2
  let Q4 := ((Finset.univ : Finset V).powersetCard 4).filter
    fun S : Finset V ↦ Nonempty (cycleGraph 4 ≃g G.induce (S : Set V))
  let NonAdj := (Finset.univ : Finset (Sym2 V)).filter
    fun e ↦ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ G.Adj a b
  have hbi : Q4.biUnion (fun S ↦ S.sym2.filter
      fun e ↦ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ G.Adj a b) = NonAdj := by
    ext e
    simp only [Q4, NonAdj, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_sym2_iff, Finset.subset_univ, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hne, hna⟩; exact ⟨hne, hna⟩
    · rintro ⟨hne, hna⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr hne
      obtain ⟨S, ⟨huS, hvS, hcardS, hφ⟩, _⟩ := huniq huv (hna u v rfl)
      exact ⟨S, ⟨hcardS, hφ⟩, ⟨fun x hx ↦ by
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption, hne, hna⟩⟩
  have hdisj : (Q4 : Set (Finset V)).PairwiseDisjoint (fun S ↦ S.sym2.filter
      fun e ↦ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ G.Adj a b) := by
    intro S₁ hS₁ S₂ hS₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_sym2_iff] at he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr he₁.2.1
    simp only [Q4, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hS₁ hS₂
    obtain ⟨_, _, hS_u⟩ := huniq huv (he₁.2.2 u v rfl)
    have h1 := hS_u S₁ ⟨he₁.1 u (Sym2.mem_mk_left u v), he₁.1 v (Sym2.mem_mk_right u v),
      hS₁.1, hS₁.2⟩
    have h2 := hS_u S₂ ⟨he₂.1 u (Sym2.mem_mk_left u v), he₂.1 v (Sym2.mem_mk_right u v),
      hS₂.1, hS₂.2⟩
    exact hne (h1.trans h2.symm)
  have h2q : 2 * polyCount G 4 = NonAdj.card := by
    rw [polyCount_def, inducedSubgraphCount_def, Fintype.card_fin]
    change 2 * Q4.card = NonAdj.card
    rw [← hbi, Finset.card_biUnion hdisj]
    have hcongr : ∀ S ∈ Q4,
        (S.sym2.filter fun e ↦ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ G.Adj a b).card = 2 := by
      intro S hS
      simp only [Q4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      exact card_nonadj_pairs_in_quad ⟨hS.2, hS.1⟩
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hnonadj_sum : 2 * NonAdj.card = ∑ u : V, (Fintype.card V - (k + 1)) := by
    let P := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
    have hP_eq : P.card = 2 * NonAdj.card := by
      have hbiP : NonAdj.biUnion (fun e ↦ P.filter fun p ↦ s(p.1, p.2) = e) = P := by
        ext p
        simp only [P, NonAdj, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp
          refine ⟨s(p.1, p.2), ⟨mt Sym2.mk_isDiag_iff.mp hp.1, fun a b hab hadj ↦ ?_⟩, hp, rfl⟩
          rw [Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp.2 hadj
          · exact hp.2 hadj.symm
      have hdisjP : (NonAdj : Set (Sym2 V)).PairwiseDisjoint
          (fun e ↦ P.filter fun p ↦ s(p.1, p.2) = e) := by
        intro e₁ _ e₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
      have hcard_fib : ∀ e ∈ NonAdj, (P.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
        intro e he
        induction e using Sym2.ind with | _ a b =>
        simp only [NonAdj, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        have hfib : (P.filter fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, hxy⟩; exact hxy
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨he.1, he.2 x y rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨fun h ↦ he.1 h.symm, fun h ↦ he.2 y x rfl h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib, Finset.card_pair]
        simp [he.1]
      rw [← hbiP, Finset.card_biUnion hdisjP, Finset.sum_congr rfl hcard_fib,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hP_eq]
    have hP_fib : P = Finset.univ.biUnion (fun u : V ↦
        ((Finset.univ.erase u) \ G.neighborFinset u).image fun v ↦ (u, v)) := by
      ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, hna⟩; exact ⟨u, v, ⟨⟨hne.symm, trivial⟩, hna⟩, rfl, rfl⟩
      · rintro ⟨u', v', ⟨⟨hne, _⟩, hna⟩, rfl, rfl⟩; exact ⟨hne.symm, hna⟩
    rw [hP_fib, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro v hv
        rw [Finset.mem_erase]
        exact ⟨((G.mem_neighborFinset u v).mp hv).ne.symm, Finset.mem_univ v⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, G.card_neighborFinset_eq_degree, hreg u]
      omega
    · intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h12⟩ := hp₂
      exact hne (Prod.mk.inj h12).1.symm
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hnonadj_sum
  have hcard_ge : k + 1 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have := G.degree_lt_card_verts v₀
    rw [hreg v₀] at this
    omega
  zify [hk2, hcard_ge] at hprop2 hnonadj_sum ⊢
  have h2q_z : (2 : ℤ) * (polyCount G 4 : ℤ) = (NonAdj.card : ℤ) := by exact_mod_cast h2q
  nlinarith

/-- Proposition 3 (`p₃` over `ℝ`). -/
theorem IsUniqueTriangleQuad.polyCount_three_real [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (polyCount G 3 : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) / 6 := by
  have h : ((6 * polyCount G 3 : ℕ) : ℝ) = ((Fintype.card V * k : ℕ) : ℝ) := by
    exact_mod_cast hG.six_mul_polyCount_three hreg
  push_cast at h
  linarith

/-- Proposition 3 (`p₄` over `ℝ`). -/
theorem IsUniqueTriangleQuad.polyCount_four_real [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (polyCount G 4 : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) * ((k : ℝ) - 2) / 8 := by
  have h : ((8 * polyCount G 4 : ℕ) : ℝ) = ((Fintype.card V * k * (k - 2) : ℕ) : ℝ) := by
    exact_mod_cast hG.eight_mul_polyCount_four hreg
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hprop2 := hG.two_mul_card_eq_sq_add_two hreg
    have hc1 : Fintype.card V = 1 := by
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      have := Fintype.card_pos (α := V)
      omega
    rw [hc1] at hprop2
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · nlinarith
    have hp4 : polyCount G 4 = 0 := by
      rw [polyCount_def]
      exact inducedSubgraphCount_eq_zero_of_lt _ _ (by rw [hc1, Fintype.card_fin]; omega)
    rw [hc1, hk0, hp4]
    simp
  have hk2 : 2 ≤ k := hG.two_le_degree_of_nontrivial hreg
  push_cast [Nat.cast_sub hk2] at h
  linarith

end PolyCountAndProp3

/-! ### 2. Closed `0 1 2 2 1 0` Walks and Theorem 1 ($p_5$) -/

section Theorem1

variable {V : Type*}

/-- Closed `5`-walks `(v₀, v₁, v₂, v₃, v₄)` coded by distance string `0 1 2 2 1 0` from `v₀`
(so `v₂, v₃` are distinct from and non-adjacent to `v₀`). -/
def walks012210 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V × V × V × V) :=
  Finset.univ.filter fun w ↦
    G.Adj w.1 w.2.1 ∧ G.Adj w.2.1 w.2.2.1 ∧ G.Adj w.2.2.1 w.2.2.2.1 ∧
    G.Adj w.2.2.2.1 w.2.2.2.2 ∧ G.Adj w.2.2.2.2 w.1 ∧
    w.2.2.1 ≠ w.1 ∧ ¬ G.Adj w.1 w.2.2.1 ∧
    w.2.2.2.1 ≠ w.1 ∧ ¬ G.Adj w.1 w.2.2.2.1

/-- Membership characterization for `walks012210`. -/
@[simp]
theorem mem_walks012210_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₀ v₁ v₂ v₃ v₄ : V} :
    (v₀, v₁, v₂, v₃, v₄) ∈ walks012210 G ↔
      G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₀ ∧
      v₂ ≠ v₀ ∧ ¬ G.Adj v₀ v₂ ∧ v₃ ≠ v₀ ∧ ¬ G.Adj v₀ v₃ := by
  simp [walks012210]

/-- The `5`-vertex house graph `T₁` (`C₄` on `{0, 1, 2, 3}` plus triangle `{1, 2, 4}`, Figure 2
center). -/
def houseGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 4 ∧ j = 1) ∨ (i = 4 ∧ j = 2)

/-- Adjacency characterization for `houseGraph`. -/
@[simp]
theorem houseGraph_adj_iff (i j : Fin 5) :
    houseGraph.Adj i j ↔
      i ≠ j ∧
      (((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
        (i = 4 ∧ j = 1) ∨ (i = 4 ∧ j = 2)) ∨
       ((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 0) ∨
        (j = 4 ∧ i = 1) ∨ (j = 4 ∧ i = 2))) :=
  SimpleGraph.fromRel_adj _ i j

/-- Decidable adjacency instance for `houseGraph`. -/
instance instDecidableRelHouseGraphAdj : DecidableRel houseGraph.Adj :=
  fun i j ↦ decidable_of_iff _ (houseGraph_adj_iff i j).symm

/-- The `4`-vertex paw graph `T₂` (triangle `{1, 2, 3}` plus pendant edge `0-1`, Figure 2
right). -/
def pawGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1)

/-- Adjacency characterization for `pawGraph`. -/
@[simp]
theorem pawGraph_adj_iff (i j : Fin 4) :
    pawGraph.Adj i j ↔
      i ≠ j ∧
      (((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∨
       ((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 1))) :=
  SimpleGraph.fromRel_adj _ i j

/-- Decidable adjacency instance for `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun i j ↦ decidable_of_iff _ (pawGraph_adj_iff i j).symm

/-- The number `t₁` of induced house subgraphs `T₁` in `G`. -/
noncomputable def t1Count [Fintype V] (G : SimpleGraph V) : ℕ :=
  inducedSubgraphCount houseGraph G

/-- Definitional unfolding of `t1Count`. -/
theorem t1Count_def [Fintype V] (G : SimpleGraph V) :
    t1Count G = inducedSubgraphCount houseGraph G := by rfl

/-- The number `t₂` of induced paw subgraphs `T₂` in `G`. -/
noncomputable def t2Count [Fintype V] (G : SimpleGraph V) : ℕ :=
  inducedSubgraphCount pawGraph G

/-- Definitional unfolding of `t2Count`. -/
theorem t2Count_def [Fintype V] (G : SimpleGraph V) :
    t2Count G = inducedSubgraphCount pawGraph G := by rfl

/-- Exact count of `0 1 2 2 1 0` walks: `2 * n * k * (k - 2) ^ 2`. -/
theorem IsUniqueTriangleQuad.card_walks012210 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUniqueTriangleQuad G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (walks012210 G).card = 2 * Fintype.card V * k * (k - 2) ^ 2 := by
  classical
  let F1 (v₀ : V) : Finset V := G.neighborFinset v₀
  let F2 (v₀ v₁ : V) : Finset V :=
    (G.neighborFinset v₁).filter fun v₂ ↦ v₂ ≠ v₀ ∧ ¬ G.Adj v₀ v₂
  let F3 (v₀ v₁ v₂ : V) : Finset V :=
    (G.neighborFinset v₂).filter fun v₃ ↦ v₃ ≠ v₀ ∧ ¬ G.Adj v₀ v₃
  let F4 (v₀ v₃ : V) : Finset V := (G.commonNeighbors v₀ v₃).toFinset
  have hF1 : ∀ v₀ : V, (F1 v₀).card = k := fun v₀ ↦ by
    rw [G.card_neighborFinset_eq_degree, hreg v₀]
  have hF2 : ∀ (v₀ : V) (v₁ : V) (hv₁ : v₁ ∈ F1 v₀), (F2 v₀ v₁).card = k - 2 := by
    intro v₀ v₁ hv₁
    have hv₀₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁
    set c := hG.uniqueTrianglePartner hv₀₁
    have hfilt : F2 v₀ v₁ = G.neighborFinset v₁ \ {v₀, c} := by
      ext v₂
      simp only [F2, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨h12, hne, hna⟩ ↦ ⟨h12, ?_⟩, fun ⟨h12, hnot⟩ ↦ ⟨h12, ?_, ?_⟩⟩
      · rintro (rfl | rfl)
        · exact hne rfl
        · exact hna (hG.adj_left_uniqueTrianglePartner hv₀₁)
      · rintro rfl
        exact hnot (Or.inl rfl)
      · exact fun h02 ↦ hnot (Or.inr (hG.uniqueTrianglePartner_eq hv₀₁ h02 h12))
    have hsub : ({v₀, c} : Finset V) ⊆ G.neighborFinset v₁ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (G.mem_neighborFinset v₁ _).mpr hv₀₁.symm
      · exact (G.mem_neighborFinset v₁ _).mpr (hG.adj_right_uniqueTrianglePartner hv₀₁)
    rw [hfilt, Finset.card_sdiff_of_subset hsub,
      Finset.card_pair (hG.adj_left_uniqueTrianglePartner hv₀₁).ne,
      G.card_neighborFinset_eq_degree, hreg v₁]
  have hF3 : ∀ (v₀ v₁ : V) (hv₁ : v₁ ∈ F1 v₀) (v₂ : V) (hv₂ : v₂ ∈ F2 v₀ v₁),
      (F3 v₀ v₁ v₂).card = k - 2 := by
    intro v₀ v₁ hv₁ v₂ hv₂
    have hv₀₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁
    simp only [F2, Finset.mem_filter, mem_neighborFinset] at hv₂
    obtain ⟨hv₁₂, hv₂₀, hna₀₂⟩ := hv₂
    have hv₁_cm : v₁ ∈ G.commonNeighbors v₀ v₂ := ⟨hv₀₁, hv₁₂.symm⟩
    set w := hG.uniqueQuadPartner hv₂₀.symm hna₀₂ hv₁_cm
    have hw_spec := hG.uniqueQuadPartner_spec hv₂₀.symm hna₀₂ hv₁_cm
    have hfilt : F3 v₀ v₁ v₂ = G.neighborFinset v₂ \ {v₁, w} := by
      ext v₃
      simp only [F3, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨h23, _, hna03⟩ ↦ ⟨h23, ?_⟩, fun ⟨h23, hnot⟩ ↦ ⟨h23, ?_, ?_⟩⟩
      · rintro (rfl | rfl)
        · exact hna03 hv₀₁
        · exact hna03 hw_spec.1.1
      · rintro rfl
        exact hna₀₂ h23.symm
      · intro h03
        rcases hw_spec.2.2 v₃ ⟨h03, h23⟩ with rfl | rfl
        · exact hnot (Or.inl rfl)
        · exact hnot (Or.inr rfl)
    have hsub : ({v₁, w} : Finset V) ⊆ G.neighborFinset v₂ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (G.mem_neighborFinset v₂ _).mpr hv₁₂.symm
      · exact (G.mem_neighborFinset v₂ _).mpr hw_spec.1.2
    rw [hfilt, Finset.card_sdiff_of_subset hsub, Finset.card_pair hw_spec.2.1.symm,
      G.card_neighborFinset_eq_degree, hreg v₂]
  have hF4 : ∀ (v₀ v₁ v₂ v₃ : V) (hv₃ : v₃ ∈ F3 v₀ v₁ v₂), (F4 v₀ v₃).card = 2 := by
    intro v₀ v₁ v₂ v₃ hv₃
    simp only [F3, Finset.mem_filter] at hv₃
    rw [Set.toFinset_card, hG.card_commonNeighbors_eq_two hv₃.2.1.symm hv₃.2.2]
  have hwalks_eq : walks012210 G =
      Finset.univ.biUnion fun v₀ : V ↦
        (F1 v₀).biUnion fun v₁ ↦
          (F2 v₀ v₁).biUnion fun v₂ ↦
            (F3 v₀ v₁ v₂).biUnion fun v₃ ↦
              (F4 v₀ v₃).image fun v₄ ↦ (v₀, v₁, v₂, v₃, v₄) := by
    ext ⟨v₀, v₁, v₂, v₃, v₄⟩
    simp only [mem_walks012210_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq, F1, F2, F3, F4, Finset.mem_filter,
      mem_neighborFinset, Set.mem_toFinset, mem_commonNeighbors]
    constructor
    · rintro ⟨h01, h12, h23, h34, h40, h20, na02, h30, na03⟩
      exact ⟨v₀, v₁, h01, v₂, ⟨h12, h20, na02⟩, v₃, ⟨h23, h30, na03⟩, v₄,
        ⟨h40.symm, h34⟩, rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨_, _, h01, _, ⟨h12, h20, na02⟩, _, ⟨h23, h30, na03⟩, _,
        ⟨h40, h34⟩, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨h01, h12, h23, h34, h40.symm, h20, na02, h30, na03⟩
  rw [hwalks_eq]
  have hd0 : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint (fun v₀ : V ↦
      (F1 v₀).biUnion fun v₁ ↦ (F2 v₀ v₁).biUnion fun v₂ ↦
        (F3 v₀ v₁ v₂).biUnion fun v₃ ↦ (F4 v₀ v₃).image fun v₄ ↦ (v₀, v₁, v₂, v₃, v₄)) := by
    intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at hw₁ hw₂
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hw₁
    obtain ⟨_, _, _, _, _, _, _, _, h12⟩ := hw₂
    exact hab (Prod.mk.inj h12).1.symm
  rw [Finset.card_biUnion hd0]
  calc
    ∑ v₀ : V, ((F1 v₀).biUnion fun v₁ ↦ (F2 v₀ v₁).biUnion fun v₂ ↦
        (F3 v₀ v₁ v₂).biUnion fun v₃ ↦ (F4 v₀ v₃).image fun v₄ ↦ (v₀, v₁, v₂, v₃, v₄)).card
      = ∑ v₀ : V, ∑ v₁ ∈ F1 v₀, ∑ v₂ ∈ F2 v₀ v₁, ∑ v₃ ∈ F3 v₀ v₁ v₂, 2 := by
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        have hd1 : (F1 v₀ : Set V).PairwiseDisjoint (fun v₁ : V ↦
            (F2 v₀ v₁).biUnion fun v₂ ↦ (F3 v₀ v₁ v₂).biUnion fun v₃ ↦
              (F4 v₀ v₃).image fun v₄ ↦ (v₀, v₁, v₂, v₃, v₄)) := by
          intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          simp only [Finset.mem_biUnion, Finset.mem_image] at hw₁ hw₂
          obtain ⟨_, _, _, _, _, _, rfl⟩ := hw₁
          obtain ⟨_, _, _, _, _, _, h12⟩ := hw₂
          exact hab (Prod.mk.inj (Prod.mk.inj h12).2).1.symm
        rw [Finset.card_biUnion hd1]
        refine Finset.sum_congr rfl fun v₁ hv₁ ↦ ?_
        have hd2 : (F2 v₀ v₁ : Set V).PairwiseDisjoint (fun v₂ : V ↦
            (F3 v₀ v₁ v₂).biUnion fun v₃ ↦ (F4 v₀ v₃).image fun v₄ ↦ (v₀, v₁, v₂, v₃, v₄)) := by
          intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          simp only [Finset.mem_biUnion, Finset.mem_image] at hw₁ hw₂
          obtain ⟨_, _, _, _, rfl⟩ := hw₁
          obtain ⟨_, _, _, _, h12⟩ := hw₂
          exact hab (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h12).2).2).1.symm
        rw [Finset.card_biUnion hd2]
        refine Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
        have hd3 : (F3 v₀ v₁ v₂ : Set V).PairwiseDisjoint (fun v₃ : V ↦
            (F4 v₀ v₃).image fun v₄ ↦ (v₀, v₁, v₂, v₃, v₄)) := by
          intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          simp only [Finset.mem_image] at hw₁ hw₂
          obtain ⟨_, _, rfl⟩ := hw₁
          obtain ⟨_, _, h12⟩ := hw₂
          exact hab (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h12).2).2).2).1.symm
        rw [Finset.card_biUnion hd3]
        refine Finset.sum_congr rfl fun v₃ hv₃ ↦ ?_
        rw [Finset.card_image_of_injective _
          (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2),
          hF4 v₀ v₁ v₂ v₃ hv₃]
    _ = ∑ v₀ : V, ∑ v₁ ∈ F1 v₀, ∑ v₂ ∈ F2 v₀ v₁, (k - 2) * 2 := by
        refine Finset.sum_congr rfl fun v₀ _ ↦ Finset.sum_congr rfl fun v₁ hv₁ ↦
          Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
        rw [Finset.sum_const, hF3 v₀ v₁ hv₁ v₂ hv₂, smul_eq_mul]
    _ = ∑ v₀ : V, ∑ v₁ ∈ F1 v₀, (k - 2) * ((k - 2) * 2) := by
        refine Finset.sum_congr rfl fun v₀ _ ↦ Finset.sum_congr rfl fun v₁ hv₁ ↦ ?_
        rw [Finset.sum_const, hF2 v₀ v₁ hv₁, smul_eq_mul]
    _ = ∑ _v₀ : V, k * ((k - 2) * ((k - 2) * 2)) := by
        refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        rw [Finset.sum_const, hF1 v₀, smul_eq_mul]
    _ = 2 * Fintype.card V * k * (k - 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

end Theorem1

end Papers.arxiv_2409_10620
