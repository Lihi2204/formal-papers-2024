module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "A graph
   product and its Application", arXiv:2410.13388, https://arxiv.org/abs/2410.13388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2410_13388.Spectra

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Wiener Index and Integral Graph Criteria for the Joseph Graph Product

Formalization in Lean with standard axioms of Subsections 4.3 and 4.4 of Bishal Sonar and Ravi
Srivastava, *A graph product and its Application* (`arXiv:2410.13388`):

1. **Exact distances, transmissions, and Wiener index of `graphProd` (Subsection 4.3)**:
   exact distances `edist_graphProd_*` and `dist_graphProd_*`, vertex transmissions
   `transmission_graphProd_inl` and `transmission_graphProd_inr`, local `wienerIndex` API built on
   canonical `SimpleGraph.transmission` (without importing
   `PaperLib.Combinatorics.SimpleGraph.WienerIndex` due to an upstream `VertexSpan.Metric`
   collision with `FailedZeroForcing.Products` on `SimpleGraph.wheelGraph`), exact general Wiener
   index identity `wienerIndex_graphProd_of_connected`, sharp upper bound
   `wienerIndex_graphProd_le_of_connected`, characterization
   `wienerIndex_graphProd_eq_iff_ediam_le_two_of_connected`, repaired Theorem 4.3
   `wienerIndex_graphProd_eq_of_ediam_le_two`, and counterexamples on `K₂ ⊛ P₄`,
   `K₂ ⊛ \overline{K₂}`, and `\overline{K₂} ⊛ K₁`.
2. **Laplacian and signless Laplacian integral graphs (Subsection 4.4)**:
   `IsLaplacianIntegral`, `IsSignlessLaplacianIntegral`, characteristic-polynomial root
   characterizations, repaired Theorem 4.4
   `isLaplacianIntegral_graphProd_iff_of_isRegularOfDegree_left`, repaired Theorem 4.5
   `isSignlessLaplacianIntegral_graphProd_iff_of_isRegularOfDegree`, and concrete positive and
   negative witnesses.

## Main declarations

- **Local Wiener index API**: `Papers.arxiv_2410_13388.wienerIndex`,
  `Papers.arxiv_2410_13388.two_mul_wienerIndex`, `Papers.arxiv_2410_13388.wienerIndex_bot`,
  `Papers.arxiv_2410_13388.wienerIndex_top`,
  `Papers.arxiv_2410_13388.card_mul_pred_le_wienerIndex_add_card_edgeFinset`,
  `Papers.arxiv_2410_13388.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two`.
- **Distances and Wiener index of `graphProd`**:
  `Papers.arxiv_2410_13388.edist_graphProd_inl_inl`,
  `Papers.arxiv_2410_13388.edist_graphProd_inl_inr`,
  `Papers.arxiv_2410_13388.edist_graphProd_inr_inl`,
  `Papers.arxiv_2410_13388.edist_graphProd_inr_inr`,
  `Papers.arxiv_2410_13388.dist_graphProd_inl_inl`,
  `Papers.arxiv_2410_13388.dist_graphProd_inl_inr`,
  `Papers.arxiv_2410_13388.dist_graphProd_inr_inl`,
  `Papers.arxiv_2410_13388.dist_graphProd_inr_inr`,
  `Papers.arxiv_2410_13388.transmission_graphProd_inl`,
  `Papers.arxiv_2410_13388.transmission_graphProd_inr`,
  `Papers.arxiv_2410_13388.wienerIndex_graphProd_add_of_connected`,
  `Papers.arxiv_2410_13388.wienerIndex_graphProd_of_connected`,
  `Papers.arxiv_2410_13388.wienerIndex_graphProd_le_of_connected`,
  `Papers.arxiv_2410_13388.wienerIndex_graphProd_eq_iff_ediam_le_two_of_connected`,
  `Papers.arxiv_2410_13388.wienerIndex_graphProd_eq_of_ediam_le_two`,
  `Papers.arxiv_2410_13388.not_wienerIndex_graphProd_formula_pathGraph_four`,
  `Papers.arxiv_2410_13388.not_wienerIndex_graphProd_formula_bot_fin_two`,
  `Papers.arxiv_2410_13388.not_wienerIndex_graphProd_formula_disconnected_left`.
- **Laplacian and signless Laplacian integrality**:
  `Papers.arxiv_2410_13388.IsLaplacianIntegral`,
  `Papers.arxiv_2410_13388.IsSignlessLaplacianIntegral`,
  `Papers.arxiv_2410_13388.isLaplacianIntegral_iff_aeval_charpoly`,
  `Papers.arxiv_2410_13388.isSignlessLaplacianIntegral_iff_aeval_charpoly`,
  `Papers.arxiv_2410_13388.isLaplacianIntegral_graphProd_iff_of_isRegularOfDegree_left`,
  `Papers.arxiv_2410_13388.isSignlessLaplacianIntegral_graphProd_iff_of_isRegularOfDegree`,
  `Papers.arxiv_2410_13388.isLaplacianIntegral_graphProd_bot_fin_two_witness`,
  `Papers.arxiv_2410_13388.not_isLaplacianIntegral_graphProd_complete_two_one`,
  `Papers.arxiv_2410_13388.isSignlessLaplacianIntegral_graphProd_complete_one_four_witness`,
  `Papers.arxiv_2410_13388.not_isSignlessLaplacianIntegral_graphProd_complete_two_two`.

## Source correspondence

Corresponds to `main.tex` Subsections 4.3 and 4.4:
- Subsection 4.3 (lines 281--302): `wienerIndex_graphProd_of_connected`,
  `wienerIndex_graphProd_eq_iff_ediam_le_two_of_connected`,
  `wienerIndex_graphProd_eq_of_ediam_le_two`.
- Subsection 4.4 Theorem 4.4 (lines 307--312):
  `isLaplacianIntegral_graphProd_iff_of_isRegularOfDegree_left`.
- Subsection 4.4 Theorem 4.5 (lines 314--319):
  `isSignlessLaplacianIntegral_graphProd_iff_of_isRegularOfDegree`.

## Formalization Notes

Documents counterexamples for Subsection 4.3 (`K₂ ⊛ P₄`, `K₂ ⊛ \overline{K₂}`, and
`\overline{K₂} ⊛ K₁`, and `ediam ≤ 2` sharpness); see `README.md#formalization-notes` and
`Papers/arxiv_2410_13388/ApplicationsCounterexamples.lean` for additional counterexamples to
line 299 and Theorem 4.5.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2410_13388

/-! ### 0. Local Wiener Index API on `SimpleGraph.transmission` -/

section WienerIndexAPI

variable {V : Type*} [Fintype V]

private lemma even_double_sum_of_symm_diag_zero (f : V → V → ℕ)
    (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ v, f v v = 0) :
    Even (∑ u : V, ∑ v : V, f u v) := by
  let e := Fintype.equivFin V
  let g : Fin (Fintype.card V) → Fin (Fintype.card V) → ℕ :=
    fun i j ↦ f (e.symm i) (e.symm j)
  have h1 : (∑ u : V, ∑ v : V, f u v) =
      ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V), g p.1 p.2 := by
    calc (∑ u : V, ∑ v : V, f u v)
        = ∑ i : Fin (Fintype.card V), ∑ v : V, f (e.symm i) v :=
          (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), g i j :=
          Finset.sum_congr rfl fun _ _ ↦ (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V), g p.1 p.2 :=
          (Fintype.sum_prod_type fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦
            g p.1 p.2).symm
  have hsplit : ∀ p : Fin (Fintype.card V) × Fin (Fintype.card V),
      g p.1 p.2 = (if p.1 < p.2 then g p.1 p.2 else 0) +
        (if p.2 < p.1 then g p.1 p.2 else 0) := fun ⟨i, j⟩ ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.asymm]
    · simp [g, hdiag]
    · simp [hji, hji.asymm]
  have hcomm : (∑ p : Fin (Fintype.card V) × Fin (Fintype.card V),
        if p.2 < p.1 then g p.1 p.2 else 0) =
      ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V),
        if p.1 < p.2 then g p.1 p.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨i, j⟩ ↦ ?_
    simp [g, hsymm]
  rw [h1, Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib, hcomm, ← two_mul]
  exact even_two_mul _

/-- The Wiener index $W(G)$ of a finite simple graph `G`, defined as half the sum of all vertex
transmissions `G.transmission u` (where disconnected pairs contribute `0` via `SimpleGraph.dist`).
Defined locally to avoid an upstream `VertexSpan.Metric` import collision with
`FailedZeroForcing.Products` on `SimpleGraph.wheelGraph`. -/
@[expose]
noncomputable def wienerIndex (G : SimpleGraph V) : ℕ :=
  (∑ u : V, G.transmission u) / 2

/-- Definitional unfolding of `wienerIndex`. -/
theorem wienerIndex_def (G : SimpleGraph V) :
    wienerIndex G = (∑ u : V, G.transmission u) / 2 := rfl

private lemma even_sum_transmission (G : SimpleGraph V) :
    Even (∑ u : V, G.transmission u) := by
  simp_rw [SimpleGraph.transmission_def]
  exact even_double_sum_of_symm_diag_zero G.dist (fun _ _ ↦ G.dist_comm) (fun _ ↦ G.dist_self)

/-- Twice the Wiener index equals the sum of all vertex transmissions. -/
theorem two_mul_wienerIndex (G : SimpleGraph V) :
    2 * wienerIndex G = ∑ u : V, G.transmission u := by
  rw [wienerIndex_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_sum_transmission G))

/-- The empty simple graph on any finite vertex type has Wiener index `0`. -/
@[simp]
theorem wienerIndex_bot : wienerIndex (⊥ : SimpleGraph V) = 0 := by
  rw [wienerIndex_def]; simp

/-- The complete graph `⊤` on `V` has Wiener index `|V| * (|V| - 1) / 2`. -/
theorem wienerIndex_top :
    wienerIndex (⊤ : SimpleGraph V) = Fintype.card V * (Fintype.card V - 1) / 2 := by
  rw [wienerIndex_def]; simp [SimpleGraph.transmission_top]

omit [Fintype V] in
private lemma connected_one_lt_dist_of_ne_of_not_adj {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v) :
    2 ≤ G.dist u v := by
  have hpos : 0 < G.dist u v := hG.pos_dist_of_ne hne
  have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hna (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

private lemma transmission_eq_degree_add_sum_nonneighbors [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.transmission v =
      G.degree v + ∑ u ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v u := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hsplit : Finset.univ.erase v =
      G.neighborFinset v ∪ ((Finset.univ.erase v) \ G.neighborFinset v) :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint (G.neighborFinset v) ((Finset.univ.erase v) \ G.neighborFinset v) :=
    disjoint_sdiff_self_right
  rw [SimpleGraph.transmission_def,
    ← Finset.add_sum_erase Finset.univ (fun u ↦ G.dist v u) (Finset.mem_univ v),
    SimpleGraph.dist_self, zero_add]
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  have hdeg : ∑ u ∈ G.neighborFinset v, G.dist v u = G.degree v := by
    have h1 : ∀ u ∈ G.neighborFinset v, G.dist v u = 1 := fun u hu ↦
      SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v u).mp hu)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [hdeg]

private lemma card_neighborFinset_add_nonneighbors [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v + #((Finset.univ.erase v) \ G.neighborFinset v) = Fintype.card V - 1 := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hcard : #(Finset.univ.erase v) = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [← hcard, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset hsub]
  have hle : #(G.neighborFinset v) ≤ #(Finset.univ.erase v) := Finset.card_le_card hsub
  omega

private lemma two_mul_card_sub_one_le_transmission_add_degree {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    2 * (Fintype.card V - 1) ≤ G.transmission v + G.degree v := by
  classical
  let R := (Finset.univ.erase v) \ G.neighborFinset v
  have htr := transmission_eq_degree_add_sum_nonneighbors G v
  have hcard := card_neighborFinset_add_nonneighbors G v
  have hsum : 2 * #R ≤ ∑ u ∈ R, G.dist v u := by
    calc 2 * #R = ∑ _u ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ R, G.dist v u := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
        exact connected_one_lt_dist_of_ne_of_not_adj hG hu.1.1.symm hu.2
  change G.transmission v = G.degree v + ∑ u ∈ R, G.dist v u at htr
  change G.degree v + #R = Fintype.card V - 1 at hcard
  omega

private lemma transmission_eq_two_mul_card_sub_two_sub_degree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    G.transmission v = 2 * (Fintype.card V - 1) - G.degree v ↔ G.eccent v ≤ 2 := by
  classical
  let R := (Finset.univ.erase v) \ G.neighborFinset v
  have htr : G.transmission v = G.degree v + ∑ u ∈ R, G.dist v u :=
    transmission_eq_degree_add_sum_nonneighbors G v
  have hcard : G.degree v + #R = Fintype.card V - 1 := card_neighborFinset_add_nonneighbors G v
  have hdeg_le : G.degree v ≤ 2 * (Fintype.card V - 1) := by omega
  have hge : ∀ u ∈ R, 2 ≤ G.dist v u := fun u hu ↦ by
    rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    exact connected_one_lt_dist_of_ne_of_not_adj hG hu.1.1.symm hu.2
  have hR_eq : (G.transmission v = 2 * (Fintype.card V - 1) - G.degree v) ↔
      (∑ u ∈ R, G.dist v u = ∑ _u ∈ R, 2) := by
    rw [htr, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  rw [hR_eq, eq_comm, Finset.sum_eq_sum_iff_of_le hge, SimpleGraph.eccent_le_iff]
  constructor
  · intro h u
    rw [← (hG v u).coe_dist_eq_edist]
    have hle : G.dist v u ≤ 2 := by
      rcases eq_or_ne u v with rfl | huv
      · simp
      · by_cases hadj : G.Adj v u
        · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; decide
        · have huR : u ∈ R := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩,
              (G.mem_neighborFinset v u).not.mpr hadj⟩
          exact (h u huR).symm.le
    exact_mod_cast hle
  · intro h u hu
    have hle : G.dist v u ≤ 2 := by
      have hu' := h u
      rw [← (hG v u).coe_dist_eq_edist] at hu'
      exact_mod_cast hu'
    exact le_antisymm (hge u hu) hle

/-- **Wiener-edge lower bound**: in any connected finite simple graph `G`,
`|V| * (|V| - 1) ≤ wienerIndex G + #G.edgeFinset`. -/
theorem card_mul_pred_le_wienerIndex_add_card_edgeFinset {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) ≤ wienerIndex G + #G.edgeFinset := by
  have hsum : ∑ _v : V, (2 * (Fintype.card V - 1)) ≤ ∑ v : V, (G.transmission v + G.degree v) :=
    Finset.sum_le_sum fun v _ ↦ two_mul_card_sub_one_le_transmission_add_degree hG v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    ← two_mul_wienerIndex G, G.sum_degrees_eq_twice_card_edges] at hsum
  have hring : Fintype.card V * (2 * (Fintype.card V - 1)) =
      2 * (Fintype.card V * (Fintype.card V - 1)) := by ring
  rw [hring] at hsum
  omega

/-- Equality holds in `card_mul_pred_le_wienerIndex_add_card_edgeFinset` if and only if
`G.ediam ≤ 2`. -/
theorem card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) = wienerIndex G + #G.edgeFinset ↔ G.ediam ≤ 2 := by
  have hle : ∀ v ∈ (Finset.univ : Finset V),
      2 * (Fintype.card V - 1) ≤ G.transmission v + G.degree v :=
    fun v _ ↦ two_mul_card_sub_one_le_transmission_add_degree hG v
  have hlhs : 2 * (Fintype.card V * (Fintype.card V - 1)) =
      ∑ _v : V, (2 * (Fintype.card V - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hrhs : 2 * (wienerIndex G + #G.edgeFinset) =
      ∑ v : V, (G.transmission v + G.degree v) := by
    rw [Finset.sum_add_distrib, ← two_mul_wienerIndex G, G.sum_degrees_eq_twice_card_edges]; ring
  have hmul : (Fintype.card V * (Fintype.card V - 1) = wienerIndex G + #G.edgeFinset) ↔
      (∑ _v : V, (2 * (Fintype.card V - 1)) = ∑ v : V, (G.transmission v + G.degree v)) := by
    rw [← hlhs, ← hrhs]
    omega
  rw [hmul, Finset.sum_eq_sum_iff_of_le hle, SimpleGraph.ediam_le_iff]
  constructor
  · intro h u v
    have hdeg_le : G.degree u ≤ 2 * (Fintype.card V - 1) := by
      have := G.degree_lt_card_verts u
      omega
    have heq : G.transmission u = 2 * (Fintype.card V - 1) - G.degree u := by
      have := h u (Finset.mem_univ u)
      omega
    exact ((transmission_eq_two_mul_card_sub_two_sub_degree_iff hG u).mp heq) |>
      (SimpleGraph.eccent_le_iff u 2).mp <| v
  · intro h v _
    have hecc : G.eccent v ≤ 2 := (SimpleGraph.eccent_le_iff v 2).mpr fun w ↦ h v w
    have heq := (transmission_eq_two_mul_card_sub_two_sub_degree_iff hG v).mpr hecc
    have hdeg_le : G.degree v ≤ 2 * (Fintype.card V - 1) := by
      have := G.degree_lt_card_verts v
      omega
    omega

end WienerIndexAPI

/-! ### 1. Exact Distances, Transmissions, and Wiener Index of `graphProd` -/

section GraphProdDistances

variable {V₁ V₂ : Type*}

private def prodProj : (V₁ × V₂) ⊕ (V₁ × V₂) → V₁
  | .inl p => p.1
  | .inr p => p.1

private lemma layer_ite_le (a b c : Bool) :
    (if a ≠ c then (1 : ℕ∞) else 0) ≤ (if b ≠ c then 1 else 0) + 1 := by
  cases a <;> cases b <;> cases c <;> simp

private lemma edist_proj_add_layer_le_walk_length {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    ∀ {x y : (V₁ × V₂) ⊕ (V₁ × V₂)} (w : (graphProd G₁ G₂).Walk x y),
      G₁.edist (prodProj x) (prodProj y) + (if x.isLeft ≠ y.isLeft then (1 : ℕ∞) else 0) ≤
        w.length
  | x, _, .nil => by simp
  | a, y, @SimpleGraph.Walk.cons _ _ _ b _ hadj w' => by
      have ih := edist_proj_add_layer_le_walk_length w'
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      rcases a with p | p <;> rcases b with q | q
      · have htri : G₁.edist p.1 (prodProj y) ≤ 1 + G₁.edist q.1 (prodProj y) :=
          G₁.edist_triangle.trans <| add_le_add_left
            (SimpleGraph.edist_eq_one_iff_adj.mpr (graphProd_adj_inl_inl.mp hadj)).le _
        have hstep := add_le_add_left htri
          (if (Sum.inl q : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft ≠ y.isLeft then (1 : ℕ∞) else 0)
        have hl : (Sum.inl p : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft =
            (Sum.inl q : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft := rfl
        dsimp only [prodProj] at ih ⊢; rw [hl]
        exact (hstep.trans_eq (by ac_rfl)).trans ((add_le_add_right ih 1).trans_eq (add_comm _ _))
      · have hEq : p.1 = q.1 := graphProd_adj_inl_inr.mp hadj
        have h1 := add_le_add_right
          (layer_ite_le (Sum.inl p : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft
            (Sum.inr q : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft y.isLeft) (G₁.edist q.1 (prodProj y))
        dsimp only [prodProj] at ih ⊢; rw [hEq]
        exact (h1.trans_eq (add_assoc _ _ _).symm).trans (add_le_add_left ih 1)
      · have hEq : p.1 = q.1 := graphProd_adj_inr_inl.mp hadj
        have h1 := add_le_add_right
          (layer_ite_le (Sum.inr p : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft
            (Sum.inl q : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft y.isLeft) (G₁.edist q.1 (prodProj y))
        dsimp only [prodProj] at ih ⊢; rw [hEq]
        exact (h1.trans_eq (add_assoc _ _ _).symm).trans (add_le_add_left ih 1)
      · have hEq : p.1 = q.1 := (graphProd_adj_inr_inr.mp hadj).1
        have hl : (Sum.inr p : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft =
            (Sum.inr q : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft := rfl
        have hle : G₁.edist (prodProj (.inr p)) (prodProj y) +
              (if (Sum.inr p : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft ≠ y.isLeft then (1 : ℕ∞) else 0) ≤
              w'.length := by
          dsimp only [prodProj] at ih ⊢; rw [hEq, hl]; exact ih
        exact hle.trans le_self_add

private lemma edist_proj_add_two_le_walk_length_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : (V₁ × V₂) ⊕ (V₁ × V₂)} (w : (graphProd G₁ G₂).Walk x y) :
    ∀ {p q : V₁ × V₂}, x = .inr p → y = .inr q → p.1 ≠ q.1 →
      G₁.edist p.1 q.1 + 2 ≤ w.length := by
  induction w with
  | nil => intro p q hx hy hne; subst hx; cases hy; exact (hne rfl).elim
  | @cons a b _ hadj w' ih =>
      intro p q hx hy hne; subst hx; subst hy
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      rcases b with b' | b'
      · have hEq : p.1 = b'.1 := graphProd_adj_inr_inl.mp hadj
        have hw' := edist_proj_add_layer_le_walk_length w'
        have hdiff : (Sum.inl b' : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft ≠
            (Sum.inr q : (V₁ × V₂) ⊕ (V₁ × V₂)).isLeft := by simp
        dsimp only [prodProj] at hw'
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdiff).elim] at hw'
        rw [hEq, ← one_add_one_eq_two, ← add_assoc]
        exact add_le_add_left hw' 1
      · have hEq : p.1 = b'.1 := (graphProd_adj_inr_inr.mp hadj).1
        rw [hEq]; exact (ih rfl rfl (hEq ▸ hne)).trans le_self_add

private lemma edist_graphProd_inl_inl_le_walk (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∀ {a b : V₁} (q : G₁.Walk a b), a ≠ b → ∀ wa wb : V₂,
      (graphProd G₁ G₂).edist (.inl (a, wa)) (.inl (b, wb)) ≤ q.length
  | _, _, .nil, hne, _, _ => (hne rfl).elim
  | a, _, @SimpleGraph.Walk.cons _ _ _ c b hadj q', _, wa, wb => by
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      by_cases hc : c = b
      · subst hc
        have h1 : (graphProd G₁ G₂).edist (.inl (a, wa)) (.inl (c, wb)) = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr (graphProd_adj_inl_inl.mpr hadj)
        rw [h1]
        exact le_add_self
      · have h1 : (graphProd G₁ G₂).edist (.inl (a, wa)) (.inl (c, wa)) = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr (graphProd_adj_inl_inl.mpr hadj)
        calc (graphProd G₁ G₂).edist (.inl (a, wa)) (.inl (b, wb))
            ≤ (graphProd G₁ G₂).edist (.inl (a, wa)) (.inl (c, wa)) +
                (graphProd G₁ G₂).edist (.inl (c, wa)) (.inl (b, wb)) :=
              (graphProd G₁ G₂).edist_triangle
          _ = (graphProd G₁ G₂).edist (.inl (c, wa)) (.inl (b, wb)) + 1 := by
              rw [h1, add_comm]
          _ ≤ (q'.length : ℕ∞) + 1 :=
              add_le_add_left (edist_graphProd_inl_inl_le_walk G₁ G₂ q' hc wa wb) 1

private lemma edist_graphProd_inl_inl_le_of_ne (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u₁ u₂ : V₁} (hu : u₁ ≠ u₂) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).edist (.inl (u₁, w₁)) (.inl (u₂, w₂)) ≤ G₁.edist u₁ u₂ :=
  le_iInf fun p ↦ edist_graphProd_inl_inl_le_walk G₁ G₂ p hu w₁ w₂

/-- Exact extended distance between two first-layer vertices `.inl (u₁, w₁)` and `.inl (u₂, w₂)`
in `graphProd G₁ G₂`. -/
theorem edist_graphProd_inl_inl [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).edist (.inl (u₁, w₁)) (.inl (u₂, w₂)) =
      if u₁ = u₂ ∧ w₁ ≠ w₂ then 2 else G₁.edist u₁ u₂ := by
  by_cases hu : u₁ = u₂
  · subst hu
    by_cases hw : w₁ = w₂
    · subst hw; simp
    · simp only [true_and, hw, ne_eq, not_false_eq_true, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · exact (graphProd G₁ G₂).edist_triangle.trans_eq (by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr (show (graphProd G₁ G₂).Adj (.inl (u₁, w₁))
            (.inr (u₁, w₁)) from rfl), SimpleGraph.edist_eq_one_iff_adj.mpr (show
            (graphProd G₁ G₂).Adj (.inr (u₁, w₁)) (.inl (u₁, w₂)) from rfl), one_add_one_eq_two])
      · by_contra! hlt
        rw [← one_add_one_eq_two] at hlt
        rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt) with
          hadj | heq
        · exact G₁.loopless.irrefl u₁ (graphProd_adj_inl_inl.mp hadj)
        · exact hw (Prod.ext_iff.mp (Sum.inl.inj heq)).2
  · simp only [hu, false_and, ↓reduceIte]
    refine le_antisymm (edist_graphProd_inl_inl_le_of_ne G₁ G₂ hu w₁ w₂) (le_iInf fun w ↦ ?_)
    simpa [prodProj] using edist_proj_add_layer_le_walk_length w

/-- Exact extended distance between `.inl (u₁, w₁)` and `.inr (u₂, w₂)` in `graphProd G₁ G₂`. -/
theorem edist_graphProd_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).edist (.inl (u₁, w₁)) (.inr (u₂, w₂)) = G₁.edist u₁ u₂ + 1 := by
  refine le_antisymm ?_ (le_iInf fun w ↦ ?_)
  · by_cases hu : u₁ = u₂
    · subst hu; rw [SimpleGraph.edist_eq_one_iff_adj.mpr (by simp), SimpleGraph.edist_self,
        zero_add]
    · have h2 : (graphProd G₁ G₂).edist (.inl (u₂, w₂)) (.inr (u₂, w₂)) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (by simp)
      exact (graphProd G₁ G₂).edist_triangle.trans
        (by rw [h2]; exact add_le_add_left (edist_graphProd_inl_inl_le_of_ne G₁ G₂ hu w₁ w₂) 1)
  · simpa [prodProj] using edist_proj_add_layer_le_walk_length w

/-- Exact extended distance between `.inr (u₁, w₁)` and `.inl (u₂, w₂)` in `graphProd G₁ G₂`. -/
theorem edist_graphProd_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).edist (.inr (u₁, w₁)) (.inl (u₂, w₂)) = G₁.edist u₁ u₂ + 1 := by
  rw [SimpleGraph.edist_comm, edist_graphProd_inl_inr, SimpleGraph.edist_comm]

/-- Exact extended distance between two second-layer vertices `.inr (u₁, w₁)` and `.inr (u₂, w₂)`
in `graphProd G₁ G₂`. -/
theorem edist_graphProd_inr_inr [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).edist (.inr (u₁, w₁)) (.inr (u₂, w₂)) =
      if u₁ = u₂ then (if w₁ = w₂ then 0 else if G₂.Adj w₁ w₂ then 1 else 2)
      else G₁.edist u₁ u₂ + 2 := by
  by_cases hu : u₁ = u₂
  · subst hu; simp only [↓reduceIte]
    by_cases hw : w₁ = w₂
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      by_cases hadj : G₂.Adj w₁ w₂
      · simp only [hadj, ↓reduceIte]; exact SimpleGraph.edist_eq_one_iff_adj.mpr ⟨rfl, hadj⟩
      · simp only [hadj, ↓reduceIte]
        refine le_antisymm ?_ ?_
        · exact (graphProd G₁ G₂).edist_triangle.trans_eq (by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr (show (graphProd G₁ G₂).Adj
                (.inr (u₁, w₁)) (.inl (u₁, w₁)) from rfl),
              SimpleGraph.edist_eq_one_iff_adj.mpr (show (graphProd G₁ G₂).Adj
                (.inl (u₁, w₁)) (.inr (u₁, w₂)) from rfl), one_add_one_eq_two])
        · by_contra! hlt
          rw [← one_add_one_eq_two] at hlt
          rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt) with
            hbad | heq
          · exact hadj (graphProd_adj_inr_inr.mp hbad).2
          · exact hw (Prod.ext_iff.mp (Sum.inr.inj heq)).2
  · simp only [hu, ↓reduceIte]
    refine le_antisymm ?_
      (le_iInf fun w ↦ edist_proj_add_two_le_walk_length_inr w rfl rfl hu)
    have h1 : (graphProd G₁ G₂).edist (.inr (u₁, w₁)) (.inl (u₁, w₁)) = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (by simp)
    exact (graphProd G₁ G₂).edist_triangle.trans_eq (by
      rw [h1, edist_graphProd_inl_inr, ← one_add_one_eq_two]; ac_rfl)

/-- Exact `ℕ`-valued distance between two first-layer vertices `.inl (u₁, w₁)` and `.inl (u₂, w₂)`
in `graphProd G₁ G₂`. -/
theorem dist_graphProd_inl_inl [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).dist (.inl (u₁, w₁)) (.inl (u₂, w₂)) =
      if u₁ = u₂ ∧ w₁ ≠ w₂ then 2 else G₁.dist u₁ u₂ := by
  rw [SimpleGraph.dist, edist_graphProd_inl_inl]
  split_ifs <;> simp [SimpleGraph.dist]

/-- Exact `ℕ`-valued distance between `.inl (u₁, w₁)` and `.inr (u₂, w₂)` in `graphProd G₁ G₂`
when `u₁` and `u₂` are reachable in `G₁`. -/
theorem dist_graphProd_inl_inr_of_reachable {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    {u₁ u₂ : V₁} (h : G₁.Reachable u₁ u₂) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).dist (.inl (u₁, w₁)) (.inr (u₂, w₂)) = G₁.dist u₁ u₂ + 1 := by
  rw [SimpleGraph.dist, edist_graphProd_inl_inr,
    ENat.toNat_add (SimpleGraph.edist_ne_top_iff_reachable.mpr h) ENat.one_ne_top,
    ENat.toNat_one, SimpleGraph.dist]

/-- Exact `ℕ`-valued distance between `.inl (u₁, w₁)` and `.inr (u₂, w₂)` in `graphProd G₁ G₂`
when `G₁` is connected. -/
theorem dist_graphProd_inl_inr {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    (hG₁ : G₁.Connected) (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).dist (.inl (u₁, w₁)) (.inr (u₂, w₂)) = G₁.dist u₁ u₂ + 1 :=
  dist_graphProd_inl_inr_of_reachable G₂ (hG₁ u₁ u₂) w₁ w₂

/-- Exact `ℕ`-valued distance between `.inr (u₁, w₁)` and `.inl (u₂, w₂)` in `graphProd G₁ G₂`
when `u₁` and `u₂` are reachable in `G₁`. -/
theorem dist_graphProd_inr_inl_of_reachable {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    {u₁ u₂ : V₁} (h : G₁.Reachable u₁ u₂) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).dist (.inr (u₁, w₁)) (.inl (u₂, w₂)) = G₁.dist u₁ u₂ + 1 := by
  rw [SimpleGraph.dist_comm, dist_graphProd_inl_inr_of_reachable G₂ h.symm, SimpleGraph.dist_comm]

/-- Exact `ℕ`-valued distance between `.inr (u₁, w₁)` and `.inl (u₂, w₂)` in `graphProd G₁ G₂`
when `G₁` is connected. -/
theorem dist_graphProd_inr_inl {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    (hG₁ : G₁.Connected) (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).dist (.inr (u₁, w₁)) (.inl (u₂, w₂)) = G₁.dist u₁ u₂ + 1 :=
  dist_graphProd_inr_inl_of_reachable G₂ (hG₁ u₁ u₂) w₁ w₂

/-- Exact `ℕ`-valued distance between second-layer vertices `.inr (u₁, w₁)` and `.inr (u₂, w₂)`
in `graphProd G₁ G₂` when `u₁` and `u₂` are reachable in `G₁`. -/
theorem dist_graphProd_inr_inr_of_reachable [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    {u₁ u₂ : V₁} (h : G₁.Reachable u₁ u₂) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).dist (.inr (u₁, w₁)) (.inr (u₂, w₂)) =
      if u₁ = u₂ then (if w₁ = w₂ then 0 else if G₂.Adj w₁ w₂ then 1 else 2)
      else G₁.dist u₁ u₂ + 2 := by
  rw [SimpleGraph.dist, edist_graphProd_inr_inr]
  split_ifs
  · simp
  · simp
  · decide
  · rw [ENat.toNat_add (SimpleGraph.edist_ne_top_iff_reachable.mpr h) (by simp), SimpleGraph.dist]
    rfl

/-- Exact `ℕ`-valued distance between second-layer vertices `.inr (u₁, w₁)` and `.inr (u₂, w₂)`
in `graphProd G₁ G₂` when `G₁` is connected. -/
theorem dist_graphProd_inr_inr [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (hG₁ : G₁.Connected) (u₁ u₂ : V₁) (w₁ w₂ : V₂) :
    (graphProd G₁ G₂).dist (.inr (u₁, w₁)) (.inr (u₂, w₂)) =
      if u₁ = u₂ then (if w₁ = w₂ then 0 else if G₂.Adj w₁ w₂ then 1 else 2)
      else G₁.dist u₁ u₂ + 2 :=
  dist_graphProd_inr_inr_of_reachable G₂ (hG₁ u₁ u₂) w₁ w₂

end GraphProdDistances

/-! ### 2. Transmissions and Wiener Index of `graphProd` -/

section WienerIndex

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

private lemma sum_ite_ne_const {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℕ) :
    (∑ x : α, if a = x then 0 else c) = c * (Fintype.card α - 1) := by
  have hfilt : (Finset.univ.filter fun x : α ↦ ¬ a = x) = Finset.univ.erase a := by
    ext x; simp [ne_comm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hfilt,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, smul_eq_mul, mul_comm]

private lemma sum_dist_add_one {G₁ : SimpleGraph V₁} (u₁ : V₁) :
    (∑ u₂ : V₁, ∑ _w₂ : V₂, (G₁.dist u₁ u₂ + 1)) =
      Fintype.card V₂ * G₁.transmission u₁ + Fintype.card V₁ * Fintype.card V₂ := by
  have hterm : ∀ u₂ : V₁, (∑ _w₂ : V₂, (G₁.dist u₁ u₂ + 1)) =
      Fintype.card V₂ * G₁.dist u₁ u₂ + Fintype.card V₂ := fun u₂ ↦ by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← SimpleGraph.transmission_def,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Vertex transmission of a first-layer vertex `.inl (u₁, w₁)` in `graphProd G₁ G₂` when `G₁` is
connected. -/
theorem transmission_graphProd_inl {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    (hG₁ : G₁.Connected) (u₁ : V₁) (w₁ : V₂) :
    (graphProd G₁ G₂).transmission (.inl (u₁, w₁)) =
      2 * Fintype.card V₂ * G₁.transmission u₁ + 2 * (Fintype.card V₂ - 1) +
        Fintype.card V₁ * Fintype.card V₂ := by
  classical
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hinl :
      (∑ u₂ : V₁, ∑ w₂ : V₂, (graphProd G₁ G₂).dist (.inl (u₁, w₁)) (.inl (u₂, w₂))) =
        Fintype.card V₂ * G₁.transmission u₁ + 2 * (Fintype.card V₂ - 1) := by
    have hsplit : ∀ u₂ : V₁,
        (∑ w₂ : V₂, (graphProd G₁ G₂).dist (.inl (u₁, w₁)) (.inl (u₂, w₂))) =
          Fintype.card V₂ * G₁.dist u₁ u₂ +
            (if u₁ = u₂ then 2 * (Fintype.card V₂ - 1) else 0) := fun u₂ ↦ by
      simp_rw [dist_graphProd_inl_inl]
      by_cases hu : u₁ = u₂
      · subst hu; simp only [true_and, ↓reduceIte, SimpleGraph.dist_self, mul_zero, zero_add]
        simpa [ne_comm] using sum_ite_ne_const w₁ 2
      · simp [hu]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← SimpleGraph.transmission_def]
    simp
  simp_rw [dist_graphProd_inl_inr G₂ hG₁, sum_dist_add_one u₁, hinl]; ring

/-- Vertex transmission of a second-layer vertex `.inr (u₁, w₁)` in `graphProd G₁ G₂` when `G₁` is
connected. -/
theorem transmission_graphProd_inr {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] (hG₁ : G₁.Connected) (u₁ : V₁) (w₁ : V₂) :
    (graphProd G₁ G₂).transmission (.inr (u₁, w₁)) =
      2 * Fintype.card V₂ * G₁.transmission u₁ + Fintype.card V₁ * Fintype.card V₂ +
        2 * (Fintype.card V₁ - 1) * Fintype.card V₂ +
        (2 * (Fintype.card V₂ - 1) - G₂.degree w₁) := by
  classical
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hfiber : (∑ w₂ : V₂, (if w₁ = w₂ then 0 else if G₂.Adj w₁ w₂ then 1 else 2)) =
      2 * (Fintype.card V₂ - 1) - G₂.degree w₁ := by
    have hsum_eq := Finset.sum_congr rfl fun w₂ (_ : w₂ ∈ Finset.univ) ↦ show
        (if w₁ = w₂ then 0 else if G₂.Adj w₁ w₂ then 1 else 2) +
          (if G₂.Adj w₁ w₂ then 1 else 0) = if w₁ = w₂ then 0 else 2 by
      by_cases hw : w₁ = w₂
      · subst hw; simp
      · by_cases hadj : G₂.Adj w₁ w₂ <;> simp [hw, hadj]
    rw [Finset.sum_add_distrib, show (∑ w₂ : V₂, if G₂.Adj w₁ w₂ then 1 else 0) = G₂.degree w₁ by
      simpa using (G₂.degree_eq_sum_if_adj (R := ℕ) w₁).symm, sum_ite_ne_const w₁ 2] at hsum_eq
    omega
  have hsplit : ∀ u₂ : V₁,
      (∑ w₂ : V₂, (graphProd G₁ G₂).dist (.inr (u₁, w₁)) (.inr (u₂, w₂))) =
        Fintype.card V₂ * G₁.dist u₁ u₂ +
          (if u₁ = u₂ then 2 * (Fintype.card V₂ - 1) - G₂.degree w₁ else 2 * Fintype.card V₂) :=
    fun u₂ ↦ by
    simp_rw [dist_graphProd_inr_inr G₂ hG₁]
    by_cases hu : u₁ = u₂
    · subst hu; simp [hfiber]
    · simp only [hu, ↓reduceIte, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hfil1 : (Finset.univ.filter fun u₂ : V₁ ↦ u₁ = u₂) = {u₁} := by ext; simp [eq_comm]
  have hfil2 : (Finset.univ.filter fun u₂ : V₁ ↦ ¬ u₁ = u₂) = Finset.univ.erase u₁ := by
    ext; simp [ne_comm]
  simp_rw [dist_graphProd_inr_inl G₂ hG₁, sum_dist_add_one u₁, hsplit, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← SimpleGraph.transmission_def, Finset.sum_ite, hfil1, hfil2,
    Finset.sum_singleton, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul]
  ring

private lemma card_edgeFinset_le_card_mul_pred (G : SimpleGraph V₂) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ Fintype.card V₂ * (Fintype.card V₂ - 1) := by
  have hle : ∑ v : V₂, G.degree v ≤ ∑ _v : V₂, (Fintype.card V₂ - 1) :=
    Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

/-- Additive form of the exact Wiener index identity for `graphProd G₁ G₂` when `G₁` is
connected and `V₂` is nonempty. -/
theorem wienerIndex_graphProd_add_of_connected [Nonempty V₂] {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (hG₁ : G₁.Connected) :
    wienerIndex (graphProd G₁ G₂) + Fintype.card V₁ * #G₂.edgeFinset +
        2 * Fintype.card V₁ * Fintype.card V₂ =
      4 * Fintype.card V₂ ^ 2 * wienerIndex G₁ + Fintype.card V₁ * Fintype.card V₂ ^ 2 +
        2 * (Fintype.card V₁ * Fintype.card V₂) ^ 2 := by
  have hdeg : (∑ w : V₂, (2 * (Fintype.card V₂ - 1) - G₂.degree w)) + 2 * #G₂.edgeFinset =
      2 * Fintype.card V₂ * (Fintype.card V₂ - 1) := by
    have hadd : ∑ w : V₂, ((2 * (Fintype.card V₂ - 1) - G₂.degree w) + G₂.degree w) =
        ∑ _w : V₂, (2 * (Fintype.card V₂ - 1)) :=
      Finset.sum_congr rfl fun w _ ↦
        Nat.sub_add_cancel (by have := G₂.degree_lt_card_verts w; omega)
    rw [Finset.sum_add_distrib, G₂.sum_degrees_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hadd; linarith
  have htr : 2 * wienerIndex (graphProd G₁ G₂) =
      4 * Fintype.card V₂ ^ 2 * (2 * wienerIndex G₁) +
        Fintype.card V₁ * Fintype.card V₂ *
          (2 * (Fintype.card V₂ - 1) + 2 * Fintype.card V₁ * Fintype.card V₂ +
            2 * (Fintype.card V₁ - 1) * Fintype.card V₂) +
        Fintype.card V₁ * (∑ w : V₂, (2 * (Fintype.card V₂ - 1) - G₂.degree w)) := by
    rw [two_mul_wienerIndex (graphProd G₁ G₂), Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp_rw [transmission_graphProd_inl G₂ hG₁, transmission_graphProd_inr G₂ hG₁]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum, ← two_mul_wienerIndex G₁]; ring
  have : Nonempty V₁ := hG₁.nonempty
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (Fintype.card_pos (α := V₁))
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Fintype.card_pos (α := V₂))
  rw [hb] at hdeg; rw [ha, hb] at htr ⊢; simp only [Nat.add_sub_cancel_left] at hdeg htr ⊢
  have hmul := congrArg ((1 + a) * ·) hdeg
  exact Nat.mul_left_cancel (by omega : 0 < 2) (by nlinarith)

/-- Exact Wiener index of `graphProd G₁ G₂` for connected `G₁` and nonempty finite `G₂`. -/
theorem wienerIndex_graphProd_of_connected [Nonempty V₂] {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (hG₁ : G₁.Connected) :
    wienerIndex (graphProd G₁ G₂) =
      4 * Fintype.card V₂ ^ 2 * wienerIndex G₁ +
        Fintype.card V₁ * (Fintype.card V₂ * (Fintype.card V₂ - 1) - #G₂.edgeFinset) +
        Fintype.card V₁ * Fintype.card V₂ * (2 * Fintype.card V₁ * Fintype.card V₂ - 1) := by
  have hadd := wienerIndex_graphProd_add_of_connected G₂ hG₁
  have he₂ := card_edgeFinset_le_card_mul_pred G₂
  have : Nonempty V₁ := hG₁.nonempty
  have hn : 1 ≤ 2 * Fintype.card V₁ * Fintype.card V₂ := by
    have := Fintype.card_pos (α := V₁); have := Fintype.card_pos (α := V₂); nlinarith
  have hn₂ : 1 ≤ Fintype.card V₂ := Fintype.card_pos
  zify [he₂, hn₂, hn] at hadd ⊢
  have hW : (wienerIndex (graphProd G₁ G₂) : ℤ) =
      4 * Fintype.card V₂ ^ 2 * wienerIndex G₁ + Fintype.card V₁ * Fintype.card V₂ ^ 2 +
        2 * (Fintype.card V₁ * Fintype.card V₂) ^ 2 -
        (Fintype.card V₁ * #G₂.edgeFinset + 2 * Fintype.card V₁ * Fintype.card V₂) := by linarith
  rw [hW]; ring

/-- For connected `G`, `|V|(|V| - 1) - |E(G)| = W(G)` holds if and only if `G.ediam ≤ 2`. -/
theorem card_mul_pred_sub_card_edgeFinset_eq_wienerIndex_iff_ediam_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) - #G.edgeFinset = wienerIndex G ↔ G.ediam ≤ 2 := by
  have he := card_edgeFinset_le_card_mul_pred G
  rw [← card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two hG]
  constructor <;> intro h <;> omega

/-- Upper bound on the Wiener index of `graphProd G₁ G₂` when both factors are connected. -/
theorem wienerIndex_graphProd_le_of_connected [Nonempty V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    wienerIndex (graphProd G₁ G₂) ≤
      4 * Fintype.card V₂ ^ 2 * wienerIndex G₁ + Fintype.card V₁ * wienerIndex G₂ +
        Fintype.card V₁ * Fintype.card V₂ * (2 * Fintype.card V₁ * Fintype.card V₂ - 1) := by
  classical
  rw [wienerIndex_graphProd_of_connected G₂ hG₁]
  gcongr; exact Nat.sub_le_of_le_add (card_mul_pred_le_wienerIndex_add_card_edgeFinset hG₂)

/-- For connected `G₁` and `G₂` (`V₂` nonempty), the product Wiener identity
`W(G₁ ⊛ G₂) = 4 |V₂|² W(G₁) + |V₁| W(G₂) + |V₁| |V₂| (2 |V₁| |V₂| - 1)` holds if and only if
`G₂.ediam ≤ 2`. -/
theorem wienerIndex_graphProd_eq_iff_ediam_le_two_of_connected [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) :
    wienerIndex (graphProd G₁ G₂) =
        4 * Fintype.card V₂ ^ 2 * wienerIndex G₁ + Fintype.card V₁ * wienerIndex G₂ +
          Fintype.card V₁ * Fintype.card V₂ * (2 * Fintype.card V₁ * Fintype.card V₂ - 1) ↔
      G₂.ediam ≤ 2 := by
  classical
  rw [wienerIndex_graphProd_of_connected G₂ hG₁,
    ← card_mul_pred_sub_card_edgeFinset_eq_wienerIndex_iff_ediam_le_two hG₂]
  have hpos : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr hG₁.nonempty
  exact ⟨fun h ↦ Nat.mul_left_cancel hpos (by omega), fun h ↦ by rw [h]⟩

/-- The product Wiener index formula holds whenever `G₁` is connected, `V₂` is nonempty, and
`G₂.ediam ≤ 2`. -/
theorem wienerIndex_graphProd_eq_of_ediam_le_two [Nonempty V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (hG₁ : G₁.Connected) (hdiam : G₂.ediam ≤ 2) :
    wienerIndex (graphProd G₁ G₂) =
      4 * Fintype.card V₂ ^ 2 * wienerIndex G₁ + Fintype.card V₁ * wienerIndex G₂ +
        Fintype.card V₁ * Fintype.card V₂ * (2 * Fintype.card V₁ * Fintype.card V₂ - 1) :=
  (wienerIndex_graphProd_eq_iff_ediam_le_two_of_connected hG₁
    (G₂.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hdiam))).mpr hdiam

/-- Counterexample showing the `ediam ≤ 2` restriction is necessary in the product Wiener index
formula: on `K₂ ⊛ P₄`, the actual Wiener index is `202` while the diameter-two formula gives
`204`. -/
theorem not_wienerIndex_graphProd_formula_pathGraph_four :
    wienerIndex (graphProd (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.pathGraph 4)) ≠
      4 * Fintype.card (Fin 4) ^ 2 * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
        Fintype.card (Fin 2) * wienerIndex (SimpleGraph.pathGraph 4) +
        Fintype.card (Fin 2) * Fintype.card (Fin 4) *
          (2 * Fintype.card (Fin 2) * Fintype.card (Fin 4) - 1) := by
  have hw4 : wienerIndex (SimpleGraph.pathGraph 4) = 10 := by
    have h2w := two_mul_wienerIndex (SimpleGraph.pathGraph 4)
    simp_rw [SimpleGraph.transmission_def, SimpleGraph.dist_pathGraph] at h2w
    have hsum : (∑ u : Fin 4, ∑ v : Fin 4, Int.natAbs ((u.val : ℤ) - (v.val : ℤ))) = 20 := by
      decide
    omega
  have he4 : #(SimpleGraph.pathGraph 4).edgeFinset = 3 := by
    have hsum := (SimpleGraph.pathGraph 4).sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : Fin 4, (SimpleGraph.pathGraph 4).degree v = 6 := by
      have hsub : ∀ v : Fin 4, (SimpleGraph.pathGraph 4).degree v =
          #(Finset.univ.filter fun w : Fin 4 ↦ (SimpleGraph.pathGraph 4).Adj v w) :=
        fun v ↦ by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      simp_rw [hsub]
      decide
    omega
  rw [wienerIndex_graphProd_of_connected (SimpleGraph.pathGraph 4) SimpleGraph.connected_top,
    wienerIndex_top, hw4, he4]
  simp only [Fintype.card_fin]; decide

/-- Counterexample showing connectedness of `G₂` is necessary in the product Wiener index formula:
on `K₂ ⊛ \overline{K₂}`, the actual Wiener index is `48` while the diameter-two formula gives
`44`. -/
theorem not_wienerIndex_graphProd_formula_bot_fin_two :
    wienerIndex (graphProd (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))) ≠
      4 * Fintype.card (Fin 2) ^ 2 * wienerIndex (⊤ : SimpleGraph (Fin 2)) +
        Fintype.card (Fin 2) * wienerIndex (⊥ : SimpleGraph (Fin 2)) +
        Fintype.card (Fin 2) * Fintype.card (Fin 2) *
          (2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) - 1) := by
  rw [wienerIndex_graphProd_of_connected (⊥ : SimpleGraph (Fin 2)) SimpleGraph.connected_top,
    wienerIndex_top, wienerIndex_bot]
  decide

/-- Counterexample showing connectedness of `G₁` is necessary in the product Wiener index formula:
on `\overline{K₂} ⊛ K₁`, the actual Wiener index is `2` while the diameter-two formula gives
`6`. -/
theorem not_wienerIndex_graphProd_formula_disconnected_left :
    wienerIndex (graphProd (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1))) ≠
      4 * Fintype.card (Fin 1) ^ 2 * wienerIndex (⊥ : SimpleGraph (Fin 2)) +
        Fintype.card (Fin 2) * wienerIndex (⊤ : SimpleGraph (Fin 1)) +
        Fintype.card (Fin 2) * Fintype.card (Fin 1) *
          (2 * Fintype.card (Fin 2) * Fintype.card (Fin 1) - 1) := by
  have h2 := two_mul_wienerIndex (graphProd (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1)))
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
  simp_rw [SimpleGraph.transmission_def, Fintype.sum_sum_type, Fintype.sum_prod_type,
    SimpleGraph.dist, edist_graphProd_inl_inl, edist_graphProd_inl_inr, edist_graphProd_inr_inl,
    edist_graphProd_inr_inr, SimpleGraph.edist_bot] at h2
  rw [show wienerIndex (graphProd (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1))) = 2 by
    have : 2 * wienerIndex (graphProd (⊥ : SimpleGraph (Fin 2))
        (⊤ : SimpleGraph (Fin 1))) = 4 := h2.trans (by decide)
    omega, wienerIndex_bot, wienerIndex_top]
  simp only [Fintype.card_fin]; decide

end WienerIndex

/-! ### 3. Laplacian and Signless Laplacian Integral Graphs -/

section IntegralGraphs

/-- A finite simple graph `G` is *Laplacian integral* ($L$-integral) if every eigenvalue of its
real Laplacian matrix `G.lapMatrix ℝ` is an integer. -/
@[expose]
def IsLaplacianIntegral {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ u : V, ∃ k : ℤ, lapEigenvalues G u = (k : ℝ)

/-- Definitional unfolding of `IsLaplacianIntegral`. -/
theorem isLaplacianIntegral_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsLaplacianIntegral G = ∀ u : V, ∃ k : ℤ, lapEigenvalues G u = (k : ℝ) :=
  rfl

/-- Characterization of `IsLaplacianIntegral` via Laplacian eigenvalues. -/
@[simp]
theorem isLaplacianIntegral_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsLaplacianIntegral G ↔ ∀ u : V, ∃ k : ℤ, lapEigenvalues G u = (k : ℝ) :=
  Iff.rfl

/-- A finite simple graph `G` is *signless Laplacian integral* ($Q$-integral) if every eigenvalue
of its real signless Laplacian matrix `G.signlessLapMatrix ℝ` is an integer. -/
@[expose]
def IsSignlessLaplacianIntegral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u : V, ∃ k : ℤ, signlessLapEigenvalues G u = (k : ℝ)

/-- Definitional unfolding of `IsSignlessLaplacianIntegral`. -/
theorem isSignlessLaplacianIntegral_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSignlessLaplacianIntegral G = ∀ u : V, ∃ k : ℤ, signlessLapEigenvalues G u = (k : ℝ) :=
  rfl

/-- Characterization of `IsSignlessLaplacianIntegral` via signless Laplacian eigenvalues. -/
@[simp]
theorem isSignlessLaplacianIntegral_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSignlessLaplacianIntegral G ↔ ∀ u : V, ∃ k : ℤ, signlessLapEigenvalues G u = (k : ℝ) :=
  Iff.rfl

private lemma aeval_X_sub_C_eq_zero {x a : ℝ} :
    Polynomial.aeval x (Polynomial.X - Polynomial.C a) = 0 ↔ x = a := by
  simp [sub_eq_zero]

/-- A real Hermitian matrix has all eigenvalues in `ℤ` if and only if every real root of its
characteristic polynomial is in `ℤ`. -/
theorem isHermitian_eigenvalues_int_iff_aeval_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (∀ u : n, ∃ k : ℤ, hM.eigenvalues u = (k : ℝ)) ↔
      ∀ x : ℝ, Polynomial.aeval x M.charpoly = 0 → ∃ k : ℤ, x = (k : ℝ) := by
  refine ⟨fun h x hx ↦ ?_, fun h u ↦ h (hM.eigenvalues u) ?_⟩
  · rw [hM.charpoly_eq, map_prod, Finset.prod_eq_zero_iff] at hx
    obtain ⟨u, -, hu⟩ := hx
    exact (aeval_X_sub_C_eq_zero.mp hu).symm ▸ h u
  · rw [hM.charpoly_eq, map_prod, Finset.prod_eq_zero_iff]
    exact ⟨u, Finset.mem_univ u, by simp⟩

/-- `G` is Laplacian integral if and only if every real root of `(G.lapMatrix ℝ).charpoly` is an
integer. -/
theorem isLaplacianIntegral_iff_aeval_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLaplacianIntegral G ↔
      ∀ x : ℝ, Polynomial.aeval x (G.lapMatrix ℝ).charpoly = 0 → ∃ k : ℤ, x = (k : ℝ) := by
  simpa [isLaplacianIntegral_iff, lapEigenvalues_def] using
    isHermitian_eigenvalues_int_iff_aeval_charpoly (G.isHermitian_lapMatrix ℝ)

/-- `G` is signless Laplacian integral if and only if every real root of
`(G.signlessLapMatrix ℝ).charpoly` is an integer. -/
theorem isSignlessLaplacianIntegral_iff_aeval_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSignlessLaplacianIntegral G ↔
      ∀ x : ℝ, Polynomial.aeval x (G.signlessLapMatrix ℝ).charpoly = 0 →
        ∃ k : ℤ, x = (k : ℝ) := by
  simpa [isSignlessLaplacianIntegral_iff, signlessLapEigenvalues_def] using
    isHermitian_eigenvalues_int_iff_aeval_charpoly (G.isHermitian_signlessLapMatrix ℝ)

private lemma lapEigenvalues₀_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    lapEigenvalues₀ G i = lapEigenvalues G (Fintype.equivOfCardEq (Fintype.card_fin _) i) := by
  simp [lapEigenvalues_def, lapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues]

private lemma signlessLapEigenvalues₀_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    signlessLapEigenvalues₀ G i =
      signlessLapEigenvalues G (Fintype.equivOfCardEq (Fintype.card_fin _) i) := by
  simp [signlessLapEigenvalues_def, signlessLapEigenvalues₀_def, Matrix.IsHermitian.eigenvalues]

/-- For a regular finite simple graph `G₁` on nonempty `V₁` and an arbitrary graph `G₂` on nonempty
`V₂`, `graphProd G₁ G₂` is Laplacian integral if and only if `G₂` is Laplacian integral and every
real root of `X² - |V₂|(2 + μ₁ᵤ) X + |V₂|² μ₁ᵤ` is an integer. -/
theorem isLaplacianIntegral_graphProd_iff_of_isRegularOfDegree_left
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    IsLaplacianIntegral (graphProd G₁ G₂) ↔
      IsLaplacianIntegral G₂ ∧
        ∀ (u : V₁) (x : ℝ),
          Polynomial.aeval x
            (Polynomial.X ^ 2 -
              Polynomial.C ((Fintype.card V₂ : ℝ) * (2 + lapEigenvalues G₁ u)) * Polynomial.X +
              Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2 * lapEigenvalues G₁ u)) = 0 →
            ∃ k : ℤ, x = (k : ℝ) := by
  rw [isLaplacianIntegral_iff_aeval_charpoly]
  constructor
  · intro hprod
    refine ⟨fun u ↦ ?_, fun u x hx ↦ hprod x ?_⟩
    · obtain ⟨i, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V₂))).surjective u
      rw [← lapEigenvalues₀_eq]
      by_cases hlast : i.1 = Fintype.card V₂ - 1
      · have hi : i = ⟨Fintype.card V₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
          Fin.ext hlast
        rw [hi, lapEigenvalues₀_last_eq_zero G₂]; exact ⟨0, by simp⟩
      · have hlt : i.1 < Fintype.card V₂ - 1 :=
          Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) hlast
        let j : Fin (Fintype.card V₂ - 1) := ⟨i.1, hlt⟩
        have hy : Polynomial.aeval ((Fintype.card V₂ : ℝ) + lapEigenvalues₀ G₂ i)
            ((graphProd G₁ G₂).lapMatrix ℝ).charpoly = 0 := by
          rw [charpoly_lapMatrix_graphProd_eq G₂ hG₁]; simp only [map_mul, map_pow, map_prod]
          have hz : (∏ k : Fin (Fintype.card V₂ - 1),
              Polynomial.aeval ((Fintype.card V₂ : ℝ) + lapEigenvalues₀ G₂ i)
                (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + lapEigenvalues₀ G₂
                  ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by
              have : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ :
                  Fin (Fintype.card V₂)) = i := Fin.ext rfl
              simp [this])
          rw [hz, zero_pow Fintype.card_ne_zero, mul_zero, zero_mul]
        obtain ⟨k, hk⟩ := hprod _ hy
        exact ⟨k - (Fintype.card V₂ : ℤ), by push_cast; linarith⟩
    · rw [charpoly_lapMatrix_graphProd_eq G₂ hG₁, map_mul, map_mul, map_prod,
        Finset.prod_eq_zero (Finset.mem_univ u) hx, mul_zero]
  · rintro ⟨hG₂, hquad⟩ x hx
    rw [charpoly_lapMatrix_graphProd_eq G₂ hG₁, map_mul, map_mul] at hx
    rcases mul_eq_zero.mp hx with hleft | hright
    · rcases mul_eq_zero.mp hleft with hreg | hG₂_fac
      · rw [map_pow] at hreg
        have hzero := aeval_X_sub_C_eq_zero.mp (eq_zero_of_pow_eq_zero hreg)
        exact ⟨(r₁ : ℤ) * Fintype.card V₂ + Fintype.card V₂, by rw [hzero]; push_cast; rfl⟩
      · rw [map_pow] at hG₂_fac
        have hp := eq_zero_of_pow_eq_zero hG₂_fac
        rw [map_prod, Finset.prod_eq_zero_iff] at hp
        obtain ⟨j, -, hj⟩ := hp
        obtain ⟨k, hk⟩ := (lapEigenvalues₀_eq G₂ _).symm ▸ hG₂ _
        exact ⟨(Fintype.card V₂ : ℤ) + k, by
          rw [aeval_X_sub_C_eq_zero.mp hj, hk]; push_cast; rfl⟩
    · rw [map_prod, Finset.prod_eq_zero_iff] at hright
      obtain ⟨u, -, hu⟩ := hright; exact hquad u x hu

/-- For regular finite simple graphs `G₁` (`r₁`-regular) and `G₂` (`r₂`-regular) on nonempty
vertex sets, `graphProd G₁ G₂` is signless Laplacian integral if and only if `G₂` is signless
Laplacian integral and every real root of `(X - (|V₂| + 2 r₂))(X - |V₂|(1 + ν₁ᵤ)) - |V₂|²` is an
integer. -/
theorem isSignlessLaplacianIntegral_graphProd_iff_of_isRegularOfDegree
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    IsSignlessLaplacianIntegral (graphProd G₁ G₂) ↔
      IsSignlessLaplacianIntegral G₂ ∧
        ∀ (u : V₁) (x : ℝ),
          Polynomial.aeval x
            ((Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + 2 * (r₂ : ℝ))) *
              (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) *
                (1 + signlessLapEigenvalues G₁ u))) -
              Polynomial.C ((Fintype.card V₂ : ℝ) ^ 2)) = 0 →
            ∃ k : ℤ, x = (k : ℝ) := by
  rw [isSignlessLaplacianIntegral_iff_aeval_charpoly]
  constructor
  · intro hprod
    refine ⟨fun u ↦ ?_, fun u x hx ↦ hprod x ?_⟩
    · obtain ⟨i, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V₂))).surjective u
      rw [← signlessLapEigenvalues₀_eq]
      rcases eq_or_ne i.1 0 with h0 | hne
      · have hi : i = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
        rw [hi, signlessLapEigenvalues₀_zero_eq_of_isRegularOfDegree hG₂]
        exact ⟨2 * (r₂ : ℤ), by push_cast; rfl⟩
      · have hlt : i.1 - 1 < Fintype.card V₂ - 1 := by have := i.isLt; omega
        let j : Fin (Fintype.card V₂ - 1) := ⟨i.1 - 1, hlt⟩
        have hy : Polynomial.aeval ((Fintype.card V₂ : ℝ) + signlessLapEigenvalues₀ G₂ i)
            ((graphProd G₁ G₂).signlessLapMatrix ℝ).charpoly = 0 := by
          rw [charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree hG₁ hG₂]
          simp only [map_mul, map_pow, map_prod]
          have hz : (∏ k : Fin (Fintype.card V₂ - 1),
              Polynomial.aeval ((Fintype.card V₂ : ℝ) + signlessLapEigenvalues₀ G₂ i)
                (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) + signlessLapEigenvalues₀ G₂
                  ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by
              have : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin (Fintype.card V₂)) = i :=
                Fin.ext (by dsimp [j]; omega)
              simp [this])
          rw [hz, zero_pow Fintype.card_ne_zero, mul_zero, zero_mul]
        obtain ⟨k, hk⟩ := hprod _ hy
        exact ⟨k - (Fintype.card V₂ : ℤ), by push_cast; linarith⟩
    · rw [charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree hG₁ hG₂, map_mul, map_mul,
        map_prod, Finset.prod_eq_zero (Finset.mem_univ u) hx, mul_zero]
  · rintro ⟨hG₂_int, hquad⟩ x hx
    rw [charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree hG₁ hG₂, map_mul,
      map_mul] at hx
    rcases mul_eq_zero.mp hx with hleft | hright
    · rcases mul_eq_zero.mp hleft with hreg | hG₂_fac
      · rw [map_pow] at hreg
        have hzero := aeval_X_sub_C_eq_zero.mp (eq_zero_of_pow_eq_zero hreg)
        exact ⟨(r₁ : ℤ) * Fintype.card V₂ + Fintype.card V₂, by rw [hzero]; push_cast; rfl⟩
      · rw [map_pow] at hG₂_fac
        have hp := eq_zero_of_pow_eq_zero hG₂_fac
        rw [map_prod, Finset.prod_eq_zero_iff] at hp
        obtain ⟨j, -, hj⟩ := hp
        obtain ⟨k, hk⟩ := (signlessLapEigenvalues₀_eq G₂ _).symm ▸ hG₂_int _
        exact ⟨(Fintype.card V₂ : ℤ) + k, by
          rw [aeval_X_sub_C_eq_zero.mp hj, hk]; push_cast; rfl⟩
    · rw [map_prod, Finset.prod_eq_zero_iff] at hright
      obtain ⟨u, -, hu⟩ := hright; exact hquad u x hu

private lemma charpoly_complete_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M = Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℤ) else -1) ∨
      M = SimpleGraph.allOnesMatrix (Fin 2) ℤ) :
    (M.map (Int.castRingHom ℝ)).charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
  have hZ : M.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
    rcases hM with rfl | rfl <;>
      (rw [Matrix.charpoly_fin_two]; simp [Matrix.trace, Matrix.det_fin_two]; ring)
  rw [Matrix.charpoly_map, hZ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, eq_intCast, Int.cast_ofNat]

private lemma not_eq_add_sqrt_of_sq_lt {c k b : ℤ} {d : ℕ} (hb : 0 ≤ b)
    (hd : (d : ℤ) < (b + 1) ^ 2) (hn : ∀ z : ℤ, -b ≤ z → z ≤ b → z ^ 2 ≠ d) :
    (c : ℝ) + Real.sqrt d ≠ k := by
  intro hk
  have hsq : Real.sqrt d = ((k - c : ℤ) : ℝ) := by push_cast; linarith
  have hsqz : (k - c) ^ 2 = (d : ℤ) := by
    exact_mod_cast (by rw [Int.cast_pow, ← hsq, Real.sq_sqrt (Nat.cast_nonneg d)] :
      (((k - c : ℤ) ^ 2 : ℤ) : ℝ) = d)
  have hlt : (k - c) ^ 2 < (b + 1) ^ 2 := hsqz ▸ hd
  have hlo : -b ≤ k - c := by nlinarith
  have hhi : k - c ≤ b := by nlinarith
  exact hn (k - c) hlo hhi hsqz

/-- Positive witness for Laplacian integrality: `\overline{K₂} ⊛ K₂` is Laplacian integral. -/
theorem isLaplacianIntegral_graphProd_bot_fin_two_witness :
    IsLaplacianIntegral (graphProd (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) := by
  have hG₁ : (⊥ : SimpleGraph (Fin 2)).IsRegularOfDegree 0 := fun v ↦ by simp
  refine (isLaplacianIntegral_graphProd_iff_of_isRegularOfDegree_left
    (⊤ : SimpleGraph (Fin 2)) hG₁).mpr ⟨?_, ?_⟩
  · rw [isLaplacianIntegral_iff_aeval_charpoly]; intro x hx
    have hch := charpoly_complete_fin_two ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℤ)
      (Or.inl (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]))
    rw [← map_lapMatrix_ringHom (⊤ : SimpleGraph (Fin 2)) (Int.castRingHom ℝ), hch, map_mul] at hx
    rcases mul_eq_zero.mp hx with hx0 | hx2
    · exact ⟨0, by simpa using hx0⟩
    · exact ⟨2, by rw [aeval_X_sub_C_eq_zero.mp hx2]; norm_num⟩
  · intro u x hx
    have hmu : lapEigenvalues (⊥ : SimpleGraph (Fin 2)) u = 0 := by
      have hae : Polynomial.aeval (lapEigenvalues (⊥ : SimpleGraph (Fin 2)) u)
          ((⊥ : SimpleGraph (Fin 2)).lapMatrix ℝ).charpoly = 0 := by
        rw [charpoly_lapMatrix_eq_prod, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp)
      rw [show ((⊥ : SimpleGraph (Fin 2)).lapMatrix ℝ).charpoly = Polynomial.X ^ 2 by
        simp [Matrix.charpoly_zero], map_pow, Polynomial.aeval_X] at hae
      exact eq_zero_of_pow_eq_zero hae
    rw [hmu] at hx
    simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero, mul_zero, Polynomial.C_0] at hx
    have hfac : Polynomial.aeval x (Polynomial.X ^ 2 - Polynomial.C (4 : ℝ) * Polynomial.X) =
        x * (x - 4) := by simp [sq]; ring
    rw [show (2 : ℝ) * 2 = 4 by norm_num, hfac, mul_eq_zero] at hx
    rcases hx with rfl | hx4 <;> [exact ⟨0, by simp⟩; exact ⟨4, by push_cast; linarith⟩]

/-- Negative witness for Laplacian integrality: `K₂ ⊛ K₁` is not Laplacian integral. -/
theorem not_isLaplacianIntegral_graphProd_complete_two_one :
    ¬ IsLaplacianIntegral (graphProd (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 1))) := by
  have hG₁ : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  rw [isLaplacianIntegral_graphProd_iff_of_isRegularOfDegree_left (⊤ : SimpleGraph (Fin 1)) hG₁]
  rintro ⟨_, hquad⟩
  have hch := charpoly_complete_fin_two ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℤ)
    (Or.inl (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]))
  have h2 : ∃ u : Fin 2, lapEigenvalues (⊤ : SimpleGraph (Fin 2)) u = 2 := by
    have hae : Polynomial.aeval (2 : ℝ) ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ).charpoly = 0 := by
      rw [← map_lapMatrix_ringHom (⊤ : SimpleGraph (Fin 2)) (Int.castRingHom ℝ), hch, map_mul]
      simp
    rw [charpoly_lapMatrix_eq_prod, map_prod, Finset.prod_eq_zero_iff] at hae
    obtain ⟨u, -, hu⟩ := hae; exact ⟨u, (aeval_X_sub_C_eq_zero.mp hu).symm⟩
  obtain ⟨u, hu⟩ := h2
  have hroot : Polynomial.aeval (2 + Real.sqrt 2)
      (Polynomial.X ^ 2 - Polynomial.C ((Fintype.card (Fin 1) : ℝ) *
        (2 + lapEigenvalues (⊤ : SimpleGraph (Fin 2)) u)) * Polynomial.X +
        Polynomial.C ((Fintype.card (Fin 1) : ℝ) ^ 2 *
          lapEigenvalues (⊤ : SimpleGraph (Fin 2)) u)) = 0 := by
    rw [hu]; simp only [Fintype.card_fin, Nat.cast_one, one_mul, one_pow, map_add, map_sub,
      map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨k, hk⟩ := hquad u (2 + Real.sqrt 2) hroot
  exact not_eq_add_sqrt_of_sq_lt (c := 2) (d := 2) (b := 1) (by norm_num) (by norm_num)
    (fun z _ _ hz ↦ by interval_cases z <;> norm_num at hz) (by push_cast at hk ⊢; exact hk)

/-- Positive witness for signless Laplacian integrality: `K₁ ⊛ K₄` is signless Laplacian
integral. -/
theorem isSignlessLaplacianIntegral_graphProd_complete_one_four_witness :
    IsSignlessLaplacianIntegral
        (graphProd (⊤ : SimpleGraph (Fin 1)) (⊤ : SimpleGraph (Fin 4))) := by
  have hG₁ : (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by fin_cases v; decide
  have hG₂ : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by fin_cases v <;> decide
  refine (isSignlessLaplacianIntegral_graphProd_iff_of_isRegularOfDegree hG₁ hG₂).mpr ⟨?_, ?_⟩
  · rw [isSignlessLaplacianIntegral_iff_aeval_charpoly]; intro x hx
    have hsc : ∀ y : ℝ, Matrix.scalar (Fin 4) y = y • (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun y ↦ by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    have hmat : (⊤ : SimpleGraph (Fin 4)).signlessLapMatrix ℝ =
        (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + SimpleGraph.allOnesMatrix (Fin 4) ℝ := by
      ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
    have h1 : Polynomial.aeval x ((⊤ : SimpleGraph (Fin 4)).signlessLapMatrix ℝ).charpoly =
        ((x - 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - SimpleGraph.allOnesMatrix (Fin 4) ℝ).det := by
      rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
        Matrix.eval_charpoly, hsc, hmat, sub_smul]; congr 1; abel
    have h2 := congrArg (Polynomial.eval (x - 2)) (charpoly_allOnesMatrix (n := Fin 4) (R := ℝ))
    rw [Matrix.eval_charpoly, hsc, Fintype.card_fin, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
    simp only [Nat.reduceSub, Nat.cast_ofNat] at h2
    rw [h1, h2, show (x - 2) ^ 3 * (x - 2 - 4) = (x - 2) ^ 3 * (x - 6) by ring,
      mul_eq_zero] at hx
    rcases hx with hx2 | hx6
    · exact ⟨2, by push_cast; linarith [eq_zero_of_pow_eq_zero hx2]⟩
    · exact ⟨6, by push_cast; linarith⟩
  · intro u x hx
    have hnu : signlessLapEigenvalues (⊤ : SimpleGraph (Fin 1)) u = 0 := by
      have hae : Polynomial.aeval (signlessLapEigenvalues (⊤ : SimpleGraph (Fin 1)) u)
          ((⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ).charpoly = 0 := by
        rw [charpoly_signlessLapMatrix_eq_prod, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp)
      have h0 : (⊤ : SimpleGraph (Fin 1)).signlessLapMatrix ℝ = 0 := by
        ext i j; fin_cases i; fin_cases j; simp
      rwa [h0, Matrix.charpoly_zero, Fintype.card_fin, pow_one, Polynomial.aeval_X] at hae
    rw [hnu] at hx; simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero, mul_one] at hx
    have hfac : Polynomial.aeval x
        ((Polynomial.X - Polynomial.C ((4 : ℝ) + 2 * (3 : ℝ))) *
          (Polynomial.X - Polynomial.C (4 : ℝ)) - Polynomial.C ((4 : ℝ) ^ 2)) =
        (x - 2) * (x - 12) := by simp; ring
    rw [hfac, mul_eq_zero] at hx
    rcases hx with hx2 | hx12 <;>
      [exact ⟨2, by push_cast; linarith⟩; exact ⟨12, by push_cast; linarith⟩]

/-- Negative witness for signless Laplacian integrality: `K₂ ⊛ K₂` is not signless Laplacian
integral. -/
theorem not_isSignlessLaplacianIntegral_graphProd_complete_two_two :
    ¬ IsSignlessLaplacianIntegral
        (graphProd (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) := by
  have hG₁ : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  rw [isSignlessLaplacianIntegral_graphProd_iff_of_isRegularOfDegree hG₁ hG₁]; rintro ⟨_, hquad⟩
  have hch := charpoly_complete_fin_two ((⊤ : SimpleGraph (Fin 2)).signlessLapMatrix ℤ)
    (Or.inr (by ext i j; fin_cases i <;> fin_cases j <;> simp))
  have h0 : ∃ u : Fin 2, signlessLapEigenvalues (⊤ : SimpleGraph (Fin 2)) u = 0 := by
    have hae : Polynomial.aeval (0 : ℝ)
        ((⊤ : SimpleGraph (Fin 2)).signlessLapMatrix ℝ).charpoly = 0 := by
      rw [← map_signlessLapMatrix_ringHom (⊤ : SimpleGraph (Fin 2)) (Int.castRingHom ℝ), hch,
        map_mul]; simp
    rw [charpoly_signlessLapMatrix_eq_prod, map_prod, Finset.prod_eq_zero_iff] at hae
    obtain ⟨u, -, hu⟩ := hae; exact ⟨u, (aeval_X_sub_C_eq_zero.mp hu).symm⟩
  obtain ⟨u, hu⟩ := h0
  have hroot : Polynomial.aeval (3 + Real.sqrt 5)
      ((Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) + 2 * (1 : ℕ))) *
        (Polynomial.X - Polynomial.C ((Fintype.card (Fin 2) : ℝ) *
          (1 + signlessLapEigenvalues (⊤ : SimpleGraph (Fin 2)) u))) -
        Polynomial.C ((Fintype.card (Fin 2) : ℝ) ^ 2)) = 0 := by
    rw [hu]; simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, add_zero, mul_one,
      map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  obtain ⟨k, hk⟩ := hquad u (3 + Real.sqrt 5) hroot
  exact not_eq_add_sqrt_of_sq_lt (c := 3) (d := 5) (b := 2) (by norm_num) (by norm_num)
    (fun z _ _ hz ↦ by interval_cases z <;> norm_num at hz) (by push_cast at hk ⊢; exact hk)

end IntegralGraphs

end Papers.arxiv_2410_13388
