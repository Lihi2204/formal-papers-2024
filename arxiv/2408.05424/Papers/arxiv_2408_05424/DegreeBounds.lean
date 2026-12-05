module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kinkar Chandra Das, B. R. Rakshith, Wojciech Macek, "Bounds on the Inverse symmetric division deg
index and the relation with other topological indices of graphs", arXiv:2408.05424 (2024-08-09),
https://arxiv.org/abs/2408.05424. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.05424/README.md. -/

public import Papers.arxiv_2408_05424.ExtremalClasses
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 2: Degree-Based Bounds on ISDD (arXiv:2408.05424)

Formalization of Section 2 of Das, Rakshith, and Macek (2024), establishing degree-based lower and
upper bounds on the inverse symmetric division deg ($ISDD$) index of finite simple graphs,
together with their equality characterizations and concrete extremal witnesses.

## Main declarations

- **Second-minimum edge weight bound**: `Papers.arxiv_2408_05424.claim_one_isddWeight_le`,
  `claim_one_isddWeight_lt`, `isddWeight_secondMin_le`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff_of_add_two_le`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_le_of_minDegree_pos`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff_of_minDegree_pos`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff_of_minDegree_pos_of_add_two_le`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_le_of_edgeDegPair_ne`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff_of_edgeDegPair_ne`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff_of_edgeDegPair_ne_of_add_two_le`.
- **Tree edge weight bound**: `Papers.arxiv_2408_05424.IsTree.four_le_card_of_adj_ne`,
  `Papers.arxiv_2408_05424.IsTree.isddWeight_ge_card_sub_two`.
- **Lower bound in terms of $\Delta$, $\delta$, $m$, and $\ell$**:
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_ge_maxMin_bound`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_ge_maxMin_bound`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff`,
  `Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff_of_add_two_le`.
- **Second-maximum edge weight upper bound**: `isddWeight_le_maxDegree_sub_one`,
  `Papers.arxiv_2408_05424.isddWeight_eq_maxDegree_sub_one_iff`.
- **Upper bounds in terms of $\Delta$, $m$, $n$, and $k$**:
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_le_equalDeg_bound`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_equalDeg_bound_iff`,
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_le_order_maxDegree_bound`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_order_maxDegree_bound_iff`.
- **Concrete equality, strictness, and discrepancy witnesses**:
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_gammaOneWitness_eq_maxMin_bound`,
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_pathGraph_four_eq_equalDeg_bound`,
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_pathGraph_three_eq_equalDeg_bound`,
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_top_fin_three_eq_order_maxDegree_bound`,
  `inverseSymmetricDivisionDegIndex_pathGraph_three_lt_order_maxDegree_bound`,
  `Papers.arxiv_2408_05424.not_isddWeight_secondMin_eq_iff_literal_pathGraph_four`,
  `Papers.arxiv_2408_05424.not_maxMin_bound_eq_iff_literal_pathGraph_four`.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 147–510):
- Lemma 2.1 (lines 151–154): reused directly via
  `SimpleGraph.isddWeight_minDegree_maxDegree_le` and
  `SimpleGraph.isddWeight_minDegree_maxDegree_eq_iff` from
  `PaperLib.Combinatorics.TopologicalIndex.Ratio`.
- Lemma 2.2 (lines 156–232) and Claim 1 (lines 203–225):
  `Papers.arxiv_2408_05424.claim_one_isddWeight_le`,
  `Papers.arxiv_2408_05424.claim_one_isddWeight_lt`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_le`,
  `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff`, and variants.
- Corollary 2.3 (lines 235–252): `Papers.arxiv_2408_05424.IsTree.four_le_card_of_adj_ne` and
  `Papers.arxiv_2408_05424.IsTree.isddWeight_ge_card_sub_two`.
- Theorem 2.4 (lines 320–371):
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_ge_maxMin_bound`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_ge_maxMin_bound`,
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff`.
- Lemma 2.5 (lines 447–450): `Papers.arxiv_2408_05424.isddWeight_le_maxDegree_sub_one` and
  `Papers.arxiv_2408_05424.isddWeight_eq_maxDegree_sub_one_iff`.
- Theorem 2.6 (lines 453–499):
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_le_equalDeg_bound` and
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_equalDeg_bound_iff`.
- Corollary 2.7 (lines 501–509):
  `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_le_order_maxDegree_bound` and
  `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_order_maxDegree_bound_iff`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2408_05424

open SimpleGraph

/-! ### 1. Second-Minimum Edge Weight Bound -/

section SecondMinEdgeWeight

private lemma claim_one_sub_eq {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    isddWeight x (y + 1) - isddWeight (x - 1) y =
      ((x - y - 1) ^ 2 * (x + y)) /
        ((x ^ 2 + (y + 1) ^ 2) * ((x - 1) ^ 2 + y ^ 2)) := by
  rw [isddWeight_def, isddWeight_def]
  have h1 : x ^ 2 + (y + 1) ^ 2 ≠ 0 := by positivity
  have h2 : (x - 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Algebraic comparison between candidate edge-weight lower bounds for `1 ≤ δ` and
`δ + 1 ≤ Δ`: `φ_ISDD(Δ - 1, δ) ≤ φ_ISDD(Δ, δ + 1)`, and when `δ + 2 ≤ Δ`,
`φ_ISDD(Δ, δ + 1) ≤ φ_ISDD(Δ - 1, δ + 1)`. -/
theorem claim_one_isddWeight_le {δ Δ : ℕ} (hδ : 1 ≤ δ) (hΔ : δ + 1 ≤ Δ) :
    isddWeight ((Δ : ℝ) - 1) (δ : ℝ) ≤ isddWeight (Δ : ℝ) ((δ : ℝ) + 1) ∧
      (δ + 2 ≤ Δ →
        isddWeight (Δ : ℝ) ((δ : ℝ) + 1) ≤ isddWeight ((Δ : ℝ) - 1) ((δ : ℝ) + 1)) := by
  have hx : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hy : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  refine ⟨?_, fun hgap ↦ ?_⟩
  · have hdiff := claim_one_sub_eq hx hy
    have hnonneg : 0 ≤ ((Δ : ℝ) - (δ : ℝ) - 1) ^ 2 * ((Δ : ℝ) + (δ : ℝ)) := by positivity
    have hden : 0 < ((Δ : ℝ) ^ 2 + ((δ : ℝ) + 1) ^ 2) * (((Δ : ℝ) - 1) ^ 2 + (δ : ℝ) ^ 2) := by
      positivity
    linarith [div_nonneg hnonneg hden.le]
  · have hle : (δ : ℝ) + 1 ≤ (Δ : ℝ) - 1 := by
      have hcast : ((δ + 2 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hgap
      push_cast at hcast
      linarith
    exact isddWeight_le_isddWeight_of_le (by positivity) le_rfl hle (by linarith)

/-- Strict inequality in the first comparison of `SimpleGraph.claim_one_isddWeight_le` when
`1 ≤ δ` and `δ + 2 ≤ Δ`. -/
theorem claim_one_isddWeight_lt {δ Δ : ℕ} (hδ : 1 ≤ δ) (hΔ : δ + 2 ≤ Δ) :
    isddWeight ((Δ : ℝ) - 1) (δ : ℝ) < isddWeight (Δ : ℝ) ((δ : ℝ) + 1) := by
  have hx : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hy : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hdiff := claim_one_sub_eq hx hy
  have hgap : (0 : ℝ) < (Δ : ℝ) - (δ : ℝ) - 1 := by
    have hcast : ((δ + 2 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    push_cast at hcast
    linarith
  have hnum : 0 < ((Δ : ℝ) - (δ : ℝ) - 1) ^ 2 * ((Δ : ℝ) + (δ : ℝ)) := by positivity
  have hden : 0 < ((Δ : ℝ) ^ 2 + ((δ : ℝ) + 1) ^ 2) * (((Δ : ℝ) - 1) ^ 2 + (δ : ℝ) ^ 2) := by
    positivity
  linarith [div_pos hnum hden]

section EdgeSecondMin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma adj_degree_pos_nat {u v : V} (hadj : G.Adj u v) :
    0 < G.degree u ∧ 0 < G.degree v := by
  refine ⟨?_, ?_⟩
  · rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  · rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩

private lemma minDegree_lt_maxDegree_of_adj_ne {u v : V}
    (huv : G.degree v ≤ G.degree u)
    (hne : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree)) :
    G.minDegree < G.maxDegree := by
  refine lt_of_le_of_ne G.minDegree_le_maxDegree fun heq ↦ hne ?_
  have hu := le_antisymm (G.degree_le_maxDegree u) (heq ▸ G.minDegree_le_degree u)
  have hv := le_antisymm (huv.trans (G.degree_le_maxDegree u) |>.trans_eq heq.symm)
    (G.minDegree_le_degree v)
  exact Prod.ext hu hv

private lemma den_pos_of_minDegree_pos (hmin : 0 < G.minDegree) :
    0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2 := by
  have hm : (0 : ℝ) < (G.minDegree : ℝ) := Nat.cast_pos.mpr hmin
  positivity

/-- Second-minimum edge-weight lower bound: on any edge `G.Adj u v` with
`G.degree v ≤ G.degree u`, `(G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree)`, and positive
denominator `(Δ - 1)^2 + δ^2 > 0`, `φ_ISDD(Δ - 1, δ) ≤ φ_ISDD(d_u, d_v)`. -/
theorem isddWeight_secondMin_le {u v : V} (hadj : G.Adj u v) (huv : G.degree v ≤ G.degree u)
    (hne : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree))
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) ≤
      isddWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
  obtain ⟨hu1, hv1⟩ := adj_degree_pos_nat hadj
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hmin
  · have hden0 : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (0 : ℝ) ^ 2 := by
      simpa [h0] using hden
    rw [h0, Nat.cast_zero, isddWeight_def, mul_zero, div_le_iff₀ hden0]
    exact mul_nonneg (isddWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hden0.le
  · have hlt : G.minDegree < G.maxDegree := minDegree_lt_maxDegree_of_adj_ne huv hne
    have hΔge : G.minDegree + 1 ≤ G.maxDegree := hlt
    by_cases hu_max : G.degree u = G.maxDegree
    · have hv_ne : G.degree v ≠ G.minDegree := fun hv_eq ↦
        hne (Prod.ext hu_max hv_eq)
      have hv_ge : G.minDegree + 1 ≤ G.degree v :=
        lt_of_le_of_ne (G.minDegree_le_degree v) hv_ne.symm
      have hc1 := (claim_one_isddWeight_le hmin hΔge).1
      have hle2 : isddWeight (G.maxDegree : ℝ) ((G.minDegree : ℝ) + 1) ≤
          isddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
        isddWeight_le_isddWeight_of_le (by positivity)
          (by exact_mod_cast hv_ge) (by exact_mod_cast huv)
          (by exact_mod_cast G.degree_le_maxDegree u)
      exact hc1.trans hle2
    · have hu_le : G.degree u ≤ G.maxDegree - 1 :=
        Nat.le_sub_one_of_lt (lt_of_le_of_ne (G.degree_le_maxDegree u) hu_max)
      have hcast_sub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ G.maxDegree), Nat.cast_one]
      rw [← hcast_sub]
      exact isddWeight_le_isddWeight_of_le (Nat.cast_pos.mpr hmin)
        (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr huv)
        (Nat.cast_le.mpr hu_le)

/-- Sharp equality characterization for `SimpleGraph.isddWeight_secondMin_le`: equality holds if
and only if `(d_u, d_v) = (Δ - 1, δ)` or `Δ = δ + 1 ∧ (d_u, d_v) = (Δ, Δ)`. -/
theorem isddWeight_secondMin_eq_iff {u v : V} (hadj : G.Adj u v) (huv : G.degree v ≤ G.degree u)
    (hne : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree))
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) =
        isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔
      (G.degree u = G.maxDegree - 1 ∧ G.degree v = G.minDegree) ∨
        (G.maxDegree = G.minDegree + 1 ∧
          G.degree u = G.maxDegree ∧ G.degree v = G.maxDegree) := by
  obtain ⟨hu1, hv1⟩ := adj_degree_pos_nat hadj
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hmin
  · constructor
    · intro heq
      rw [h0, Nat.cast_zero, isddWeight_zero_right] at heq
      have hpos : 0 < isddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
        isddWeight_pos (Nat.cast_pos.mpr hu1) (Nat.cast_pos.mpr hv1)
      exact absurd heq.symm hpos.ne'
    · rintro (⟨_, hv0⟩ | ⟨hM, _, _⟩)
      · omega
      · rw [hM, h0] at hden
        norm_num at hden
  · have hlt : G.minDegree < G.maxDegree := minDegree_lt_maxDegree_of_adj_ne huv hne
    have hΔge : G.minDegree + 1 ≤ G.maxDegree := hlt
    have hcast_sub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ G.maxDegree), Nat.cast_one]
    by_cases hu_max : G.degree u = G.maxDegree
    · have hv_ne : G.degree v ≠ G.minDegree := fun hv_eq ↦ hne (Prod.ext hu_max hv_eq)
      have hv_ge : G.minDegree + 1 ≤ G.degree v :=
        lt_of_le_of_ne (G.minDegree_le_degree v) hv_ne.symm
      constructor
      · intro heq
        rcases eq_or_lt_of_le hΔge with hstep | hgap
        · right
          refine ⟨hstep.symm, hu_max, ?_⟩
          have hle_uv : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
          omega
        · exfalso
          have hlt1 := claim_one_isddWeight_lt hmin hgap
          have hle2 : isddWeight (G.maxDegree : ℝ) ((G.minDegree : ℝ) + 1) ≤
              isddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
            isddWeight_le_isddWeight_of_le (by positivity)
              (by exact_mod_cast hv_ge) (by exact_mod_cast huv)
              (by exact_mod_cast G.degree_le_maxDegree u)
          linarith
      · rintro (⟨hu_sub, _⟩ | ⟨hstep, hu_m, hv_m⟩)
        · omega
        · rw [hu_m, hv_m, hstep]
          have h1 : ((G.minDegree + 1 : ℕ) : ℝ) - 1 = (G.minDegree : ℝ) := by
            push_cast; ring
          rw [h1]
          exact (isddWeight_self (Nat.cast_ne_zero.mpr hmin.ne')).trans
            (isddWeight_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero G.minDegree))).symm
    · have hu_le : G.degree u ≤ G.maxDegree - 1 :=
        Nat.le_sub_one_of_lt (lt_of_le_of_ne (G.degree_le_maxDegree u) hu_max)
      rw [← hcast_sub, isddWeight_eq_isddWeight_iff_of_le (Nat.cast_pos.mpr hmin)
        (Nat.cast_le.mpr (G.minDegree_le_degree v)) (Nat.cast_le.mpr huv)
        (Nat.cast_le.mpr hu_le)]
      simp only [Nat.cast_inj]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, hu_m, _⟩)
        · exact h
        · exact absurd hu_m hu_max

/-- Under the additional gap `G.minDegree + 2 ≤ G.maxDegree`, equality in
`SimpleGraph.isddWeight_secondMin_le` holds if and only if
`G.degree u = G.maxDegree - 1 ∧ G.degree v = G.minDegree`. -/
theorem isddWeight_secondMin_eq_iff_of_add_two_le {u v : V} (hadj : G.Adj u v)
    (huv : G.degree v ≤ G.degree u)
    (hne : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree))
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2)
    (hgap : G.minDegree + 2 ≤ G.maxDegree) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) =
        isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔
      G.degree u = G.maxDegree - 1 ∧ G.degree v = G.minDegree := by
  rw [isddWeight_secondMin_eq_iff hadj huv hne hden]
  exact or_iff_left fun ⟨hstep, _⟩ ↦ by omega

/-- Variant of `SimpleGraph.isddWeight_secondMin_le` where `0 < G.minDegree` automatically
discharges the nonzero-denominator guard. -/
theorem isddWeight_secondMin_le_of_minDegree_pos {u v : V} (hadj : G.Adj u v)
    (huv : G.degree v ≤ G.degree u)
    (hne : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree)) (hmin : 0 < G.minDegree) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) ≤
      isddWeight (G.degree u : ℝ) (G.degree v : ℝ) :=
  isddWeight_secondMin_le hadj huv hne (den_pos_of_minDegree_pos hmin)

/-- Variant of `SimpleGraph.isddWeight_secondMin_eq_iff` where `0 < G.minDegree` automatically
discharges the nonzero-denominator guard. -/
theorem isddWeight_secondMin_eq_iff_of_minDegree_pos {u v : V} (hadj : G.Adj u v)
    (huv : G.degree v ≤ G.degree u)
    (hne : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree)) (hmin : 0 < G.minDegree) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) =
        isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔
      (G.degree u = G.maxDegree - 1 ∧ G.degree v = G.minDegree) ∨
        (G.maxDegree = G.minDegree + 1 ∧
          G.degree u = G.maxDegree ∧ G.degree v = G.maxDegree) :=
  isddWeight_secondMin_eq_iff hadj huv hne (den_pos_of_minDegree_pos hmin)

/-- Variant of `SimpleGraph.isddWeight_secondMin_eq_iff_of_add_two_le` with `0 < G.minDegree`. -/
theorem isddWeight_secondMin_eq_iff_of_minDegree_pos_of_add_two_le {u v : V} (hadj : G.Adj u v)
    (huv : G.degree v ≤ G.degree u)
    (hne : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree)) (hmin : 0 < G.minDegree)
    (hgap : G.minDegree + 2 ≤ G.maxDegree) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) =
        isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔
      G.degree u = G.maxDegree - 1 ∧ G.degree v = G.minDegree :=
  isddWeight_secondMin_eq_iff_of_add_two_le hadj huv hne (den_pos_of_minDegree_pos hmin) hgap

/-- Unordered `edgeDegPair` form of `isddWeight_secondMin_le`. -/
theorem isddWeight_secondMin_le_of_edgeDegPair_ne {u v : V} (hadj : G.Adj u v)
    (hne : edgeDegPair G s(u, v) ≠ (G.maxDegree, G.minDegree))
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) ≤
      isddWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
  rcases le_total (G.degree v) (G.degree u) with huv | hvu
  · have hne' : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree) := fun h ↦ by
      apply hne
      rw [edgeDegPair_mk, max_eq_left huv, min_eq_right huv]
      exact h
    exact isddWeight_secondMin_le hadj huv hne' hden
  · have hne' : (G.degree v, G.degree u) ≠ (G.maxDegree, G.minDegree) := fun h ↦ by
      apply hne
      rw [edgeDegPair_mk, max_eq_right hvu, min_eq_left hvu]
      exact h
    rw [isddWeight_comm (G.degree u : ℝ) (G.degree v : ℝ)]
    exact isddWeight_secondMin_le hadj.symm hvu hne' hden

/-- Sharp unordered `edgeDegPair` equality characterization for
`isddWeight_secondMin_le_of_edgeDegPair_ne`. -/
theorem isddWeight_secondMin_eq_iff_of_edgeDegPair_ne {u v : V} (hadj : G.Adj u v)
    (hne : edgeDegPair G s(u, v) ≠ (G.maxDegree, G.minDegree))
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) =
        isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔
      edgeDegPair G s(u, v) = (G.maxDegree - 1, G.minDegree) ∨
        (G.maxDegree = G.minDegree + 1 ∧
          edgeDegPair G s(u, v) = (G.maxDegree, G.maxDegree)) := by
  rcases le_total (G.degree v) (G.degree u) with huv | hvu
  · have hne' : (G.degree u, G.degree v) ≠ (G.maxDegree, G.minDegree) := fun h ↦ by
      apply hne
      rw [edgeDegPair_mk, max_eq_left huv, min_eq_right huv]
      exact h
    rw [isddWeight_secondMin_eq_iff hadj huv hne' hden, edgeDegPair_mk,
      max_eq_left huv, min_eq_right huv, Prod.mk.injEq, Prod.mk.injEq]
  · have hne' : (G.degree v, G.degree u) ≠ (G.maxDegree, G.minDegree) := fun h ↦ by
      apply hne
      rw [edgeDegPair_mk, max_eq_right hvu, min_eq_left hvu]
      exact h
    rw [isddWeight_comm (G.degree u : ℝ) (G.degree v : ℝ),
      isddWeight_secondMin_eq_iff hadj.symm hvu hne' hden, edgeDegPair_mk,
      max_eq_right hvu, min_eq_left hvu, Prod.mk.injEq, Prod.mk.injEq]

/-- Under `G.minDegree + 2 ≤ G.maxDegree`, unordered `edgeDegPair` equality holds iff
`edgeDegPair G s(u, v) = (G.maxDegree - 1, G.minDegree)`. -/
theorem isddWeight_secondMin_eq_iff_of_edgeDegPair_ne_of_add_two_le {u v : V} (hadj : G.Adj u v)
    (hne : edgeDegPair G s(u, v) ≠ (G.maxDegree, G.minDegree))
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2)
    (hgap : G.minDegree + 2 ≤ G.maxDegree) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) =
        isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ↔
      edgeDegPair G s(u, v) = (G.maxDegree - 1, G.minDegree) := by
  rw [isddWeight_secondMin_eq_iff_of_edgeDegPair_ne hadj hne hden]
  exact or_iff_left fun ⟨hstep, _⟩ ↦ by omega

end EdgeSecondMin

end SecondMinEdgeWeight

/-! ### 2. Tree Edge Weight Bound -/

section TreeBound

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- If a finite tree `T` has an edge `(u, v)` with `T.degree v ≤ T.degree u` and
`(T.degree u, T.degree v) ≠ (|V| - 1, 1)`, then `T` has at least `4` vertices. -/
theorem IsTree.four_le_card_of_adj_ne (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (huv : T.degree v ≤ T.degree u)
    (hne : (T.degree u, T.degree v) ≠ (Fintype.card V - 1, 1)) :
    4 ≤ Fintype.card V := by
  classical
  have huv_ne : u ≠ v := T.ne_of_adj hadj
  have hnt : Nontrivial V := ⟨⟨u, v, huv_ne⟩⟩
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr hnt
  by_contra! hlt
  have hle3 : Fintype.card V ≤ 3 := by omega
  rcases eq_or_lt_of_le hle3 with hcard3 | hcard2
  · have hedge := hT.card_edgeFinset
    have hsum := T.sum_degrees_eq_twice_card_edges
    have hm : #T.edgeFinset = 2 := by omega
    have hmin : T.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
    have hdu_lt : T.degree u < 3 := hcard3 ▸ T.degree_lt_card_verts u
    have hdv_ge : 1 ≤ T.degree v := hmin ▸ T.minDegree_le_degree v
    have hsum4 : ∑ x : V, T.degree x = 4 := by omega
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hpair_sum : ∑ x ∈ ({u, v} : Finset V), T.degree x = T.degree u + T.degree v :=
      Finset.sum_pair huv_ne
    have hrest_card : #(Finset.univ \ ({u, v} : Finset V)) = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ,
        Finset.card_pair huv_ne, hcard3]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrest_card
    have hw_mem : w ∈ Finset.univ \ ({u, v} : Finset V) := hw_eq ▸ Finset.mem_singleton_self w
    have hwu : w ≠ u := by
      intro h; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hw_mem; exact hw_mem.1 h
    have hwv : w ≠ v := by
      intro h; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hw_mem; exact hw_mem.2 h
    have hsplit : T.degree u + T.degree v + T.degree w = 4 := by
      rw [← hsum4, ← Finset.sum_sdiff hsub, hpair_sum, hw_eq, Finset.sum_singleton, add_comm]
    have hdw_ge : 1 ≤ T.degree w := hmin ▸ T.minDegree_le_degree w
    have hdw_lt : T.degree w < 3 := hcard3 ▸ T.degree_lt_card_verts w
    by_cases hdu1 : T.degree u = 1
    · have hdw2 : T.degree w = 2 := by omega
      have hsub_w : T.neighborFinset w ⊆ {u, v} := fun z hz ↦ by
        have hzw : z ≠ w := (T.ne_of_adj ((T.mem_neighborFinset w z).mp hz)).symm
        have hmem_univ : z ∈ Finset.univ := Finset.mem_univ z
        by_contra hnot
        have hz_diff : z ∈ Finset.univ \ ({u, v} : Finset V) :=
          Finset.mem_sdiff.mpr ⟨hmem_univ, hnot⟩
        rw [hw_eq, Finset.mem_singleton] at hz_diff
        exact hzw hz_diff
      have hdegw_le : T.degree w ≤ #({u, v} : Finset V) := by
        rw [← T.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub_w
      have hcard_uv : #({u, v} : Finset V) = 2 := Finset.card_pair huv_ne
      have hfull : T.neighborFinset w = {u, v} := Finset.eq_of_subset_of_card_le hsub_w
        (by rw [T.card_neighborFinset_eq_degree, hdw2, hcard_uv])
      have hadj_wu : T.Adj w u :=
        (T.mem_neighborFinset w u).mp (hfull ▸ Finset.mem_insert_self u {v})
      have hpair_u : ({v, w} : Finset V) ⊆ T.neighborFinset u := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzv | hzw
        · rw [hzv]; exact (T.mem_neighborFinset u v).mpr hadj
        · rw [hzw]; exact (T.mem_neighborFinset u w).mpr hadj_wu.symm
      have hdu2 : 2 ≤ T.degree u := by
        rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair hwv.symm]
        exact Finset.card_le_card hpair_u
      omega
    · have hdu2 : T.degree u = 2 := by omega
      have hdv1 : T.degree v = 1 := by omega
      apply hne
      rw [hcard3]
      exact Prod.ext hdu2 hdv1
  · have hdu_lt : T.degree u < 2 := by have := T.degree_lt_card_verts u; omega
    have hdv_ge : 1 ≤ T.degree v := (adj_degree_pos_nat hadj).2
    apply hne
    have hcard2' : Fintype.card V = 2 := by omega
    rw [hcard2']
    exact Prod.ext (by omega) (by omega)

/-- On any finite tree `T` with an edge `(u, v)` such that `T.degree v ≤ T.degree u` and
`(T.degree u, T.degree v) ≠ (|V| - 1, 1)`, `φ_ISDD(|V| - 1, 1) < φ_ISDD(|V| - 2, 1) ≤
φ_ISDD(d_u, d_v)`. -/
theorem IsTree.isddWeight_ge_card_sub_two (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (huv : T.degree v ≤ T.degree u)
    (hne : (T.degree u, T.degree v) ≠ (Fintype.card V - 1, 1)) :
    isddWeight ((Fintype.card V : ℝ) - 1) 1 < isddWeight ((Fintype.card V : ℝ) - 2) 1 ∧
      isddWeight ((Fintype.card V : ℝ) - 2) 1 ≤ isddWeight (T.degree u : ℝ) (T.degree v : ℝ) := by
  have h4 : 4 ≤ Fintype.card V := IsTree.four_le_card_of_adj_ne hT hadj huv hne
  have hnt : Nontrivial V := ⟨⟨u, v, T.ne_of_adj hadj⟩⟩
  have hmin : T.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
  have hn : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4
  have hlt_strict :
      isddWeight ((Fintype.card V : ℝ) - 1) 1 < isddWeight ((Fintype.card V : ℝ) - 2) 1 := by
    refine lt_of_le_of_ne
      (isddWeight_le_isddWeight_of_le zero_lt_one le_rfl (by linarith) (by linarith)) ?_
    intro heq
    rw [isddWeight_eq_isddWeight_iff_of_le zero_lt_one le_rfl (by linarith) (by linarith)] at heq
    linarith
  refine ⟨hlt_strict, ?_⟩
  by_cases hΔ : T.maxDegree = Fintype.card V - 1
  · have hne' : (T.degree u, T.degree v) ≠ (T.maxDegree, T.minDegree) := by
      rwa [hΔ, hmin]
    have hsec := isddWeight_secondMin_le_of_minDegree_pos hadj huv hne' (by omega)
    rwa [hΔ, hmin, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one,
      show (Fintype.card V : ℝ) - 1 - 1 = (Fintype.card V : ℝ) - 2 by ring] at hsec
  · have hΔ_lt : T.maxDegree < Fintype.card V := T.maxDegree_lt_card_verts
    have hΔ_le : T.maxDegree ≤ Fintype.card V - 2 := by omega
    have hdv1 : 1 ≤ T.degree v := hmin ▸ T.minDegree_le_degree v
    have hdu_le : T.degree u ≤ Fintype.card V - 2 := (T.degree_le_maxDegree u).trans hΔ_le
    have hcast2 : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_ofNat]
    rw [← hcast2]
    exact isddWeight_le_isddWeight_of_le zero_lt_one (by exact_mod_cast hdv1)
      (by exact_mod_cast huv) (by exact_mod_cast hdu_le)

end TreeBound

/-! ### 3. Lower Bound in Terms of `Δ`, `δ`, `m`, and `ℓ` -/

section MaxMinLowerBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_filter_maxMin_eq :
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree)),
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e =
      isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) * (maxMinEdgeCount G : ℝ) := by
  classical
  rw [mul_comm, ← nsmul_eq_mul, maxMinEdgeCount_def]
  have hcongr :
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree)),
          Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
            fun _ _ ↦ isddWeight_comm _ _⟩ e =
        ∑ _e ∈ G.edgeFinset.filter (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree)),
          isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hp : edgeDegPair G e = (G.maxDegree, G.minDegree) := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with | _ u v =>
      rw [edgeDegPair_eq_iff G] at hp
      rcases hp.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [Sym2.lift_mk, hu, hv]
      · simp only [Sym2.lift_mk, hu, hv, isddWeight_comm]
  rw [hcongr, Finset.sum_const]

private lemma card_filter_not_maxMin :
    (#(G.edgeFinset.filter (fun e ↦ edgeDegPair G e ≠ (G.maxDegree, G.minDegree))) : ℝ) =
      (#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ) := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree))
  have hcast :
      (#(G.edgeFinset.filter (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree))) : ℝ) +
        (#(G.edgeFinset.filter (fun e ↦ edgeDegPair G e ≠ (G.maxDegree, G.minDegree))) : ℝ) =
        (#G.edgeFinset : ℝ) := by
    exact_mod_cast hsum
  have hmaxmin :
      #(G.edgeFinset.filter (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree))) =
        maxMinEdgeCount G := by
    rw [maxMinEdgeCount_def]
  linarith [show
    (#(G.edgeFinset.filter (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree))) : ℝ) =
      (maxMinEdgeCount G : ℝ) from congrArg Nat.cast hmaxmin]

private lemma sum_filter_not_maxMin_ge
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2) :
    isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) *
        ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) ≤
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeDegPair G e ≠ (G.maxDegree, G.minDegree)),
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e := by
  classical
  rw [← card_filter_not_maxMin, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he ↦ ?_
  obtain ⟨heG, hne⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with | _ u v =>
    exact isddWeight_secondMin_le_of_edgeDegPair_ne (G.mem_edgeFinset.mp heG) hne hden

private lemma minDegree_pos_of_connected_nonempty (hc : G.Connected)
    (hne : G.edgeFinset.Nonempty) : 0 < G.minDegree := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have : Nontrivial V := ⟨⟨u, v, G.ne_of_adj (G.mem_edgeFinset.mp he)⟩⟩
    exact hc.preconnected.minDegree_pos_of_nontrivial

private lemma edgeFinset_nonempty_of_connected_nontrivial (hc : G.Connected) [Nontrivial V] :
    G.edgeFinset.Nonempty := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hc u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ => exact ⟨s(u, z), G.mem_edgeFinset.mpr hadj⟩

variable (G) in
/-- General lower bound on $ISDD(G)$ in terms of `G.maxDegree`, `G.minDegree`,
`#G.edgeFinset`, and `maxMinEdgeCount G`, guarded by `0 < (Δ - 1)^2 + δ^2`. -/
theorem inverseSymmetricDivisionDegIndex_ge_maxMin_bound
    (hden : 0 < ((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2) :
    isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) * (maxMinEdgeCount G : ℝ) +
        isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) *
          ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) ≤
      G.inverseSymmetricDivisionDegIndex := by
  classical
  rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← Finset.sum_filter_add_sum_filter_not G.edgeFinset
      (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree))]
  rw [sum_filter_maxMin_eq]
  exact add_le_add_right (sum_filter_not_maxMin_ge hden) _

/-- Connected lower bound on $ISDD(G)$ in terms of `G.maxDegree`, `G.minDegree`, `#G.edgeFinset`,
and `maxMinEdgeCount G` (automatically discharging the nonzero-denominator guard). -/
theorem Connected.inverseSymmetricDivisionDegIndex_ge_maxMin_bound (hc : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) * (maxMinEdgeCount G : ℝ) +
        isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) *
          ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) ≤
      G.inverseSymmetricDivisionDegIndex :=
  Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_ge_maxMin_bound G
    (den_pos_of_minDegree_pos (minDegree_pos_of_connected_nonempty hc hne))

private lemma connected_eq_maxMin_bound_of_step_one (hc : G.Connected)
    (hne : G.edgeFinset.Nonempty) (hstep : G.maxDegree = G.minDegree + 1) :
    isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) * (maxMinEdgeCount G : ℝ) +
        isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) *
          ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) =
      G.inverseSymmetricDivisionDegIndex := by
  classical
  have hmin : 0 < G.minDegree := minDegree_pos_of_connected_nonempty hc hne
  rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← Finset.sum_filter_add_sum_filter_not G.edgeFinset
      (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree)),
    sum_filter_maxMin_eq, ← card_filter_not_maxMin]
  congr 1
  have hleft : isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) = 1 / 2 := by
    rw [hstep, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact isddWeight_self (Nat.cast_ne_zero.mpr hmin.ne')
  rw [hleft, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨heG, hne_p⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with | _ u v =>
    have hdu_le := G.degree_le_maxDegree u
    have hdv_le := G.degree_le_maxDegree v
    have hdu_ge := G.minDegree_le_degree u
    have hdv_ge := G.minDegree_le_degree v
    have hdeg_eq : G.degree u = G.degree v := by
      by_contra hne_deg
      apply hne_p
      rw [edgeDegPair_mk, hstep]
      rcases lt_or_gt_of_ne hne_deg with hlt | hgt
      · have hu_eq : G.degree u = G.minDegree := by omega
        have hv_eq : G.degree v = G.minDegree + 1 := by omega
        rw [hu_eq, hv_eq, max_eq_right (by omega), min_eq_left (by omega)]
      · have hu_eq : G.degree u = G.minDegree + 1 := by omega
        have hv_eq : G.degree v = G.minDegree := by omega
        rw [hu_eq, hv_eq, max_eq_left (by omega), min_eq_right (by omega)]
    have hu_pos : (G.degree u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (adj_degree_pos_nat (G.mem_edgeFinset.mp heG)).1.ne'
    simp only [Sym2.lift_mk, hdeg_eq]
    rw [← hdeg_eq, isddWeight_self hu_pos]

private lemma connected_eq_maxMin_bound_imp_of_add_two_le (hc : G.Connected)
    (hne : G.edgeFinset.Nonempty) (hgap : G.minDegree + 2 ≤ G.maxDegree)
    (heq : isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) * (maxMinEdgeCount G : ℝ) +
        isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) *
          ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) =
      G.inverseSymmetricDivisionDegIndex) :
    G.IsSemiregularBipartite G.maxDegree G.minDegree ∨ IsInGammaOne G := by
  classical
  have : Nonempty V := hc.nonempty
  have hmin : 0 < G.minDegree := minDegree_pos_of_connected_nonempty hc hne
  have hden := den_pos_of_minDegree_pos hmin
  rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← Finset.sum_filter_add_sum_filter_not G.edgeFinset
      (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree)),
    sum_filter_maxMin_eq] at heq
  have hsum_not :
      ∑ _e ∈ G.edgeFinset.filter (fun e ↦ edgeDegPair G e ≠ (G.maxDegree, G.minDegree)),
          isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) =
        ∑ e ∈ G.edgeFinset.filter (fun e ↦ edgeDegPair G e ≠ (G.maxDegree, G.minDegree)),
          Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
            fun _ _ ↦ isddWeight_comm _ _⟩ e := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, card_filter_not_maxMin]
    linarith
  rw [Finset.sum_eq_sum_iff_of_le fun e he ↦ ?_] at hsum_not
  · have hall : ∀ e ∈ G.edgeFinset, edgeDegPair G e ≠ (G.maxDegree, G.minDegree) →
        edgeDegPair G e = (G.maxDegree - 1, G.minDegree) := fun e heG hne_e ↦ by
      have hwt := hsum_not e (Finset.mem_filter.mpr ⟨heG, hne_e⟩)
      revert heG hne_e hwt
      induction e using Sym2.ind with | _ u v =>
        intro heG hne_e hwt
        exact (isddWeight_secondMin_eq_iff_of_edgeDegPair_ne_of_add_two_le
          (G.mem_edgeFinset.mp heG) hne_e hden hgap).mp hwt
    have hpos_ell : 0 < maxMinEdgeCount G := by
      by_contra h0
      have h0' : maxMinEdgeCount G = 0 := by omega
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      have hv_pos : 0 < G.degree v := hv ▸ (by omega : 0 < G.maxDegree)
      obtain ⟨w, hvw⟩ := Finset.card_pos.mp ((G.card_neighborFinset_eq_degree v) ▸ hv_pos)
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
      have heG : s(v, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      have hne_vw : edgeDegPair G s(v, w) ≠ (G.maxDegree, G.minDegree) := by
        intro hp
        have hmem : s(v, w) ∈
            G.edgeFinset.filter (fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree)) :=
          Finset.mem_filter.mpr ⟨heG, hp⟩
        have hpos' : 0 < maxMinEdgeCount G := by
          rw [maxMinEdgeCount_def]
          exact Finset.card_pos.mpr ⟨s(v, w), by simpa using hmem⟩
        omega
      have hpair := hall s(v, w) heG hne_vw
      rw [edgeDegPair_mk, Prod.mk.injEq] at hpair
      have hle : G.maxDegree ≤ max (G.degree v) (G.degree w) := hv ▸ le_max_left _ _
      omega
    rcases eq_or_lt_of_le (maxMinEdgeCount_le_card_edgeFinset G) with hfull | hlt_m
    · left
      have hall_maxmin : ∀ e ∈ G.edgeFinset,
          edgeDegPair G e = (G.maxDegree, G.minDegree) := by
        rw [maxMinEdgeCount_def, Finset.card_filter_eq_iff] at hfull
        exact hfull
      have hdeg_mem : ∀ x : V, G.degree x = G.maxDegree ∨ G.degree x = G.minDegree := fun x ↦ by
        obtain ⟨e, he⟩ := hne
        have hnt : Nontrivial V := by
          induction e using Sym2.ind with | _ a b =>
            exact ⟨⟨a, b, G.ne_of_adj (G.mem_edgeFinset.mp he)⟩⟩
        obtain ⟨y, hy⟩ := exists_ne x
        obtain ⟨w⟩ := hc x y
        cases w with
        | nil => exact absurd rfl hy
        | @cons _ z _ hadj _ =>
          have hpair := hall_maxmin s(x, z) (G.mem_edgeFinset.mpr hadj)
          rw [edgeDegPair_eq_iff G] at hpair
          rcases hpair.2 with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact Or.inl hx
          · exact Or.inr hx
      refine ⟨{x | G.degree x = G.maxDegree}, {x | G.degree x = G.minDegree},
        Set.ext fun x ↦ by simpa [Set.mem_union] using hdeg_mem x,
        ⟨Set.disjoint_left.mpr fun x hxM hxm ↦ ?_, fun u v huv ↦ ?_⟩,
        fun _ hx ↦ hx, fun _ hx ↦ hx⟩
      · have hM : G.degree x = G.maxDegree := hxM
        have hm : G.degree x = G.minDegree := hxm
        omega
      · have hpair := hall_maxmin s(u, v) (G.mem_edgeFinset.mpr huv)
        rw [edgeDegPair_eq_iff G] at hpair
        exact hpair.2
    · right
      rw [isInGammaOne_iff]
      refine ⟨hc, hpos_ell, hlt_m, fun e heG ↦ ?_⟩
      by_cases hp : edgeDegPair G e = (G.maxDegree, G.minDegree)
      · exact Or.inl hp
      · exact Or.inr (hall e heG hp)
  · obtain ⟨heG, hne_e⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
      exact isddWeight_secondMin_le_of_edgeDegPair_ne (G.mem_edgeFinset.mp heG) hne_e hden

/-- Sharp connected equality characterization for
`Connected.inverseSymmetricDivisionDegIndex_ge_maxMin_bound`: equality holds if and
only if `G` is regular, `(Δ, δ)`-semiregular bipartite, in $\Gamma_1$, or satisfies
`Δ = δ + 1`. -/
theorem Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff (hc : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) * (maxMinEdgeCount G : ℝ) +
        isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) *
          ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) =
        G.inverseSymmetricDivisionDegIndex ↔
      G.IsRegular ∨ G.IsSemiregularBipartite G.maxDegree G.minDegree ∨ IsInGammaOne G ∨
        G.maxDegree = G.minDegree + 1 := by
  have hmin : 0 < G.minDegree := minDegree_pos_of_connected_nonempty hc hne
  constructor
  · intro heq
    rcases eq_or_lt_of_le G.minDegree_le_maxDegree with hreg | hlt
    · exact Or.inl ((G.isRegular_iff_minDegree_eq_maxDegree).mpr hreg)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hstep | hgap
      · exact Or.inr (Or.inr (Or.inr hstep.symm))
      · rcases connected_eq_maxMin_bound_imp_of_add_two_le hc hne hgap heq with hsr | hg1
        · exact Or.inr (Or.inl hsr)
        · exact Or.inr (Or.inr (Or.inl hg1))
  · rintro (hreg | hsr | hg1 | hstep)
    · have : Nonempty V := hc.nonempty
      have hd := hreg.isRegularOfDegree_minDegree
      rw [IsRegular.maxMinEdgeCount_eq hreg, hreg.inverseSymmetricDivisionDegIndex_eq,
        hd.maxDegree_eq, hd.minDegree_eq, isddWeight_self (Nat.cast_ne_zero.mpr hmin.ne')]
      ring
    · rw [IsSemiregularBipartite.maxMinEdgeCount_eq hsr,
        ← hsr.card_mul_isddWeight_minDegree_maxDegree_eq]
      ring
    · rw [hg1.inverseSymmetricDivisionDegIndex_eq, isddWeight_def, isddWeight_def]
    · exact connected_eq_maxMin_bound_of_step_one hc hne hstep

/-- Under the gap condition `G.minDegree + 2 ≤ G.maxDegree`, equality in
`Connected.inverseSymmetricDivisionDegIndex_ge_maxMin_bound` holds if and only if
`G` is regular, `(Δ, δ)`-semiregular bipartite, or in $\Gamma_1$. -/
theorem Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff_of_add_two_le
    (hc : G.Connected) (hne : G.edgeFinset.Nonempty) (hgap : G.minDegree + 2 ≤ G.maxDegree) :
    isddWeight (G.maxDegree : ℝ) (G.minDegree : ℝ) * (maxMinEdgeCount G : ℝ) +
        isddWeight ((G.maxDegree : ℝ) - 1) (G.minDegree : ℝ) *
          ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) =
        G.inverseSymmetricDivisionDegIndex ↔
      G.IsRegular ∨ G.IsSemiregularBipartite G.maxDegree G.minDegree ∨ IsInGammaOne G := by
  rw [Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff hc hne]
  exact ⟨fun h ↦ h.elim Or.inl (fun h ↦ h.elim (Or.inr ∘ Or.inl)
    (fun h ↦ h.elim (Or.inr ∘ Or.inr) fun hstep ↦ by omega)),
    fun h ↦ h.elim Or.inl (fun h ↦ h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))⟩

end MaxMinLowerBound

/-! ### 4. Second-Maximum Edge Weight Upper Bound -/

section SecondMaxEdgeWeight

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma maxDegree_sub_one_identity (a b M : ℝ) :
    M * (M - 1) * (a ^ 2 + b ^ 2) - a * b * (M ^ 2 + (M - 1) ^ 2) =
      ((M - 1) * a - M * b) * (M * a - (M - 1) * b) := by
  ring

/-- Edge-weight upper bound for unequal-degree adjacent vertices: if `G.Adj u v` and
`G.degree v < G.degree u`, then `φ_ISDD(d_u, d_v) ≤ φ_ISDD(Δ, Δ - 1)`. -/
theorem isddWeight_le_maxDegree_sub_one {u v : V} (hadj : G.Adj u v)
    (hgt : G.degree v < G.degree u) :
    isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
      isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) := by
  have hv1 : 1 ≤ G.degree v := (adj_degree_pos_nat hadj).2
  have hu_le : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
  have hM2 : 2 ≤ G.maxDegree := by omega
  have ha : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast (by omega : 0 < G.degree u)
  have hb : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hv1
  have hM : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hM2
  have hden1 : 0 < (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := by positivity
  have hden2 : 0 < (G.maxDegree : ℝ) ^ 2 + ((G.maxDegree : ℝ) - 1) ^ 2 := by positivity
  rw [isddWeight_def, isddWeight_def, div_le_div_iff₀ hden1 hden2]
  have hid := maxDegree_sub_one_identity (G.degree u : ℝ) (G.degree v : ℝ) (G.maxDegree : ℝ)
  have hba_le : (G.degree v : ℝ) ≤ (G.degree u : ℝ) - 1 := by
    have hnat : G.degree v + 1 ≤ G.degree u := hgt
    have hcast : ((G.degree v + 1 : ℕ) : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have ha_le : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hu_le
  have hf1 :
      0 ≤ ((G.maxDegree : ℝ) - 1) * (G.degree u : ℝ) - (G.maxDegree : ℝ) * (G.degree v : ℝ) := by
    nlinarith
  have hf2 :
      0 ≤ (G.maxDegree : ℝ) * (G.degree u : ℝ) - ((G.maxDegree : ℝ) - 1) * (G.degree v : ℝ) := by
    nlinarith
  linarith [mul_nonneg hf1 hf2]

/-- Equality characterization in `SimpleGraph.isddWeight_le_maxDegree_sub_one`: for `G.Adj u v`
with `G.degree v < G.degree u`, equality holds if and only if
`G.degree u = G.maxDegree ∧ G.degree v = G.maxDegree - 1`. -/
theorem isddWeight_eq_maxDegree_sub_one_iff {u v : V} (hadj : G.Adj u v)
    (hgt : G.degree v < G.degree u) :
    isddWeight (G.degree u : ℝ) (G.degree v : ℝ) =
        isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) ↔
      G.degree u = G.maxDegree ∧ G.degree v = G.maxDegree - 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · have hv1 : 1 ≤ G.degree v := (adj_degree_pos_nat hadj).2
    have hu_le : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    have hM2 : 2 ≤ G.maxDegree := by omega
    have hM : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hM2
    have hden1 : 0 < (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := by positivity
    have hden2 : 0 < (G.maxDegree : ℝ) ^ 2 + ((G.maxDegree : ℝ) - 1) ^ 2 := by positivity
    rw [isddWeight_def, isddWeight_def, div_eq_div_iff hden1.ne' hden2.ne'] at heq
    have hid := maxDegree_sub_one_identity (G.degree u : ℝ) (G.degree v : ℝ) (G.maxDegree : ℝ)
    have hprod : (((G.maxDegree : ℝ) - 1) * (G.degree u : ℝ) -
        (G.maxDegree : ℝ) * (G.degree v : ℝ)) *
        ((G.maxDegree : ℝ) * (G.degree u : ℝ) -
          ((G.maxDegree : ℝ) - 1) * (G.degree v : ℝ)) = 0 := by linarith
    have hba_le : (G.degree v : ℝ) ≤ (G.degree u : ℝ) - 1 := by
      have hnat : G.degree v + 1 ≤ G.degree u := hgt
      have hcast : ((G.degree v + 1 : ℕ) : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    have ha_le : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hu_le
    have hf2_pos : 0 < (G.maxDegree : ℝ) * (G.degree u : ℝ) -
        ((G.maxDegree : ℝ) - 1) * (G.degree v : ℝ) := by
      have hb_pos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hv1
      nlinarith
    have hf1_eq : ((G.maxDegree : ℝ) - 1) * (G.degree u : ℝ) -
        (G.maxDegree : ℝ) * (G.degree v : ℝ) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hf2_pos.ne'
    have hdecomp : ((G.maxDegree : ℝ) - (G.degree u : ℝ)) +
        (G.maxDegree : ℝ) * ((G.degree u : ℝ) - 1 - (G.degree v : ℝ)) = 0 := by linarith
    have ht1 : 0 ≤ (G.maxDegree : ℝ) - (G.degree u : ℝ) := by linarith
    have ht2 : 0 ≤ (G.maxDegree : ℝ) * ((G.degree u : ℝ) - 1 - (G.degree v : ℝ)) := by nlinarith
    have hdu_eq : (G.degree u : ℝ) = (G.maxDegree : ℝ) := by linarith
    have hdv_eq : (G.degree v : ℝ) = (G.maxDegree : ℝ) - 1 := by
      have hmul : (G.maxDegree : ℝ) * ((G.degree u : ℝ) - 1 - (G.degree v : ℝ)) = 0 := by
        linarith
      have hsub : (G.degree u : ℝ) - 1 - (G.degree v : ℝ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (by linarith)
      linarith
    have hdu_nat : G.degree u = G.maxDegree := by exact_mod_cast hdu_eq
    have hdv_nat : (G.degree v : ℝ) = ((G.maxDegree - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ G.maxDegree), Nat.cast_one]
      exact hdv_eq
    exact ⟨hdu_nat, by exact_mod_cast hdv_nat⟩
  · have hM1 : 1 ≤ G.maxDegree := by omega
    rw [hu, hv, Nat.cast_sub hM1, Nat.cast_one]

end SecondMaxEdgeWeight

/-! ### 5. Upper Bounds in Terms of `Δ`, `m`, `n`, and `k` -/

section EqualDegUpperBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_filter_equalDeg_eq :
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2),
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e =
      (equalDegEdgeCount G : ℝ) / 2 := by
  classical
  rw [div_eq_mul_inv, ← nsmul_eq_mul, equalDegEdgeCount_def]
  have hcongr :
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2),
          Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
            fun _ _ ↦ isddWeight_comm _ _⟩ e =
        ∑ _e ∈ G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2),
          (2 : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨heG, hq⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
      have hdeg_eq : G.degree u = G.degree v := (edgeDegPair_fst_eq_snd_iff G).mp hq
      have hu_ne : (G.degree u : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (adj_degree_pos_nat (G.mem_edgeFinset.mp heG)).1.ne'
      simp only [Sym2.lift_mk, hdeg_eq]
      rw [← hdeg_eq, isddWeight_self hu_ne]
      norm_num
  rw [hcongr, Finset.sum_const]

private lemma card_filter_not_equalDeg :
    (#(G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 ≠ (edgeDegPair G e).2)) : ℝ) =
      (#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ) := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2)
  have hcast :
      (#(G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2)) : ℝ) +
        (#(G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 ≠ (edgeDegPair G e).2)) : ℝ) =
        (#G.edgeFinset : ℝ) := by
    exact_mod_cast hsum
  have heq_cnt :
      #(G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2)) =
        equalDegEdgeCount G := by
    rw [equalDegEdgeCount_def]
  linarith [show
    (#(G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2)) : ℝ) =
      (equalDegEdgeCount G : ℝ) from congrArg Nat.cast heq_cnt]

private lemma isddWeight_edge_le_maxDegree_sub_one {u v : V} (hadj : G.Adj u v)
    (hne : (edgeDegPair G s(u, v)).1 ≠ (edgeDegPair G s(u, v)).2) :
    isddWeight (G.degree u : ℝ) (G.degree v : ℝ) ≤
      isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) := by
  have hne_deg : G.degree u ≠ G.degree v :=
    fun h ↦ hne ((edgeDegPair_fst_eq_snd_iff G).mpr h)
  rcases lt_or_gt_of_ne hne_deg with hlt | hgt
  · rw [isddWeight_comm (G.degree u : ℝ) (G.degree v : ℝ)]
    exact isddWeight_le_maxDegree_sub_one hadj.symm hlt
  · exact isddWeight_le_maxDegree_sub_one hadj hgt

private lemma isddWeight_edge_eq_maxDegree_sub_one_iff {u v : V} (hadj : G.Adj u v)
    (hne : (edgeDegPair G s(u, v)).1 ≠ (edgeDegPair G s(u, v)).2) :
    isddWeight (G.degree u : ℝ) (G.degree v : ℝ) =
        isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) ↔
      edgeDegPair G s(u, v) = (G.maxDegree, G.maxDegree - 1) := by
  have hne_deg : G.degree u ≠ G.degree v :=
    fun h ↦ hne ((edgeDegPair_fst_eq_snd_iff G).mpr h)
  rcases lt_or_gt_of_ne hne_deg with hlt | hgt
  · rw [isddWeight_comm (G.degree u : ℝ) (G.degree v : ℝ),
      isddWeight_eq_maxDegree_sub_one_iff hadj.symm hlt,
      edgeDegPair_eq_iff_of_le G (by omega : G.maxDegree - 1 ≤ G.maxDegree)]
    constructor
    · rintro ⟨hv, hu⟩; exact Or.inr ⟨hu, hv⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · omega
      · exact ⟨hv, hu⟩
  · rw [isddWeight_eq_maxDegree_sub_one_iff hadj hgt,
      edgeDegPair_eq_iff_of_le G (by omega : G.maxDegree - 1 ≤ G.maxDegree)]
    constructor
    · rintro ⟨hu, hv⟩; exact Or.inl ⟨hu, hv⟩
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact ⟨hu, hv⟩
      · omega

private lemma sum_filter_not_equalDeg_le :
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 ≠ (edgeDegPair G e).2),
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e ≤
      isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
        ((#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ)) := by
  classical
  rw [← card_filter_not_equalDeg, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he ↦ ?_
  obtain ⟨heG, hne⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with | _ u v =>
    exact isddWeight_edge_le_maxDegree_sub_one (G.mem_edgeFinset.mp heG) hne

variable (G) in
/-- Upper bound on $ISDD(G)$ in terms of `#G.edgeFinset`, `G.maxDegree`, and
`equalDegEdgeCount G`. -/
theorem inverseSymmetricDivisionDegIndex_le_equalDeg_bound :
    G.inverseSymmetricDivisionDegIndex ≤
      (equalDegEdgeCount G : ℝ) / 2 +
        isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
          ((#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ)) := by
  classical
  rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← Finset.sum_filter_add_sum_filter_not G.edgeFinset
      (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2),
    sum_filter_equalDeg_eq]
  exact add_le_add_right sum_filter_not_equalDeg_le _

private lemma connected_eq_equalDeg_bound_imp (hc : G.Connected)
    (heq : G.inverseSymmetricDivisionDegIndex =
      (equalDegEdgeCount G : ℝ) / 2 +
        isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
          ((#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ))) :
    G.IsRegular ∨ G.IsSemiregularBipartite G.maxDegree (G.maxDegree - 1) ∨ IsInGammaTwo G := by
  classical
  rcases eq_or_lt_of_le G.minDegree_le_maxDegree with hreg | hlt
  · exact Or.inl ((G.isRegular_iff_minDegree_eq_maxDegree).mpr hreg)
  · have hnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      simp at hlt
    have hne_edge : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_connected_nontrivial hc
    rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
      ← Finset.sum_filter_add_sum_filter_not G.edgeFinset
        (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2),
      sum_filter_equalDeg_eq] at heq
    have hsum_not :
        ∑ e ∈ G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 ≠ (edgeDegPair G e).2),
            Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
              fun _ _ ↦ isddWeight_comm _ _⟩ e =
          ∑ _e ∈ G.edgeFinset.filter (fun e ↦ (edgeDegPair G e).1 ≠ (edgeDegPair G e).2),
            isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, card_filter_not_equalDeg]
      linarith
    rw [Finset.sum_eq_sum_iff_of_le fun e he ↦ ?_] at hsum_not
    · have hall_ne : ∀ e ∈ G.edgeFinset, (edgeDegPair G e).1 ≠ (edgeDegPair G e).2 →
          edgeDegPair G e = (G.maxDegree, G.maxDegree - 1) := fun e heG hne_e ↦ by
        have hwt := hsum_not e (Finset.mem_filter.mpr (by exact ⟨heG, hne_e⟩))
        induction e using Sym2.ind with | _ u v =>
          exact (isddWeight_edge_eq_maxDegree_sub_one_iff
            (G.mem_edgeFinset.mp heG) hne_e).mp hwt
      rcases eq_or_lt_of_le (equalDegEdgeCount_le_card_edgeFinset G) with hfull | hlt_k
      · left
        rw [equalDegEdgeCount_def, Finset.card_filter_eq_iff] at hfull
        exact isRegular_of_forall_adj_degree_eq hc fun u v hadj ↦
          (edgeDegPair_fst_eq_snd_iff G).mp (hfull s(u, v) (G.mem_edgeFinset.mpr hadj))
      · have hex_ne : ∃ e ∈ G.edgeFinset, (edgeDegPair G e).1 ≠ (edgeDegPair G e).2 := by
          by_contra hnone
          push Not at hnone
          have hfull : equalDegEdgeCount G = #G.edgeFinset := by
            rw [equalDegEdgeCount_def, Finset.card_filter_eq_iff]
            exact hnone
          omega
        obtain ⟨e₀, he₀G, hne₀⟩ := hex_ne
        have hpair₀ := hall_ne e₀ he₀G hne₀
        have hΔ2 : 2 ≤ G.maxDegree := by
          revert he₀G hne₀ hpair₀
          induction e₀ using Sym2.ind with | _ u v =>
            intro he₀G hne₀ _
            have hadj₀ : G.Adj u v := G.mem_edgeFinset.mp he₀G
            obtain ⟨hu1, hv1⟩ := adj_degree_pos_nat hadj₀
            have hne_uv : G.degree u ≠ G.degree v :=
              fun h ↦ hne₀ ((edgeDegPair_fst_eq_snd_iff G).mpr h)
            have hle_u := G.degree_le_maxDegree u
            have hle_v := G.degree_le_maxDegree v
            omega
        rcases Nat.eq_zero_or_pos (equalDegEdgeCount G) with hk0 | hk_pos
        · right; left
          have hall_edge : ∀ e ∈ G.edgeFinset,
              edgeDegPair G e = (G.maxDegree, G.maxDegree - 1) := fun e heG ↦ by
            apply hall_ne e heG
            intro hq
            have hmem : e ∈ G.edgeFinset.filter
                (fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2) :=
              Finset.mem_filter.mpr ⟨heG, hq⟩
            have hpos' : 0 < equalDegEdgeCount G := by
              rw [equalDegEdgeCount_def]
              exact Finset.card_pos.mpr ⟨e, by simpa using hmem⟩
            omega
          have hdeg_mem : ∀ x : V,
              G.degree x = G.maxDegree ∨ G.degree x = G.maxDegree - 1 := fun x ↦ by
            obtain ⟨y, hy⟩ := exists_ne x
            obtain ⟨w⟩ := hc x y
            cases w with
            | nil => exact absurd rfl hy
            | @cons _ z _ hadj _ =>
              have hpair := hall_edge s(x, z) (G.mem_edgeFinset.mpr hadj)
              rw [edgeDegPair_eq_iff G] at hpair
              rcases hpair.2 with ⟨hx, _⟩ | ⟨hx, _⟩
              · exact Or.inl hx
              · exact Or.inr hx
          refine ⟨{x | G.degree x = G.maxDegree}, {x | G.degree x = G.maxDegree - 1},
            Set.ext fun x ↦ by simpa [Set.mem_union] using hdeg_mem x,
            ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_, fun u v huv ↦ ?_⟩,
            fun _ hx ↦ hx, fun _ hx ↦ hx⟩
          · have h1 : G.degree x = G.maxDegree := hx1
            have h2 : G.degree x = G.maxDegree - 1 := hx2
            omega
          · have hpair := hall_edge s(u, v) (G.mem_edgeFinset.mpr huv)
            rw [edgeDegPair_eq_iff G] at hpair
            exact hpair.2
        · right; right
          obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
          have hdeg_all : ∀ x : V,
              G.degree x = G.maxDegree ∨ G.degree x = G.maxDegree - 1 := fun x ↦ by
            obtain ⟨w⟩ := hc v₀ x
            have hwalk : ∀ a b : V, G.Walk a b →
                (G.degree a = G.maxDegree ∨ G.degree a = G.maxDegree - 1) →
                (G.degree b = G.maxDegree ∨ G.degree b = G.maxDegree - 1) := by
              intro a b p ha
              induction p with
              | nil => exact ha
              | @cons x' y' z' hadj _ ih =>
                apply ih
                by_cases heq_deg : G.degree x' = G.degree y'
                · rwa [← heq_deg]
                · have hne_xy :
                      (edgeDegPair G s(x', y')).1 ≠ (edgeDegPair G s(x', y')).2 := by
                    rw [ne_eq, edgeDegPair_fst_eq_snd_iff G]
                    exact heq_deg
                  have hpair := hall_ne s(x', y') (G.mem_edgeFinset.mpr hadj) hne_xy
                  rw [edgeDegPair_eq_iff G] at hpair
                  rcases hpair.2 with ⟨_, hy⟩ | ⟨_, hy⟩
                  · exact Or.inr hy
                  · exact Or.inl hy
            exact hwalk v₀ x w (Or.inl hv₀.symm)
          rw [isInGammaTwo_iff]
          refine ⟨hc, hk_pos, hlt_k, fun e heG ↦ ?_⟩
          by_cases hq : (edgeDegPair G e).1 = (edgeDegPair G e).2
          · induction e using Sym2.ind with | _ u v =>
              have huv_eq : G.degree u = G.degree v :=
                (edgeDegPair_fst_eq_snd_iff G).mp hq
              rcases hdeg_all u with hu | hu
              · left; rw [edgeDegPair_mk, hu, ← huv_eq, hu, max_self, min_self]
              · right; left; rw [edgeDegPair_mk, hu, ← huv_eq, hu, max_self, min_self]
          · exact Or.inr (Or.inr (hall_ne e heG hq))
    · obtain ⟨heG, hne_e⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
        exact isddWeight_edge_le_maxDegree_sub_one (G.mem_edgeFinset.mp heG) hne_e

private lemma connected_eq_equalDeg_bound_of_semiregular (hc : G.Connected)
    (hsr : G.IsSemiregularBipartite G.maxDegree (G.maxDegree - 1)) :
    G.inverseSymmetricDivisionDegIndex =
      (equalDegEdgeCount G : ℝ) / 2 +
        isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
          ((#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ)) := by
  rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
  · have hreg : G.IsRegular := ⟨0, fun v ↦ by have := G.degree_le_maxDegree v; omega⟩
    rw [hreg.inverseSymmetricDivisionDegIndex_eq, IsRegular.equalDegEdgeCount_eq hreg]
    ring
  · have hnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      simp at hpos
    have hne_edge : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_connected_nontrivial hc
    have hmin_pos : 0 < G.minDegree := minDegree_pos_of_connected_nonempty hc hne_edge
    have hmin_eq : G.minDegree = G.maxDegree - 1 := by
      rw [IsSemiregularBipartite.minDegree_eq hsr hne_edge]
      exact min_eq_right (Nat.sub_le _ _)
    have hΔ2 : 2 ≤ G.maxDegree := by omega
    rw [hsr.inverseSymmetricDivisionDegIndex_eq,
      IsSemiregularBipartite.equalDegEdgeCount_eq_zero_of_maxDegree_sub_one hsr,
      Nat.cast_sub (by omega : 1 ≤ G.maxDegree), Nat.cast_one, isddWeight_def]
    ring

/-- Connected equality characterization for
`inverseSymmetricDivisionDegIndex_le_equalDeg_bound`: equality holds if and only if
`G` is regular, `(Δ, Δ - 1)`-semiregular bipartite, or in $\Gamma_2$. -/
theorem Connected.inverseSymmetricDivisionDegIndex_eq_equalDeg_bound_iff (hc : G.Connected) :
    G.inverseSymmetricDivisionDegIndex =
        (equalDegEdgeCount G : ℝ) / 2 +
          isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
            ((#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ)) ↔
      G.IsRegular ∨ G.IsSemiregularBipartite G.maxDegree (G.maxDegree - 1) ∨ IsInGammaTwo G := by
  refine ⟨connected_eq_equalDeg_bound_imp hc, ?_⟩
  rintro (hreg | hsr | hg2)
  · rw [hreg.inverseSymmetricDivisionDegIndex_eq, IsRegular.equalDegEdgeCount_eq hreg]
    ring
  · exact connected_eq_equalDeg_bound_of_semiregular hc hsr
  · rw [hg2.inverseSymmetricDivisionDegIndex_eq, isddWeight_def]

private lemma two_mul_card_edgeFinset_le_card_mul_maxDegree :
    2 * #G.edgeFinset ≤ Fintype.card V * G.maxDegree := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v ≤ ∑ _v : V, G.maxDegree :=
      Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
    _ = Fintype.card V * G.maxDegree := by simp [smul_eq_mul]

private lemma isddWeight_maxDegree_sub_one_nonneg :
    0 ≤ isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
  · rw [h0, Nat.cast_zero, isddWeight_zero_left]
  · have hge1 : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hpos
    exact isddWeight_nonneg (by linarith) (by linarith)

variable (G) in
/-- Upper bound on $ISDD(G)$ in terms of `Fintype.card V`, `G.maxDegree`, and
`equalDegEdgeCount G`. -/
theorem inverseSymmetricDivisionDegIndex_le_order_maxDegree_bound :
    G.inverseSymmetricDivisionDegIndex ≤
      (equalDegEdgeCount G : ℝ) / 2 +
        isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
          ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) / 2 - (equalDegEdgeCount G : ℝ)) := by
  have hm_le : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) / 2 := by
    have hnat : (2 : ℝ) * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
      exact_mod_cast two_mul_card_edgeFinset_le_card_mul_maxDegree
    linarith
  have h1 := inverseSymmetricDivisionDegIndex_le_equalDeg_bound G
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hm_le (equalDegEdgeCount G : ℝ))
    (isddWeight_maxDegree_sub_one_nonneg (G := G))
  linarith

/-- Connected equality characterization for
`inverseSymmetricDivisionDegIndex_le_order_maxDegree_bound`: equality holds if and
only if `G` is regular. -/
theorem Connected.inverseSymmetricDivisionDegIndex_eq_order_maxDegree_bound_iff (hc : G.Connected) :
    G.inverseSymmetricDivisionDegIndex =
        (equalDegEdgeCount G : ℝ) / 2 +
          isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
            ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) / 2 - (equalDegEdgeCount G : ℝ)) ↔
      G.IsRegular := by
  constructor
  · intro heq
    rcases Nat.lt_trichotomy G.maxDegree 1 with h0 | h1 | h2
    · have hmax0 : G.maxDegree = 0 := by omega
      exact ⟨0, fun v ↦ by have := G.degree_le_maxDegree v; omega⟩
    · have hnt : Nontrivial V := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        simp at h1
      have hne_edge : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_connected_nontrivial hc
      have hmin_pos : 0 < G.minDegree := minDegree_pos_of_connected_nonempty hc hne_edge
      have hmin_le : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
      have hmin_max : G.minDegree = G.maxDegree := by omega
      exact (G.isRegular_iff_minDegree_eq_maxDegree).mpr hmin_max
    · have hwt_pos : 0 < isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) := by
        have hM : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast h2
        exact isddWeight_pos (by linarith) (by linarith)
      have h1 := inverseSymmetricDivisionDegIndex_le_equalDeg_bound G
      have hm_le : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) / 2 := by
        have hnat : (2 : ℝ) * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
          exact_mod_cast two_mul_card_edgeFinset_le_card_mul_maxDegree
        linarith
      have h2' := mul_le_mul_of_nonneg_left (sub_le_sub_right hm_le (equalDegEdgeCount G : ℝ))
        hwt_pos.le
      have hmul_eq :
          isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
              ((#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ)) =
            isddWeight (G.maxDegree : ℝ) ((G.maxDegree : ℝ) - 1) *
              ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) / 2 - (equalDegEdgeCount G : ℝ)) := by
        linarith
      have hsub_eq := mul_left_cancel₀ hwt_pos.ne' hmul_eq
      have hm_real : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) / 2 := by
        linarith
      have hm_nat : 2 * #G.edgeFinset = Fintype.card V * G.maxDegree := by
        exact_mod_cast (by linarith : (2 : ℝ) * (#G.edgeFinset : ℝ) =
          (Fintype.card V : ℝ) * (G.maxDegree : ℝ))
      have hsum_eq : ∑ v : V, G.degree v = ∑ _v : V, G.maxDegree := by
        rw [G.sum_degrees_eq_twice_card_edges, hm_nat]
        simp [smul_eq_mul]
      rw [Finset.sum_eq_sum_iff_of_le fun v _ ↦ G.degree_le_maxDegree v] at hsum_eq
      exact ⟨G.maxDegree, fun v ↦ hsum_eq v (Finset.mem_univ v)⟩
  · intro hreg
    have : Nonempty V := hc.nonempty
    have hd := hreg.isRegularOfDegree_minDegree
    have hmax_eq : G.minDegree = G.maxDegree := (G.isRegular_iff_minDegree_eq_maxDegree).mp hreg
    have hm_nat : 2 * #G.edgeFinset = Fintype.card V * G.maxDegree := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      have hsum : ∑ v : V, G.degree v = ∑ _v : V, G.maxDegree :=
        Finset.sum_congr rfl fun v _ ↦ (hd v).trans hmax_eq
      rw [hsum]
      simp [smul_eq_mul]
    have hm_real : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) / 2 := by
      have hcast : (2 : ℝ) * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
        exact_mod_cast hm_nat
      linarith
    rw [hreg.inverseSymmetricDivisionDegIndex_eq, IsRegular.equalDegEdgeCount_eq hreg, ← hm_real]
    ring

end EqualDegUpperBound

/-! ### 6. Concrete Equality, Strictness, and Discrepancy Witnesses -/

section Witnesses

/-- Equality in the `(Δ, δ, m, ℓ)` lower bound holds on `gammaOneWitness`. -/
theorem inverseSymmetricDivisionDegIndex_gammaOneWitness_eq_maxMin_bound :
    isddWeight (gammaOneWitness.maxDegree : ℝ) (gammaOneWitness.minDegree : ℝ) *
          (maxMinEdgeCount gammaOneWitness : ℝ) +
        isddWeight ((gammaOneWitness.maxDegree : ℝ) - 1) (gammaOneWitness.minDegree : ℝ) *
          ((#gammaOneWitness.edgeFinset : ℝ) - (maxMinEdgeCount gammaOneWitness : ℝ)) =
      gammaOneWitness.inverseSymmetricDivisionDegIndex := by
  have hconn := isInGammaOne_gammaOneWitness.1
  have hne : gammaOneWitness.edgeFinset.Nonempty := by decide
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff hconn hne).mpr
    (Or.inr (Or.inr (Or.inl isInGammaOne_gammaOneWitness)))

/-- Equality in the `(Δ, m, k)` upper bound holds on `pathGraph 4` (`P_4 ∈ Γ₂`). -/
theorem inverseSymmetricDivisionDegIndex_pathGraph_four_eq_equalDeg_bound :
    (pathGraph 4).inverseSymmetricDivisionDegIndex =
      (equalDegEdgeCount (pathGraph 4) : ℝ) / 2 +
        isddWeight ((pathGraph 4).maxDegree : ℝ) (((pathGraph 4).maxDegree : ℝ) - 1) *
          ((#(pathGraph 4).edgeFinset : ℝ) - (equalDegEdgeCount (pathGraph 4) : ℝ)) :=
  (Connected.inverseSymmetricDivisionDegIndex_eq_equalDeg_bound_iff
    (connected_pathGraph_add_one 3)).mpr (Or.inr (Or.inr isInGammaTwo_pathGraph_four))

/-- Equality in the `(Δ, m, k)` upper bound holds on `pathGraph 3` (`P_3` is `(2, 1)`-semiregular
bipartite). -/
theorem inverseSymmetricDivisionDegIndex_pathGraph_three_eq_equalDeg_bound :
    (pathGraph 3).inverseSymmetricDivisionDegIndex =
      (equalDegEdgeCount (pathGraph 3) : ℝ) / 2 +
        isddWeight ((pathGraph 3).maxDegree : ℝ) (((pathGraph 3).maxDegree : ℝ) - 1) *
          ((#(pathGraph 3).edgeFinset : ℝ) - (equalDegEdgeCount (pathGraph 3) : ℝ)) := by
  have hmax : (pathGraph 3).maxDegree = 2 := by decide
  have hsr : (pathGraph 3).IsSemiregularBipartite (pathGraph 3).maxDegree
      ((pathGraph 3).maxDegree - 1) := by
    rw [hmax]
    exact isSemiregularBipartite_pathGraph_three
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_equalDeg_bound_iff
    (connected_pathGraph_add_one 2)).mpr (Or.inr (Or.inl hsr))

/-- Equality in the `(Δ, n, k)` upper bound holds on `⊤ : SimpleGraph (Fin 3)` (`K_3` is
regular). -/
theorem inverseSymmetricDivisionDegIndex_top_fin_three_eq_order_maxDegree_bound :
    (⊤ : SimpleGraph (Fin 3)).inverseSymmetricDivisionDegIndex =
      (equalDegEdgeCount (⊤ : SimpleGraph (Fin 3)) : ℝ) / 2 +
        isddWeight ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ)
            (((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) - 1) *
          ((Fintype.card (Fin 3) : ℝ) * ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) / 2 -
            (equalDegEdgeCount (⊤ : SimpleGraph (Fin 3)) : ℝ)) :=
  (Connected.inverseSymmetricDivisionDegIndex_eq_order_maxDegree_bound_iff
    (connected_top (V := Fin 3))).mpr isRegular_top

/-- Strict inequality holds in the `(Δ, n, k)` upper bound on `pathGraph 3` (`4 / 5 < 6 / 5`). -/
theorem inverseSymmetricDivisionDegIndex_pathGraph_three_lt_order_maxDegree_bound :
    (pathGraph 3).inverseSymmetricDivisionDegIndex <
      (equalDegEdgeCount (pathGraph 3) : ℝ) / 2 +
        isddWeight ((pathGraph 3).maxDegree : ℝ) (((pathGraph 3).maxDegree : ℝ) - 1) *
          ((Fintype.card (Fin 3) : ℝ) * ((pathGraph 3).maxDegree : ℝ) / 2 -
            (equalDegEdgeCount (pathGraph 3) : ℝ)) := by
  refine lt_of_le_of_ne (inverseSymmetricDivisionDegIndex_le_order_maxDegree_bound (pathGraph 3)) ?_
  intro heq
  have hreg :=
    (Connected.inverseSymmetricDivisionDegIndex_eq_order_maxDegree_bound_iff
      (connected_pathGraph_add_one 2)).mp heq
  exact not_isRegular_pathGraph_three hreg

/-- Counterexample on `pathGraph 4` refuting the literal unguarded equality characterization of
the second-minimum edge-weight bound when `Δ = δ + 1`: the central edge `(1, 2)` has degrees
`(2, 2) ≠ (2, 1)` and attains equality `1 / 2 = 1 / 2` despite `(2, 2) ≠ (1, 1)`. -/
theorem not_isddWeight_secondMin_eq_iff_literal_pathGraph_four :
    (pathGraph 4).Adj 1 2 ∧
      (pathGraph 4).degree 2 ≤ (pathGraph 4).degree 1 ∧
      ((pathGraph 4).degree 1, (pathGraph 4).degree 2) ≠
        ((pathGraph 4).maxDegree, (pathGraph 4).minDegree) ∧
      0 < (((pathGraph 4).maxDegree : ℝ) - 1) ^ 2 + ((pathGraph 4).minDegree : ℝ) ^ 2 ∧
      isddWeight (((pathGraph 4).maxDegree : ℝ) - 1) ((pathGraph 4).minDegree : ℝ) =
        isddWeight ((pathGraph 4).degree 1 : ℝ) ((pathGraph 4).degree 2 : ℝ) ∧
      ¬ ((pathGraph 4).degree 1 = (pathGraph 4).maxDegree - 1 ∧
        (pathGraph 4).degree 2 = (pathGraph 4).minDegree) := by
  have hadj : (pathGraph 4).Adj 1 2 := by decide
  have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 4).degree 2 = 2 := by decide
  have hmax : (pathGraph 4).maxDegree = 2 := by decide
  have hmin : (pathGraph 4).minDegree = 1 := by decide
  refine ⟨hadj, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hdeg1, hdeg2, hmax, hmin]; decide
  · rw [hmax, hmin]; norm_num
  · rw [hdeg1, hdeg2, hmax, hmin]; norm_num [isddWeight_def]
  · rw [hdeg1, hdeg2, hmax, hmin]; omega

/-- Counterexample on `pathGraph 4` refuting the literal three-class equality characterization of
the `(Δ, δ, m, ℓ)` lower bound when `Δ = δ + 1`: `pathGraph 4` is connected, attains equality,
and is neither regular, `(Δ, δ)`-semiregular bipartite, nor in $\Gamma_1$. -/
theorem not_maxMin_bound_eq_iff_literal_pathGraph_four :
    (pathGraph 4).Connected ∧
      (pathGraph 4).edgeFinset.Nonempty ∧
      isddWeight ((pathGraph 4).maxDegree : ℝ) ((pathGraph 4).minDegree : ℝ) *
            (maxMinEdgeCount (pathGraph 4) : ℝ) +
          isddWeight (((pathGraph 4).maxDegree : ℝ) - 1) ((pathGraph 4).minDegree : ℝ) *
            ((#(pathGraph 4).edgeFinset : ℝ) - (maxMinEdgeCount (pathGraph 4) : ℝ)) =
        (pathGraph 4).inverseSymmetricDivisionDegIndex ∧
      ¬ ((pathGraph 4).IsRegular ∨
        (pathGraph 4).IsSemiregularBipartite
          (pathGraph 4).maxDegree (pathGraph 4).minDegree ∨
        IsInGammaOne (pathGraph 4)) := by
  have hc : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hne : (pathGraph 4).edgeFinset.Nonempty := by decide
  have hstep : (pathGraph 4).maxDegree = (pathGraph 4).minDegree + 1 := by decide
  refine ⟨hc, hne,
    (Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff hc hne).mpr
      (Or.inr (Or.inr (Or.inr hstep))),
    ?_⟩
  rintro (hreg | hsr | hg1)
  · have hdeg0 : (pathGraph 4).degree 0 = 1 := by decide
    have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
    rcases hreg with ⟨d, hd⟩
    have e0 := hd 0
    have e1 := hd 1
    omega
  · have hadj : (pathGraph 4).Adj 1 2 := by decide
    have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
    have hdeg2 : (pathGraph 4).degree 2 = 2 := by decide
    have hmax : (pathGraph 4).maxDegree = 2 := by decide
    have hmin : (pathGraph 4).minDegree = 1 := by decide
    rcases hsr.edge_degree_pair hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have hex : edgeDegPair (pathGraph 4) s(1, 2) = (2, 2) := by decide
    have hmem : s(1, 2) ∈ (pathGraph 4).edgeFinset := by decide
    have hmax : (pathGraph 4).maxDegree = 2 := by decide
    have hmin : (pathGraph 4).minDegree = 1 := by decide
    rcases hg1.2.2.2 s(1, 2) hmem with h | h <;> rw [hex, hmax, hmin] at h <;> simp at h

end Witnesses

end Papers.arxiv_2408_05424
