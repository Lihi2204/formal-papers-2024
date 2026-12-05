module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "The extremal generalised
   Randić index for a given degree range", arXiv:2402.01346 (v2),
   https://arxiv.org/abs/2402.01346v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Randic

/-!
# Extremal Degree-Based Topological Indices for a Given Degree Range (`arxiv-2402.01346`)

Formalization of Haslegrave's general degree-range bound for symmetric degree-based topological
indices and its application to the O–Shi bounds on the classical Randić index:

1. **Reciprocal-degree dart-sum identity**: for any finite simple graph `G` without isolated
   vertices (`∀ v, 1 ≤ G.degree v`), summing `d(u)⁻¹ + d(v)⁻¹` over all edges equals `|V|`.
2. **Haslegrave's degree-range theorem**: for `1 ≤ δ` and `(a, b)` (with `1 ≤ a`, `1 ≤ b`)
   minimizing `x * y * f x y / (x + y)` over `δ ≤ x ≤ y ≤ Δ`, every finite simple graph `G` with
   `δ ≤ G.minDegree` and `G.maxDegree ≤ Δ` satisfies
   `a * b * f a b / (a + b) * |V| ≤ G.edgeDegreeSum f hf`, with equality if `G` is
   `(a, b)`-biregular, exact edgewise-equality characterization, and `(a, b)`-biregularity
   necessity whenever `(a, b)` is the unique minimizer; together with the existential minimizer
   statement `exists_haslegrave_degreeRange_bound` for `1 ≤ δ ≤ Δ` (producing `δ ≤ a ≤ b ≤ Δ`) and
   the dual upper bound obtained by applying the lower bound to `-f`.
3. **O–Shi bounds for the classical Randić index**: for `1 ≤ δ ≤ Δ`, `δ ≤ G.minDegree`, and
   `G.maxDegree ≤ Δ`,
   `√(δ * Δ) / (δ + Δ) * |V| ≤ G.randicIndex ≤ (1 / 2) * |V|`,
   with equality at the lower bound iff `G` is `(δ, Δ)`-biregular and equality at the upper
   bound iff `G` is component-regular (equivalently, every connected component graph
   `c.toSimpleGraph` is regular).
4. **Intended-domain non-vacuity and sharpness witnesses**: concrete realizations on
   `completeBipartiteGraph (Fin 2) (Fin 3)` (`δ = 2, Δ = 3`, achieving the lower bound),
   `(⊤ : SimpleGraph (Fin 3))` (`δ = Δ = 2`, achieving both bounds simultaneously), and
   `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))` (`δ = 1, Δ = 2`, achieving the
   upper bound `5 / 2` strictly above the lower bound `5 * √2 / 3`).

## Main declarations

- `Papers.arxiv_2402_01346.edgeWeightSum_inv_degree_add_inv_degree_eq_card`
- `Papers.arxiv_2402_01346.edgeDegreeSum_ge_of_minDegree_le_maxDegree`
- `Papers.arxiv_2402_01346.edgeDegreeSum_eq_of_isBiregularOfDegrees`
- `Papers.arxiv_2402_01346.edgeDegreeSum_eq_iff_adj_kernel_eq`
- `Papers.arxiv_2402_01346.isBiregularOfDegrees_of_edgeDegreeSum_eq`
- `Papers.arxiv_2402_01346.edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique`
- `Papers.arxiv_2402_01346.edgeDegreeSum_le_of_minDegree_le_maxDegree`
- `Papers.arxiv_2402_01346.edgeDegreeSum_le_eq_iff_adj_kernel_eq`
- `Papers.arxiv_2402_01346.isBiregularOfDegrees_of_edgeDegreeSum_eq_upper`
- `Papers.arxiv_2402_01346.edgeDegreeSum_le_eq_iff_isBiregularOfDegrees_of_unique`
- `Papers.arxiv_2402_01346.haslegrave_degreeRange_bound`
- `Papers.arxiv_2402_01346.exists_haslegrave_degreeRange_bound`
- `Papers.arxiv_2402_01346.randicIndex_lower_of_minDegree_le_maxDegree`
- `Papers.arxiv_2402_01346.randicIndex_eq_lower_iff_isBiregularOfDegrees`
- `Papers.arxiv_2402_01346.randicIndex_le_half_card_of_one_le_minDegree`
- `Papers.arxiv_2402_01346.randicIndex_eq_half_card_iff_isComponentRegular`
- `Papers.arxiv_2402_01346.randicIndex_eq_half_card_iff_forall_toSimpleGraph_isRegular`
- `Papers.arxiv_2402_01346.o_shi_randic_bounds`
- `Papers.arxiv_2402_01346.minDegree_completeBipartiteGraph_two_three`
- `Papers.arxiv_2402_01346.maxDegree_completeBipartiteGraph_two_three`
- `Papers.arxiv_2402_01346.randicIndex_completeBipartiteGraph_two_three_witness`
- `Papers.arxiv_2402_01346.randicIndex_top_fin_three_witness`
- `Papers.arxiv_2402_01346.minDegree_top_fin_two_sum_top_fin_three`
- `Papers.arxiv_2402_01346.maxDegree_top_fin_two_sum_top_fin_three`
- `Papers.arxiv_2402_01346.not_isBiregularOfDegrees_top_fin_two_sum_top_fin_three`
- `Papers.arxiv_2402_01346.randicIndex_top_fin_two_sum_top_fin_three_witness`

## Source correspondence

Corresponds to `randic-short-v2.tex` (`arXiv:2402.01346v2`,
Section 2, lines 31–52):
- Proof of Theorem 1 (dart-sum weighting identity):
  `Papers.arxiv_2402_01346.edgeWeightSum_inv_degree_add_inv_degree_eq_card`.
- Theorem 1 (Section 2, lines 36–45):
  `Papers.arxiv_2402_01346.edgeDegreeSum_ge_of_minDegree_le_maxDegree`,
  `Papers.arxiv_2402_01346.edgeDegreeSum_eq_of_isBiregularOfDegrees`,
  `Papers.arxiv_2402_01346.edgeDegreeSum_eq_iff_adj_kernel_eq`,
  `Papers.arxiv_2402_01346.isBiregularOfDegrees_of_edgeDegreeSum_eq`,
  `Papers.arxiv_2402_01346.edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique`,
  `Papers.arxiv_2402_01346.edgeDegreeSum_le_of_minDegree_le_maxDegree`,
  `Papers.arxiv_2402_01346.edgeDegreeSum_le_eq_iff_adj_kernel_eq`,
  `Papers.arxiv_2402_01346.isBiregularOfDegrees_of_edgeDegreeSum_eq_upper`,
  `Papers.arxiv_2402_01346.edgeDegreeSum_le_eq_iff_isBiregularOfDegrees_of_unique`,
  `Papers.arxiv_2402_01346.haslegrave_degreeRange_bound`, and
  `Papers.arxiv_2402_01346.exists_haslegrave_degreeRange_bound`.
- Corollary 2 (O and Shi): `Papers.arxiv_2402_01346.randicIndex_lower_of_minDegree_le_maxDegree`,
  `Papers.arxiv_2402_01346.randicIndex_eq_lower_iff_isBiregularOfDegrees`,
  `Papers.arxiv_2402_01346.randicIndex_le_half_card_of_one_le_minDegree`,
  `Papers.arxiv_2402_01346.randicIndex_eq_half_card_iff_isComponentRegular`,
  `Papers.arxiv_2402_01346.randicIndex_eq_half_card_iff_forall_toSimpleGraph_isRegular`, and
  `Papers.arxiv_2402_01346.o_shi_randic_bounds`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2402_01346

open SimpleGraph

/-! ### 1. Reciprocal-Degree Dart-Sum Identity -/

section DartSum

variable {V : Type*} [Fintype V]

/-- For a finite simple graph without isolated vertices (`∀ v, 1 ≤ G.degree v`), summing
`d(u)⁻¹ + d(v)⁻¹` over all edges equals the vertex cardinality `|V|`. -/
theorem edgeWeightSum_inv_degree_add_inv_degree_eq_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    G.edgeWeightSum (fun u v ↦ (G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹)
      (fun _ _ ↦ add_comm _ _) = (Fintype.card V : ℝ) := by
  rw [G.edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ (G.degree u : ℝ)⁻¹)]
  have hterm : ∀ u : V, (G.degree u : ℝ) * (G.degree u : ℝ)⁻¹ = 1 := fun u ↦ by
    have hdu : (G.degree u : ℝ) ≠ 0 := by
      exact_mod_cast (show G.degree u ≠ 0 by have := hdeg u; omega)
    exact mul_inv_cancel₀ hdu
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

end DartSum

/-! ### 2. Haslegrave's Degree-Range Theorem -/

section DegreeRangeTheorem

variable {V : Type*} [Fintype V]

private lemma one_le_degree_of_range (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδ : δ ≤ G.minDegree) (v : V) : 1 ≤ G.degree v :=
  hδ1.trans (hδ.trans (G.minDegree_le_degree v))

private lemma degree_bounds_of_range (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) (v : V) :
    δ ≤ G.degree v ∧ G.degree v ≤ Δ :=
  ⟨hδ.trans (G.minDegree_le_degree v), (G.degree_le_maxDegree v).trans hΔ⟩

private lemma kernel_mul_inv_add_inv {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (r : ℝ) :
    (((x * y : ℕ) : ℝ) * r / ((x + y : ℕ) : ℝ)) * ((x : ℝ)⁻¹ + (y : ℝ)⁻¹) = r := by
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have hxy0 : (x : ℝ) + (y : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hx0, hy0, hxy0]
  ring

private lemma const_mul_inv_add_inv_le_iff {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (c r : ℝ) :
    c * ((x : ℝ)⁻¹ + (y : ℝ)⁻¹) ≤ r ↔
      c ≤ ((x * y : ℕ) : ℝ) * r / ((x + y : ℕ) : ℝ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hsum_pos : (0 : ℝ) < ((x + y : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hx y
  have hxy_pos : (0 : ℝ) < ((x * y : ℕ) : ℝ) := by positivity
  have hinv_eq : (x : ℝ)⁻¹ + (y : ℝ)⁻¹ = ((x + y : ℕ) : ℝ) / ((x * y : ℕ) : ℝ) := by
    push_cast
    field_simp [hx_pos.ne', hy_pos.ne']
    ring
  rw [hinv_eq, ← mul_div_assoc]
  constructor
  · intro h
    rw [div_le_iff₀ hxy_pos] at h
    rw [le_div_iff₀ hsum_pos]
    linarith
  · intro h
    rw [le_div_iff₀ hsum_pos] at h
    rw [div_le_iff₀ hxy_pos]
    linarith

private lemma const_mul_inv_add_inv_eq_iff {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (c r : ℝ) :
    c * ((x : ℝ)⁻¹ + (y : ℝ)⁻¹) = r ↔
      ((x * y : ℕ) : ℝ) * r / ((x + y : ℕ) : ℝ) = c := by
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have hsum0 : ((x + y : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show x + y ≠ 0 by omega)
  have hprod0 : ((x * y : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show x * y ≠ 0 by positivity)
  have hinv : (x : ℝ)⁻¹ + (y : ℝ)⁻¹ = ((x + y : ℕ) : ℝ) / ((x * y : ℕ) : ℝ) := by
    push_cast
    field_simp [hx0, hy0]
    ring
  rw [hinv]
  constructor
  · intro heq
    rw [← heq]
    field_simp [hsum0, hprod0]
  · intro heq
    rw [← heq]
    field_simp [hsum0, hprod0]

private lemma edge_kernel_ge_const_of_min (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmin : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
        ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ))
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) (u v : V) :
    ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) *
        ((G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹) ≤
      f (G.degree u) (G.degree v) := by
  have hdeg : ∀ w : V, 1 ≤ G.degree w := one_le_degree_of_range G hδ1 hδ
  obtain ⟨hu_lo, hu_hi⟩ := degree_bounds_of_range G hδ hΔ u
  obtain ⟨hv_lo, hv_hi⟩ := degree_bounds_of_range G hδ hΔ v
  rw [const_mul_inv_add_inv_le_iff (hdeg u) (hdeg v)]
  rcases le_total (G.degree u) (G.degree v) with huv | hvu
  · exact hmin (G.degree u) (G.degree v) hu_lo huv hv_hi
  · have hswap := hmin (G.degree v) (G.degree u) hv_lo hvu hu_hi
    simpa only [mul_comm (G.degree v) (G.degree u), add_comm (G.degree v) (G.degree u),
      hf (G.degree v) (G.degree u)] using hswap

private lemma edgeWeightSum_eq_iff_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {w₁ w₂ : V → V → ℝ} (hw₁ : ∀ u v, w₁ u v = w₁ v u) (hw₂ : ∀ u v, w₂ u v = w₂ v u)
    (hle : ∀ u v, G.Adj u v → w₁ u v ≤ w₂ u v) :
    G.edgeWeightSum w₂ hw₂ = G.edgeWeightSum w₁ hw₁ ↔
      ∀ ⦃u v : V⦄, G.Adj u v → w₁ u v = w₂ u v := by
  rw [edgeWeightSum_def, edgeWeightSum_def, eq_comm]
  rw [Finset.sum_eq_sum_iff_of_le (fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he))]
  constructor
  · intro h u v huv
    exact h s(u, v) (G.mem_edgeFinset.mpr huv)
  · intro h e he
    induction e using Sym2.ind with | _ u v => exact h (G.mem_edgeFinset.mp he)

private lemma edgeDegreeSum_neg (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    G.edgeDegreeSum (fun x y ↦ -f x y) (fun x y ↦ by rw [hf]) = -G.edgeDegreeSum f hf := by
  have h1 : G.edgeDegreeSum (fun x y ↦ -f x y) (fun x y ↦ by rw [hf]) =
      G.edgeDegreeSum (fun x y ↦ (-1 : ℝ) * f x y) (fun x y ↦ by rw [hf]) :=
    G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring
  rw [h1, G.edgeDegreeSum_mul_left (-1) hf]
  ring

/-- Haslegrave's degree-range lower bound: if `1 ≤ δ` and `(a, b)` minimizes
`x * y * f x y / (x + y)` over `δ ≤ x ≤ y ≤ Δ`, then every finite simple graph `G` with
`δ ≤ G.minDegree` and `G.maxDegree ≤ Δ` satisfies
`(a * b * f a b / (a + b)) * |V| ≤ G.edgeDegreeSum f hf`. -/
theorem edgeDegreeSum_ge_of_minDegree_le_maxDegree
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmin : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
        ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ))
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤
      G.edgeDegreeSum f hf := by
  have hdeg : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_range G hδ1 hδ
  let c : ℝ := ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ)
  have hdart := edgeWeightSum_inv_degree_add_inv_degree_eq_card G hdeg
  have hle : G.edgeWeightSum (fun u v ↦ c * ((G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹))
      (fun u v ↦ by rw [add_comm (G.degree u : ℝ)⁻¹]) ≤ G.edgeDegreeSum f hf := by
    rw [edgeDegreeSum_def]
    exact G.edgeWeightSum_le_edgeWeightSum _ _ fun u v _ ↦
      edge_kernel_ge_const_of_min G hδ1 f hf hmin hδ hΔ u v
  rw [G.edgeWeightSum_mul_left c (fun _ _ ↦ add_comm _ _), hdart] at hle
  exact hle

/-- Exact formula for `G.edgeDegreeSum f hf` on an `(a, b)`-biregular finite simple graph with
`1 ≤ a` and `1 ≤ b`. -/
theorem edgeDegreeSum_eq_of_isBiregularOfDegrees
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbi : G.IsBiregularOfDegrees a b)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    G.edgeDegreeSum f hf =
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  have hdeg : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    rcases hbi.1 v with hv | hv <;> omega
  let c : ℝ := ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ)
  have hdart := edgeWeightSum_inv_degree_add_inv_degree_eq_card G hdeg
  have hcongr :
      G.edgeDegreeSum f hf =
        G.edgeWeightSum (fun u v ↦ c * ((G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹))
          (fun u v ↦ by rw [add_comm (G.degree u : ℝ)⁻¹]) := by
    rw [edgeDegreeSum_def]
    refine G.edgeWeightSum_congr _ _ fun u v huv ↦ ?_
    rcases hbi.2 huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
      exact (kernel_mul_inv_add_inv ha hb (f a b)).symm
    · rw [hu, hv, hf b a]
      have hcomm : (b : ℝ)⁻¹ + (a : ℝ)⁻¹ = (a : ℝ)⁻¹ + (b : ℝ)⁻¹ := add_comm _ _
      rw [hcomm]
      exact (kernel_mul_inv_add_inv ha hb (f a b)).symm
  rw [hcongr, G.edgeWeightSum_mul_left c (fun _ _ ↦ add_comm _ _), hdart]

/-- Edgewise-equality characterization for Haslegrave's degree-range lower bound: equality holds
if and only if every edge `{u, v}` achieves the minimum kernel value
`d(u) * d(v) * f (d(u)) (d(v)) / (d(u) + d(v)) = a * b * f a b / (a + b)`. -/
theorem edgeDegreeSum_eq_iff_adj_kernel_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmin : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
        ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ))
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    G.edgeDegreeSum f hf =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ((G.degree u * G.degree v : ℕ) : ℝ) * f (G.degree u) (G.degree v) /
            ((G.degree u + G.degree v : ℕ) : ℝ) =
          ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) := by
  have hdeg : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_range G hδ1 hδ
  let c : ℝ := ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ)
  have hdart := edgeWeightSum_inv_degree_add_inv_degree_eq_card G hdeg
  have hcard :
      c * (Fintype.card V : ℝ) =
        G.edgeWeightSum (fun u v ↦ c * ((G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹))
          (fun u v ↦ by rw [add_comm (G.degree u : ℝ)⁻¹]) := by
    rw [G.edgeWeightSum_mul_left c (fun _ _ ↦ add_comm _ _), hdart]
  rw [hcard, edgeDegreeSum_def]
  rw [edgeWeightSum_eq_iff_of_le G _ _ fun u v _ ↦
    edge_kernel_ge_const_of_min G hδ1 f hf hmin hδ hΔ u v]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · exact (const_mul_inv_add_inv_eq_iff (hdeg u) (hdeg v) c
      (f (G.degree u) (G.degree v))).mp (h huv)
  · exact (const_mul_inv_add_inv_eq_iff (hdeg u) (hdeg v) c
      (f (G.degree u) (G.degree v))).mpr (h huv)

private lemma isBiregularOfDegrees_of_adj_kernel_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) (c : ℝ)
    (huniq : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) = c → x = a ∧ y = b)
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v →
      ((G.degree u * G.degree v : ℕ) : ℝ) * f (G.degree u) (G.degree v) /
          ((G.degree u + G.degree v : ℕ) : ℝ) = c) :
    G.IsBiregularOfDegrees a b := by
  have hedge : ∀ ⦃u v : V⦄, G.Adj u v →
      (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a) := by
    intro u v huv
    obtain ⟨hu_lo, hu_hi⟩ := degree_bounds_of_range G hδ hΔ u
    obtain ⟨hv_lo, hv_hi⟩ := degree_bounds_of_range G hδ hΔ v
    rcases le_total (G.degree u) (G.degree v) with hle | hle
    · exact Or.inl (huniq (G.degree u) (G.degree v) hu_lo hle hv_hi (hadj huv))
    · have hswap := hadj huv
      rw [mul_comm (G.degree u) (G.degree v), add_comm (G.degree u) (G.degree v), hf] at hswap
      obtain ⟨hv, hu⟩ := huniq (G.degree v) (G.degree u) hv_lo hle hu_hi hswap
      exact Or.inr ⟨hu, hv⟩
  refine ⟨fun u ↦ ?_, hedge⟩
  have hpos : 0 < G.degree u := by have := one_le_degree_of_range G hδ1 hδ u; omega
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp hpos
  rcases hedge huv with ⟨hu, _⟩ | ⟨hu, _⟩
  · exact Or.inl hu
  · exact Or.inr hu

/-- Uniqueness necessity for Haslegrave's degree-range lower bound: if `(a, b)` is the unique
minimizer of `x * y * f x y / (x + y)` on `δ ≤ x ≤ y ≤ Δ`, then equality forces `G` to be
`(a, b)`-biregular. -/
theorem isBiregularOfDegrees_of_edgeDegreeSum_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmin : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
        ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ))
    (huniq : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) → x = a ∧ y = b)
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ)
    (heq : G.edgeDegreeSum f hf =
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ)) :
    G.IsBiregularOfDegrees a b :=
  isBiregularOfDegrees_of_adj_kernel_eq G hδ1 f hf _ huniq hδ hΔ
    ((edgeDegreeSum_eq_iff_adj_kernel_eq G hδ1 f hf hmin hδ hΔ).mp heq)

/-- Combined equality characterization for Haslegrave's degree-range lower bound when `(a, b)`
with `1 ≤ a`, `1 ≤ b` is the unique minimizer on `δ ≤ x ≤ y ≤ Δ`. -/
theorem edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmin : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
        ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ))
    (huniq : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) → x = a ∧ y = b)
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    G.edgeDegreeSum f hf =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) ↔
      G.IsBiregularOfDegrees a b :=
  ⟨isBiregularOfDegrees_of_edgeDegreeSum_eq G hδ1 f hf hmin huniq hδ hΔ,
    fun hbi ↦ edgeDegreeSum_eq_of_isBiregularOfDegrees G ha hb hbi f hf⟩

/-- Dual upper bound for Haslegrave's degree-range theorem: if `1 ≤ δ` and `(a, b)` maximizes
`x * y * f x y / (x + y)` over `δ ≤ x ≤ y ≤ Δ`, then
`G.edgeDegreeSum f hf ≤ (a * b * f a b / (a + b)) * |V|`. -/
theorem edgeDegreeSum_le_of_minDegree_le_maxDegree
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmax : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) ≤
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ))
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    G.edgeDegreeSum f hf ≤
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  have hneg := edgeDegreeSum_ge_of_minDegree_le_maxDegree G hδ1
    (fun x y ↦ -f x y) (fun x y ↦ by rw [hf])
    (fun x y hx hxy hy ↦ by
      have h := hmax x y hx hxy hy
      have hl : ((a * b : ℕ) : ℝ) * (-f a b) / ((a + b : ℕ) : ℝ) =
          -(((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ)) := by ring
      have hr : ((x * y : ℕ) : ℝ) * (-f x y) / ((x + y : ℕ) : ℝ) =
          -(((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ)) := by ring
      rw [hl, hr]
      exact neg_le_neg h)
    hδ hΔ
  have hneg_sum := edgeDegreeSum_neg G f hf
  have hc : ((a * b : ℕ) : ℝ) * (-f a b) / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) =
      -(((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ)) := by ring
  rw [hneg_sum, hc] at hneg
  exact neg_le_neg_iff.mp hneg

/-- Edgewise-equality characterization for the dual upper bound of Haslegrave's degree-range
theorem. -/
theorem edgeDegreeSum_le_eq_iff_adj_kernel_eq
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmax : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) ≤
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ))
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    G.edgeDegreeSum f hf =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ((G.degree u * G.degree v : ℕ) : ℝ) * f (G.degree u) (G.degree v) /
            ((G.degree u + G.degree v : ℕ) : ℝ) =
          ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) := by
  have hiff := edgeDegreeSum_eq_iff_adj_kernel_eq G hδ1
    (fun x y ↦ -f x y) (fun x y ↦ by rw [hf])
    (fun x y hx hxy hy ↦ by
      have h := hmax x y hx hxy hy
      have hl : ((a * b : ℕ) : ℝ) * (-f a b) / ((a + b : ℕ) : ℝ) =
          -(((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ)) := by ring
      have hr : ((x * y : ℕ) : ℝ) * (-f x y) / ((x + y : ℕ) : ℝ) =
          -(((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ)) := by ring
      rw [hl, hr]
      exact neg_le_neg h)
    hδ hΔ
  have hneg_sum := edgeDegreeSum_neg G f hf
  have hc : ((a * b : ℕ) : ℝ) * (-f a b) / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) =
      -(((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ)) := by ring
  rw [hneg_sum, hc, neg_inj] at hiff
  refine hiff.trans ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have h1 := h huv
    have hl : ((G.degree u * G.degree v : ℕ) : ℝ) * (-f (G.degree u) (G.degree v)) /
        ((G.degree u + G.degree v : ℕ) : ℝ) =
        -(((G.degree u * G.degree v : ℕ) : ℝ) * f (G.degree u) (G.degree v) /
          ((G.degree u + G.degree v : ℕ) : ℝ)) := by ring
    have hr : ((a * b : ℕ) : ℝ) * (-f a b) / ((a + b : ℕ) : ℝ) =
        -(((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ)) := by ring
    rw [hl, hr, neg_inj] at h1
    exact h1
  · have h1 := h huv
    have hl : ((G.degree u * G.degree v : ℕ) : ℝ) * (-f (G.degree u) (G.degree v)) /
        ((G.degree u + G.degree v : ℕ) : ℝ) =
        -(((G.degree u * G.degree v : ℕ) : ℝ) * f (G.degree u) (G.degree v) /
          ((G.degree u + G.degree v : ℕ) : ℝ)) := by ring
    have hr : ((a * b : ℕ) : ℝ) * (-f a b) / ((a + b : ℕ) : ℝ) =
        -(((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ)) := by ring
    rw [hl, hr, neg_inj]
    exact h1

/-- Uniqueness necessity for the dual upper bound of Haslegrave's degree-range theorem: if
`(a, b)` is the unique maximizer of `x * y * f x y / (x + y)` on `δ ≤ x ≤ y ≤ Δ`, then equality
forces `G` to be `(a, b)`-biregular. -/
theorem isBiregularOfDegrees_of_edgeDegreeSum_eq_upper
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmax : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) ≤
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ))
    (huniq : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) → x = a ∧ y = b)
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ)
    (heq : G.edgeDegreeSum f hf =
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ)) :
    G.IsBiregularOfDegrees a b :=
  isBiregularOfDegrees_of_adj_kernel_eq G hδ1 f hf _ huniq hδ hΔ
    ((edgeDegreeSum_le_eq_iff_adj_kernel_eq G hδ1 f hf hmax hδ hΔ).mp heq)

/-- Combined equality characterization for the dual upper bound of Haslegrave's degree-range
theorem when `(a, b)` with `1 ≤ a`, `1 ≤ b` is the unique maximizer on `δ ≤ x ≤ y ≤ Δ`. -/
theorem edgeDegreeSum_le_eq_iff_isBiregularOfDegrees_of_unique
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmax : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) ≤
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ))
    (huniq : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) → x = a ∧ y = b)
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    G.edgeDegreeSum f hf =
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) ↔
      G.IsBiregularOfDegrees a b :=
  ⟨isBiregularOfDegrees_of_edgeDegreeSum_eq_upper G hδ1 f hf hmax huniq hδ hΔ,
    fun hbi ↦ edgeDegreeSum_eq_of_isBiregularOfDegrees G ha hb hbi f hf⟩

/-- Unified degree-range bound for symmetric degree-based topological indices: inequality,
sufficiency of `(a, b)`-biregularity for equality, and necessity under uniqueness of `(a, b)`. -/
theorem haslegrave_degreeRange_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ a b : ℕ}
    (hδ1 : 1 ≤ δ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x)
    (hmin : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
        ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ))
    (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤
        G.edgeDegreeSum f hf ∧
      (G.IsBiregularOfDegrees a b →
        G.edgeDegreeSum f hf =
          ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ)) ∧
      ((∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
          ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) =
            ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) → x = a ∧ y = b) →
        G.edgeDegreeSum f hf =
          ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) →
          G.IsBiregularOfDegrees a b) :=
  ⟨edgeDegreeSum_ge_of_minDegree_le_maxDegree G hδ1 f hf hmin hδ hΔ,
    fun hbi ↦ edgeDegreeSum_eq_of_isBiregularOfDegrees G ha hb hbi f hf,
    fun huniq heq ↦ isBiregularOfDegrees_of_edgeDegreeSum_eq G hδ1 f hf hmin huniq hδ hΔ heq⟩

end DegreeRangeTheorem

section ExistentialDegreeRange

universe u

/-- Existential form of Haslegrave's degree-range theorem: for any `1 ≤ δ ≤ Δ` and any symmetric
weight `f`, there exists `(a, b)` with `δ ≤ a ≤ b ≤ Δ` minimizing `x * y * f x y / (x + y)` over
`δ ≤ x ≤ y ≤ Δ`, for which every finite simple graph `G` with `δ ≤ G.minDegree` and
`G.maxDegree ≤ Δ` satisfies the degree-range lower bound, `(a, b)`-biregular equality sufficiency,
and uniqueness necessity. -/
theorem exists_haslegrave_degreeRange_bound {δ Δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδΔ : δ ≤ Δ) (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∃ a b : ℕ, δ ≤ a ∧ a ≤ b ∧ b ≤ Δ ∧
      (∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
        ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
          ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        δ ≤ G.minDegree → G.maxDegree ≤ Δ →
          ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤
              G.edgeDegreeSum f hf ∧
            (G.IsBiregularOfDegrees a b →
              G.edgeDegreeSum f hf =
                ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ)) ∧
            ((∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
                ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) =
                  ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) → x = a ∧ y = b) →
              G.edgeDegreeSum f hf =
                ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) * (Fintype.card V : ℝ) →
                G.IsBiregularOfDegrees a b) := by
  classical
  let S : Finset (ℕ × ℕ) := (Finset.Icc δ Δ ×ˢ Finset.Icc δ Δ).filter (fun p ↦ p.1 ≤ p.2)
  have hmem : (δ, δ) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨le_rfl, hδΔ⟩, ⟨le_rfl, hδΔ⟩⟩, le_rfl⟩
  obtain ⟨⟨a, b⟩, hab_mem, hmin_p⟩ :=
    Finset.exists_min_image S (fun p ↦ ((p.1 * p.2 : ℕ) : ℝ) * f p.1 p.2 / ((p.1 + p.2 : ℕ) : ℝ))
      ⟨(δ, δ), hmem⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab_mem
  rcases hab_mem with ⟨⟨⟨hda, _⟩, ⟨_, hbΔ⟩⟩, hab⟩
  have hmin : ∀ x y, δ ≤ x → x ≤ y → y ≤ Δ →
      ((a * b : ℕ) : ℝ) * f a b / ((a + b : ℕ) : ℝ) ≤
        ((x * y : ℕ) : ℝ) * f x y / ((x + y : ℕ) : ℝ) := by
    intro x y hx hxy hy
    exact hmin_p (x, y) (by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hx, hxy.trans hy⟩, ⟨hx.trans hxy, hy⟩⟩, hxy⟩)
  exact ⟨a, b, hda, hab, hbΔ, hmin, fun G _ hδ hΔ ↦
    haslegrave_degreeRange_bound G hδ1 (hδ1.trans hda) (hδ1.trans (hda.trans hab)) f hf hmin hδ hΔ⟩

end ExistentialDegreeRange

/-! ### 3. O–Shi Bounds for the Classical Randić Index -/

section OShiRandic

variable {V : Type*} [Fintype V]

private lemma randicWeight_kernel_eq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ((x * y : ℕ) : ℝ) * randicWeight (x : ℝ) (y : ℝ) / ((x + y : ℕ) : ℝ) =
      Real.sqrt ((x * y : ℕ) : ℝ) / ((x + y : ℕ) : ℝ) := by
  have hxy_pos : (0 : ℝ) < ((x * y : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hx hy
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((x * y : ℕ) : ℝ) := Real.sqrt_pos.mpr hxy_pos
  rw [randicWeight_def, ← Nat.cast_mul x y]
  field_simp [hsqrt_pos.ne']
  rw [Real.sq_sqrt hxy_pos.le]

private lemma randic_lower_kernel_ineq {δ Δ x y : ℕ}
    (hδ1 : 1 ≤ δ) (hδx : δ ≤ x) (hxy : x ≤ y) (hyΔ : y ≤ Δ) :
    Real.sqrt ((δ * Δ : ℕ) : ℝ) / ((δ + Δ : ℕ) : ℝ) ≤
      Real.sqrt ((x * y : ℕ) : ℝ) / ((x + y : ℕ) : ℝ) := by
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (hδ1.trans (hδx.trans hxy))
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    exact_mod_cast (hδ1.trans (hδx.trans (hxy.trans hyΔ)))
  have hδ_le_x : (δ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hδx
  have hx_le_y : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  have hy_le_Δ : (y : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hyΔ
  have hδ_le_Δ : (δ : ℝ) ≤ (Δ : ℝ) := hδ_le_x.trans (hx_le_y.trans hy_le_Δ)
  have hfac1 : 0 ≤ (x : ℝ) * (Δ : ℝ) - (y : ℝ) * (δ : ℝ) := by
    have h1 : (y : ℝ) * (δ : ℝ) ≤ (Δ : ℝ) * (δ : ℝ) :=
      mul_le_mul_of_nonneg_right hy_le_Δ hδ_pos.le
    have h2 : (δ : ℝ) * (Δ : ℝ) ≤ (x : ℝ) * (Δ : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_x hΔ_pos.le
    linarith
  have hfac2 : 0 ≤ (y : ℝ) * (Δ : ℝ) - (x : ℝ) * (δ : ℝ) := by
    have h1 : (x : ℝ) * (δ : ℝ) ≤ (y : ℝ) * (δ : ℝ) :=
      mul_le_mul_of_nonneg_right hx_le_y hδ_pos.le
    have h2 : (y : ℝ) * (δ : ℝ) ≤ (y : ℝ) * (Δ : ℝ) :=
      mul_le_mul_of_nonneg_left hδ_le_Δ hy_pos.le
    linarith
  have hident :
      ((x : ℝ) * (Δ : ℝ) - (y : ℝ) * (δ : ℝ)) * ((y : ℝ) * (Δ : ℝ) - (x : ℝ) * (δ : ℝ)) =
        (x : ℝ) * (y : ℝ) * ((δ : ℝ) + (Δ : ℝ)) ^ 2 -
          (δ : ℝ) * (Δ : ℝ) * ((x : ℝ) + (y : ℝ)) ^ 2 := by ring
  have hsq :
      (δ : ℝ) * (Δ : ℝ) * ((x : ℝ) + (y : ℝ)) ^ 2 ≤
        (x : ℝ) * (y : ℝ) * ((δ : ℝ) + (Δ : ℝ)) ^ 2 := by
    have hnonneg :
        0 ≤ ((x : ℝ) * (Δ : ℝ) - (y : ℝ) * (δ : ℝ)) *
          ((y : ℝ) * (Δ : ℝ) - (x : ℝ) * (δ : ℝ)) := mul_nonneg hfac1 hfac2
    linarith
  have hsqrt_le :
      Real.sqrt ((δ * Δ : ℕ) : ℝ) * ((x + y : ℕ) : ℝ) ≤
        Real.sqrt ((x * y : ℕ) : ℝ) * ((δ + Δ : ℕ) : ℝ) := by
    have h1 :
        Real.sqrt ((δ * Δ : ℕ) : ℝ) * ((x + y : ℕ) : ℝ) =
          Real.sqrt (((δ * Δ : ℕ) : ℝ) * ((x + y : ℕ) : ℝ) ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have h2 :
        Real.sqrt ((x * y : ℕ) : ℝ) * ((δ + Δ : ℕ) : ℝ) =
          Real.sqrt (((x * y : ℕ) : ℝ) * ((δ + Δ : ℕ) : ℝ) ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [h1, h2]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    exact hsq
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.add_pos_left hδ1 Δ)
    (by exact_mod_cast Nat.add_pos_left (hδ1.trans hδx) y)]
  exact hsqrt_le

private lemma randic_lower_kernel_eq_iff {δ Δ x y : ℕ}
    (hδ1 : 1 ≤ δ) (hδx : δ ≤ x) (hxy : x ≤ y) (hyΔ : y ≤ Δ) :
    Real.sqrt ((x * y : ℕ) : ℝ) / ((x + y : ℕ) : ℝ) =
        Real.sqrt ((δ * Δ : ℕ) : ℝ) / ((δ + Δ : ℕ) : ℝ) ↔
      x = δ ∧ y = Δ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (hδ1.trans (hδx.trans hxy))
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    exact_mod_cast (hδ1.trans (hδx.trans (hxy.trans hyΔ)))
  have hdiv := (div_eq_div_iff (by exact_mod_cast (show x + y ≠ 0 by omega))
    (by exact_mod_cast (show δ + Δ ≠ 0 by omega))).mp heq
  have hsq_eq :
      (Real.sqrt ((x * y : ℕ) : ℝ) * ((δ + Δ : ℕ) : ℝ)) ^ 2 =
        (Real.sqrt ((δ * Δ : ℕ) : ℝ) * ((x + y : ℕ) : ℝ)) ^ 2 := by
    rw [hdiv]
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)] at hsq_eq
  push_cast at hsq_eq
  have hident :
      ((x : ℝ) * (Δ : ℝ) - (y : ℝ) * (δ : ℝ)) * ((y : ℝ) * (Δ : ℝ) - (x : ℝ) * (δ : ℝ)) =
        (x : ℝ) * (y : ℝ) * ((δ : ℝ) + (Δ : ℝ)) ^ 2 -
          (δ : ℝ) * (Δ : ℝ) * ((x : ℝ) + (y : ℝ)) ^ 2 := by ring
  have hprod_zero :
      ((x : ℝ) * (Δ : ℝ) - (y : ℝ) * (δ : ℝ)) *
        ((y : ℝ) * (Δ : ℝ) - (x : ℝ) * (δ : ℝ)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hprod_zero with h1 | h2
  · have hxy_eq : x * Δ = y * δ := by
      have hreal : ((x * Δ : ℕ) : ℝ) = ((y * δ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hreal
    have hle1 : y * δ ≤ Δ * δ := Nat.mul_le_mul_right δ hyΔ
    have hle2 : Δ * δ ≤ x * Δ := by rw [mul_comm Δ δ]; exact Nat.mul_le_mul_right Δ hδx
    have hyΔ_mul : y * δ = Δ * δ := le_antisymm hle1 (by omega)
    have hδx_mul : Δ * δ = x * Δ := le_antisymm hle2 (by omega)
    have hy_eq : y = Δ := Nat.eq_of_mul_eq_mul_right hδ1 hyΔ_mul
    have hx_eq : x = δ := by
      rw [mul_comm Δ δ] at hδx_mul
      exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < Δ) hδx_mul).symm
    exact ⟨hx_eq, hy_eq⟩
  · have hxy_eq : y * Δ = x * δ := by
      have hreal : ((y * Δ : ℕ) : ℝ) = ((x * δ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hreal
    have hle1 : x * δ ≤ y * δ := Nat.mul_le_mul_right δ hxy
    have hle2 : y * δ ≤ y * Δ := Nat.mul_le_mul_left y (hδx.trans (hxy.trans hyΔ))
    have hyδΔ_mul : y * δ = y * Δ := le_antisymm hle2 (by omega)
    have hδΔ : δ = Δ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < y) hyδΔ_mul
    exact ⟨by omega, by omega⟩

private lemma randic_upper_kernel_ineq {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.sqrt ((x * y : ℕ) : ℝ) / ((x + y : ℕ) : ℝ) ≤ 1 / 2 := by
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hsum_pos : (0 : ℝ) < ((x + y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x + y)
  rw [div_le_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : (Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le, mul_assoc,
    ← Real.sqrt_mul hx0.le, ← Nat.cast_mul] at hsq
  rw [Nat.cast_add]
  linarith

private lemma randic_upper_kernel_eq_iff {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.sqrt ((x * y : ℕ) : ℝ) / ((x + y : ℕ) : ℝ) = 1 / 2 ↔ x = y := by
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hsum_pos : (0 : ℝ) < ((x + y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x + y)
  constructor
  · intro heq
    have hcross := (div_eq_div_iff hsum_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)).mp heq
    have hsq : (Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)) ^ 2 = 0 := by
      rw [sub_sq, Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le, mul_assoc,
        ← Real.sqrt_mul hx0.le, ← Nat.cast_mul]
      rw [Nat.cast_add] at hcross
      linarith
    have hrt : Real.sqrt (x : ℝ) = Real.sqrt (y : ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hreal : (x : ℝ) = (y : ℝ) := (Real.sqrt_inj hx0.le hy0.le).mp hrt
    exact_mod_cast hreal
  · rintro rfl
    rw [Nat.cast_mul, ← sq, Real.sqrt_sq hx0.le]
    push_cast
    field_simp [hx0.ne']
    ring

/-- O–Shi lower bound on the classical Randić index: if `1 ≤ δ ≤ Δ`, `δ ≤ G.minDegree`, and
`G.maxDegree ≤ Δ`, then `(√(δ * Δ) / (δ + Δ)) * |V| ≤ G.randicIndex`. -/
theorem randicIndex_lower_of_minDegree_le_maxDegree
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδΔ : δ ≤ Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    Real.sqrt ((δ * Δ : ℕ) : ℝ) / ((δ + Δ : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤
      G.randicIndex := by
  rw [randicIndex_eq_edgeDegreeSum_randicWeight, ← randicWeight_kernel_eq hδ1 (hδ1.trans hδΔ)]
  exact edgeDegreeSum_ge_of_minDegree_le_maxDegree G hδ1
    (fun x y ↦ randicWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ randicWeight_comm _ _)
    (fun x y hx hxy hy ↦ by
      rw [randicWeight_kernel_eq hδ1 (hδ1.trans hδΔ),
        randicWeight_kernel_eq (hδ1.trans hx) (hδ1.trans (hx.trans hxy))]
      exact randic_lower_kernel_ineq hδ1 hx hxy hy)
    hδ hΔ

/-- Exact equality characterization for the O–Shi lower bound: equality holds if and only if `G`
is `(δ, Δ)`-biregular. -/
theorem randicIndex_eq_lower_iff_isBiregularOfDegrees
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδΔ : δ ≤ Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    G.randicIndex =
        Real.sqrt ((δ * Δ : ℕ) : ℝ) / ((δ + Δ : ℕ) : ℝ) * (Fintype.card V : ℝ) ↔
      G.IsBiregularOfDegrees δ Δ := by
  rw [randicIndex_eq_edgeDegreeSum_randicWeight, ← randicWeight_kernel_eq hδ1 (hδ1.trans hδΔ)]
  exact edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique G hδ1 hδ1 (hδ1.trans hδΔ)
    (fun x y ↦ randicWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ randicWeight_comm _ _)
    (fun x y hx hxy hy ↦ by
      rw [randicWeight_kernel_eq hδ1 (hδ1.trans hδΔ),
        randicWeight_kernel_eq (hδ1.trans hx) (hδ1.trans (hx.trans hxy))]
      exact randic_lower_kernel_ineq hδ1 hx hxy hy)
    (fun x y hx hxy hy heq ↦ by
      rw [randicWeight_kernel_eq hδ1 (hδ1.trans hδΔ),
        randicWeight_kernel_eq (hδ1.trans hx) (hδ1.trans (hx.trans hxy))] at heq
      exact (randic_lower_kernel_eq_iff hδ1 hx hxy hy).mp heq)
    hδ hΔ

/-- General upper bound on the classical Randić index for any finite simple graph without isolated
vertices (`1 ≤ G.minDegree`): `G.randicIndex ≤ (1 / 2) * |V|`. -/
theorem randicIndex_le_half_card_of_one_le_minDegree
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : 1 ≤ G.minDegree) :
    G.randicIndex ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  have hhalf :
      ((1 * 1 : ℕ) : ℝ) * randicWeight ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) =
        (1 / 2 : ℝ) := by
    rw [randicWeight_kernel_eq le_rfl le_rfl]
    norm_num
  rw [randicIndex_eq_edgeDegreeSum_randicWeight, ← hhalf]
  exact edgeDegreeSum_le_of_minDegree_le_maxDegree G (Δ := G.maxDegree) le_rfl
    (fun x y ↦ randicWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ randicWeight_comm _ _)
    (fun x y hx hxy _ ↦ by
      rw [hhalf, randicWeight_kernel_eq hx (hx.trans hxy)]
      exact randic_upper_kernel_ineq hx (hx.trans hxy))
    hdeg le_rfl

/-- Equality characterization for `G.randicIndex ≤ (1 / 2) * |V|`: when `1 ≤ G.minDegree`,
equality holds if and only if `G` is component-regular. -/
theorem randicIndex_eq_half_card_iff_isComponentRegular
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : 1 ≤ G.minDegree) :
    G.randicIndex = (1 / 2 : ℝ) * (Fintype.card V : ℝ) ↔ G.IsComponentRegular := by
  have hhalf :
      ((1 * 1 : ℕ) : ℝ) * randicWeight ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) =
        (1 / 2 : ℝ) := by
    rw [randicWeight_kernel_eq le_rfl le_rfl]
    norm_num
  rw [randicIndex_eq_edgeDegreeSum_randicWeight, ← hhalf]
  rw [edgeDegreeSum_le_eq_iff_adj_kernel_eq G (Δ := G.maxDegree) le_rfl
    (fun x y ↦ randicWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ randicWeight_comm _ _)
    (fun x y hx hxy _ ↦ by
      rw [hhalf, randicWeight_kernel_eq hx (hx.trans hxy)]
      exact randic_upper_kernel_ineq hx (hx.trans hxy))
    hdeg le_rfl]
  rw [hhalf, isComponentRegular_iff_adj_degree_eq]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hdu : 1 ≤ G.degree u := hdeg.trans (G.minDegree_le_degree u)
    have hdv : 1 ≤ G.degree v := hdeg.trans (G.minDegree_le_degree v)
    have heq := h huv
    rw [randicWeight_kernel_eq hdu hdv] at heq
    exact (randic_upper_kernel_eq_iff hdu hdv).mp heq
  · have hdu : 1 ≤ G.degree u := hdeg.trans (G.minDegree_le_degree u)
    have hdv : 1 ≤ G.degree v := hdeg.trans (G.minDegree_le_degree v)
    rw [randicWeight_kernel_eq hdu hdv]
    exact (randic_upper_kernel_eq_iff hdu hdv).mpr (h huv)

/-- Equality characterization for `G.randicIndex ≤ (1 / 2) * |V|` in terms of connected
components: when `1 ≤ G.minDegree`, equality holds if and only if every induced component graph
`c.toSimpleGraph` is regular. -/
theorem randicIndex_eq_half_card_iff_forall_toSimpleGraph_isRegular
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : 1 ≤ G.minDegree) :
    G.randicIndex = (1 / 2 : ℝ) * (Fintype.card V : ℝ) ↔
      ∀ (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj],
        c.toSimpleGraph.IsRegular :=
  (randicIndex_eq_half_card_iff_isComponentRegular G hdeg).trans
    (isComponentRegular_iff_forall_toSimpleGraph_isRegular G)

/-- Unified O–Shi bounds on the classical Randić index: for `1 ≤ δ ≤ Δ`, `δ ≤ G.minDegree`, and
`G.maxDegree ≤ Δ`, both `(√(δ * Δ) / (δ + Δ)) * |V| ≤ G.randicIndex` and
`G.randicIndex ≤ (1 / 2) * |V|` hold, with equality at the lower bound iff `G` is
`(δ, Δ)`-biregular and equality at the upper bound iff `G` is component-regular (equivalently,
every induced component graph `c.toSimpleGraph` is regular). -/
theorem o_shi_randic_bounds
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ Δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδΔ : δ ≤ Δ) (hδ : δ ≤ G.minDegree) (hΔ : G.maxDegree ≤ Δ) :
    Real.sqrt ((δ * Δ : ℕ) : ℝ) / ((δ + Δ : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤
        G.randicIndex ∧
      G.randicIndex ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ∧
      (G.randicIndex = Real.sqrt ((δ * Δ : ℕ) : ℝ) / ((δ + Δ : ℕ) : ℝ) * (Fintype.card V : ℝ) ↔
        G.IsBiregularOfDegrees δ Δ) ∧
      (G.randicIndex = (1 / 2 : ℝ) * (Fintype.card V : ℝ) ↔ G.IsComponentRegular) ∧
      (G.randicIndex = (1 / 2 : ℝ) * (Fintype.card V : ℝ) ↔
        ∀ (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj],
          c.toSimpleGraph.IsRegular) :=
  ⟨randicIndex_lower_of_minDegree_le_maxDegree G hδ1 hδΔ hδ hΔ,
    randicIndex_le_half_card_of_one_le_minDegree G (hδ1.trans hδ),
    randicIndex_eq_lower_iff_isBiregularOfDegrees G hδ1 hδΔ hδ hΔ,
    randicIndex_eq_half_card_iff_isComponentRegular G (hδ1.trans hδ),
    randicIndex_eq_half_card_iff_forall_toSimpleGraph_isRegular G (hδ1.trans hδ)⟩

end OShiRandic

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma sum_degree_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (v : V)
    [Fintype ((G ⊕g H).neighborSet (.inl v))] [Fintype (G.neighborSet v)] :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl u => ⟨u, (sum_adj_inl (H := H)).mp hx⟩
        | .inr w => False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w hx)
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inl u, (sum_adj_inl (H := H)).mpr hu⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => rfl
        | inr w => exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w hx)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma sum_degree_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (w : W)
    [Fintype ((G ⊕g H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w (Adj.symm hx))
        | .inr z => ⟨z, (sum_adj_inr (G := G)).mp hx⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨.inr z, (sum_adj_inr (G := G)).mpr hz⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl v => exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w (Adj.symm hx))
        | inr _ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Minimum degree of `completeBipartiteGraph (Fin 2) (Fin 3)` is `2`. -/
theorem minDegree_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).minDegree = 2 := by
  rw [minDegree_completeBipartiteGraph (by decide : 0 < 2) (by decide : 0 < 3)]
  decide

/-- Maximum degree of `completeBipartiteGraph (Fin 2) (Fin 3)` is `3`. -/
theorem maxDegree_completeBipartiteGraph_two_three
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).maxDegree = 3 := by
  rw [maxDegree_completeBipartiteGraph (by decide : 0 < 2) (by decide : 0 < 3)]
  decide

/-- Sharpness witness for the O–Shi lower bound (`δ = 2, Δ = 3`):
`completeBipartiteGraph (Fin 2) (Fin 3)` is `(2, 3)`-biregular, achieves the lower bound
`Real.sqrt 6 = Real.sqrt ((2 * 3 : ℕ) : ℝ) / ((2 + 3 : ℕ) : ℝ) * 5`, and lies strictly below
the upper bound `5 / 2`. -/
theorem randicIndex_completeBipartiteGraph_two_three_witness
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 3)).randicIndex = Real.sqrt 6 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).randicIndex =
        Real.sqrt ((2 * 3 : ℕ) : ℝ) / ((2 + 3 : ℕ) : ℝ) *
          (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).randicIndex <
        (1 / 2 : ℝ) * (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).IsBiregularOfDegrees 2 3 ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsComponentRegular := by
  have hbi : (completeBipartiteGraph (Fin 2) (Fin 3)).IsBiregularOfDegrees 2 3 :=
    isBiregularOfDegrees_completeBipartiteGraph 2 3
  have hmin : 2 ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).minDegree := by
    rw [minDegree_completeBipartiteGraph_two_three]
  have hmax : (completeBipartiteGraph (Fin 2) (Fin 3)).maxDegree ≤ 3 := by
    rw [maxDegree_completeBipartiteGraph_two_three]
  have hbounds := o_shi_randic_bounds (completeBipartiteGraph (Fin 2) (Fin 3))
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hmin hmax
  have heq : (completeBipartiteGraph (Fin 2) (Fin 3)).randicIndex =
      Real.sqrt ((2 * 3 : ℕ) : ℝ) / ((2 + 3 : ℕ) : ℝ) *
        (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) :=
    hbounds.2.2.1.mpr hbi
  have hval : (completeBipartiteGraph (Fin 2) (Fin 3)).randicIndex = Real.sqrt 6 := by
    rw [randicIndex_completeBipartiteGraph]
    norm_num
  have hlt : (completeBipartiteGraph (Fin 2) (Fin 3)).randicIndex <
      (1 / 2 : ℝ) * (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) := by
    rw [hval]
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h6 : Real.sqrt 6 < (5 : ℝ) / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hnot : ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsComponentRegular := by
    intro hcomp
    have hcomp_eq := hbounds.2.2.2.1.mpr hcomp
    linarith
  exact ⟨hval, heq, hlt, hbi, hnot⟩

/-- Sharpness witness for `δ = Δ = 2` on `⊤ : SimpleGraph (Fin 3)`: both the O–Shi lower bound
and upper bound coincide at `3 / 2`. -/
theorem randicIndex_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).minDegree = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).randicIndex = 3 / 2 ∧
      (⊤ : SimpleGraph (Fin 3)).randicIndex =
        Real.sqrt ((2 * 2 : ℕ) : ℝ) / ((2 + 2 : ℕ) : ℝ) * (Fintype.card (Fin 3) : ℝ) ∧
      (⊤ : SimpleGraph (Fin 3)).randicIndex = (1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ) ∧
      (⊤ : SimpleGraph (Fin 3)).IsBiregularOfDegrees 2 2 ∧
      (⊤ : SimpleGraph (Fin 3)).IsComponentRegular := by
  have hmin : (⊤ : SimpleGraph (Fin 3)).minDegree = 2 := by simp
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by simp
  have hbounds := o_shi_randic_bounds (⊤ : SimpleGraph (Fin 3))
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) hmin.ge hmax.le
  have hbi : (⊤ : SimpleGraph (Fin 3)).IsBiregularOfDegrees 2 2 :=
    isBiregularOfDegrees_top_fin_three
  have hcomp : (⊤ : SimpleGraph (Fin 3)).IsComponentRegular :=
    isRegular_top.isComponentRegular
  exact ⟨hmin, hmax, randicIndex_top_fin_three, hbounds.2.2.1.mpr hbi,
    hbounds.2.2.2.1.mpr hcomp, hbi, hcomp⟩

/-- Minimum degree of `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))` is `1`. -/
theorem minDegree_top_fin_two_sum_top_fin_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).minDegree = 1 := by
  refine le_antisymm ?_ ?_
  · have hle :=
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).minDegree_le_degree (.inl 0)
    rw [sum_degree_inl, complete_graph_degree] at hle
    simpa using hle
  · refine le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
    cases x with
    | inl i =>
      rw [sum_degree_inl, complete_graph_degree]
      simp
    | inr j =>
      rw [sum_degree_inr, complete_graph_degree]
      simp

/-- Maximum degree of `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))` is `2`. -/
theorem maxDegree_top_fin_two_sum_top_fin_three
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).maxDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
    cases x with
    | inl i =>
      rw [sum_degree_inl, complete_graph_degree]
      simp
    | inr j =>
      rw [sum_degree_inr, complete_graph_degree]
      simp
  · have hge :=
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).degree_le_maxDegree (.inr 0)
    rw [sum_degree_inr, complete_graph_degree] at hge
    simpa using hge

/-- Negative witness: `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))` is not
`(1, 2)`-biregular since adjacent vertices in the `K_3` component both have degree `2`. -/
theorem not_isBiregularOfDegrees_top_fin_two_sum_top_fin_three :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsBiregularOfDegrees 1 2 := by
  intro hbi
  have hadj : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj (.inr 0) (.inr 1) :=
    sum_adj_inr.mpr (by decide)
  have hd0 : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).degree (.inr 0) = 2 := by
    rw [sum_degree_inr, complete_graph_degree]
    simp
  have hd1 : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).degree (.inr 1) = 2 := by
    rw [sum_degree_inr, complete_graph_degree]
    simp
  rcases hbi.2 hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Sharpness witness for the O–Shi upper bound (`δ = 1, Δ = 2`):
`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))` is component-regular (without global
regularity or `(1, 2)`-biregularity) and achieves the upper bound `5 / 2`, strictly above the
lower bound `5 * √2 / 3`. -/
theorem randicIndex_top_fin_two_sum_top_fin_three_witness
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).randicIndex = 5 / 2 ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).randicIndex =
        (1 / 2 : ℝ) * (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) ∧
      Real.sqrt ((1 * 2 : ℕ) : ℝ) / ((1 + 2 : ℕ) : ℝ) *
          (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) = 5 * Real.sqrt 2 / 3 ∧
      Real.sqrt ((1 * 2 : ℕ) : ℝ) / ((1 + 2 : ℕ) : ℝ) *
          (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) <
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).randicIndex ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsComponentRegular ∧
      ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsBiregularOfDegrees 1 2 := by
  have hmin : 1 ≤ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).minDegree := by
    rw [minDegree_top_fin_two_sum_top_fin_three]
  have hmax : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).maxDegree ≤ 2 := by
    rw [maxDegree_top_fin_two_sum_top_fin_three]
  have hbounds := o_shi_randic_bounds ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3)))
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) hmin hmax
  have hcomp := isComponentRegular_top_fin_two_sum_top_fin_three
  have hnot := not_isBiregularOfDegrees_top_fin_two_sum_top_fin_three
  have hupper := hbounds.2.2.2.1.mpr (by convert hcomp)
  have hval : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).randicIndex = 5 / 2 :=
    randicIndex_top_fin_two_sum_top_fin_three
  have hlow :
      Real.sqrt ((1 * 2 : ℕ) : ℝ) / ((1 + 2 : ℕ) : ℝ) *
          (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) = 5 * Real.sqrt 2 / 3 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    norm_num
    ring
  have hlt : Real.sqrt ((1 * 2 : ℕ) : ℝ) / ((1 + 2 : ℕ) : ℝ) *
      (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) <
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).randicIndex := by
    refine hbounds.1.lt_of_ne fun h ↦ hnot ?_
    convert hbounds.2.2.1.mp h.symm
  exact ⟨hval, hupper, hlow, hlt, hcomp, hnot⟩

end Witnesses

end Papers.arxiv_2402_01346
