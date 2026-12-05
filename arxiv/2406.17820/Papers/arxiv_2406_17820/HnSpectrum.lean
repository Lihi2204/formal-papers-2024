module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ExtremalGraphs
public import Papers.arxiv_2406_17820.Preliminaries

import all Papers.arxiv_2406_17820.ExtremalGraphs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum of `aK_1 ∨ (bK_2 ∪ cK_1)` and `graphHn` (`H_n`)

This module establishes the spectral radius theory for the join family
`joinIndepMatchingGraph a b c` ($aK_1 \vee (bK_2 \cup cK_1)$) and the Section 5 extremal graphs
`graphHn n` ($H_n$) of Xu and Zhou (`arXiv:2406.17820`):

1. Collatz-Wielandt upper bounds for `SimpleGraph.adjSpectralRadius` from positive test vectors.
2. Exact spectral radii of `joinIndepMatchingGraph a b 0`, `joinIndepMatchingGraph a 0 c`, and
   `joinIndepMatchingGraph a b 1` via 2-cell and 3-cell equitable partitions.
3. `adjSpectralRadius_graphHn`: `(graphHn n).adjSpectralRadius = fanFourSpectralBound n` for
   `6 ≤ n`.
4. Integer neighborhood-sum lower bounds from `fanFourSpectralBound n ≤ ρ` (including
   `n * (n + 2) / 4 ≤ m` across all residues mod 4, and `21 ≤ m` at `n = 8`).
5. Strict spectral maximality of `graphHn n` among all `joinIndepMatchingGraph a b c` with
   `a + 2 * b + c = n` and `c ∈ {0, 1}`.
6. Finite 6- and 7-vertex Collatz-Wielandt spectral upper bounds for non-extremal triangle
   configurations.
7. Decomposition of graphs with independent `A` and max degree `≤ 1` inside `B = V \ A` into
   supergraphs isomorphic to `joinIndepMatchingGraph |A| b c`.

## Main declarations

* `collatzWielandt_lt_of_forall_mulVec_lt`, `collatzWielandt_le_of_forall_mulVec_le`
* `connected_joinIndepMatchingGraph`
* `adjSpectralRadius_joinIndepMatchingGraph_b_zero`
* `adjSpectralRadius_joinIndepMatchingGraph_c_zero`
* `joinCubicPoly`, `isGreatest_isRoot_joinCubicPoly_adjSpectralRadius`
* `adjSpectralRadius_graphHn`, `connected_graphHn`
* `nat_mul_add_two_div_four_le_of_fanFourSpectralBound_sq_le`
* `three_three_nine_lt_etaRoot_six`
* `adjSpectralRadius_joinIndepMatchingGraph_lt_fanFourSpectralBound`
* `adjSpectralRadius_lt_etaRoot_six_of_avoid_triangle_one`,
  `adjSpectralRadius_lt_etaRoot_six_of_avoid_triangle_two`,
  `adjSpectralRadius_lt_four_of_avoid_triangle_two`,
  `adjSpectralRadius_lt_four_of_avoid_triangle_three`,
  `adjSpectralRadius_lt_four_of_avoid_two_triangles`
* `exists_supergraph_joinIndepMatchingGraph_of_parts`, `joinIndepMatchingGraph_iso_of_eq`
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Polynomial
open scoped Matrix

/-! ### 1. Collatz-Wielandt Upper Bounds for Finite Simple Graphs -/

/-- **Collatz-Wielandt strict upper bound**: if a strictly positive vector `z : V → ℝ` satisfies
`(G.adjMatrix ℝ *ᵥ z) i < c * z i` for all `i`, then `G.adjSpectralRadius < c`. -/
theorem collatzWielandt_lt_of_forall_mulVec_lt {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z : V → ℝ} {c : ℝ}
    (hz : ∀ i, 0 < z i) (hAz : ∀ i, (G.adjMatrix ℝ *ᵥ z) i < c * z i) :
    G.adjSpectralRadius < c := by
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx_ne
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ x i / z i) Finset.univ_nonempty
  set t : ℝ := x i₀ / z i₀
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (div_pos ((hx_nn k).lt_of_ne' hk) (hz k)) (hi₀ k (Finset.mem_univ k))
  have hx_le : ∀ j, x j ≤ t * z j := fun j ↦
    (div_le_iff₀ (hz j)).mp (hi₀ j (Finset.mem_univ j))
  have hrow_x : (G.adjMatrix ℝ *ᵥ x) i₀ = G.adjSpectralRadius * (t * z i₀) := by
    have := congrFun heig i₀
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [this, show x i₀ = t * z i₀ by dsimp [t]; exact (div_mul_cancel₀ _ (hz i₀).ne').symm]
  have hrow_le : (G.adjMatrix ℝ *ᵥ x) i₀ ≤ t * (G.adjMatrix ℝ *ᵥ z) i₀ := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ G.adjMatrix ℝ i₀ j := by
      simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    rw [← mul_assoc, mul_comm t (G.adjMatrix ℝ i₀ j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx_le j) hnn
  have hlt : G.adjSpectralRadius * (t * z i₀) < c * (t * z i₀) := by
    have := mul_lt_mul_of_pos_left (hAz i₀) ht_pos
    linarith [hrow_x, hrow_le]
  exact lt_of_mul_lt_mul_right hlt (mul_pos ht_pos (hz i₀)).le

/-- **Collatz-Wielandt non-strict upper bound**: if a strictly positive vector `z : V → ℝ`
satisfies `(G.adjMatrix ℝ *ᵥ z) i ≤ c * z i` for all `i`, then `G.adjSpectralRadius ≤ c`. -/
theorem collatzWielandt_le_of_forall_mulVec_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z : V → ℝ} {c : ℝ}
    (hz : ∀ i, 0 < z i) (hAz : ∀ i, (G.adjMatrix ℝ *ᵥ z) i ≤ c * z i) :
    G.adjSpectralRadius ≤ c := by
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx_ne
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ x i / z i) Finset.univ_nonempty
  set t : ℝ := x i₀ / z i₀
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (div_pos ((hx_nn k).lt_of_ne' hk) (hz k)) (hi₀ k (Finset.mem_univ k))
  have hx_le : ∀ j, x j ≤ t * z j := fun j ↦
    (div_le_iff₀ (hz j)).mp (hi₀ j (Finset.mem_univ j))
  have hrow_x : (G.adjMatrix ℝ *ᵥ x) i₀ = G.adjSpectralRadius * (t * z i₀) := by
    have := congrFun heig i₀
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [this, show x i₀ = t * z i₀ by dsimp [t]; exact (div_mul_cancel₀ _ (hz i₀).ne').symm]
  have hrow_le : (G.adjMatrix ℝ *ᵥ x) i₀ ≤ t * (G.adjMatrix ℝ *ᵥ z) i₀ := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ G.adjMatrix ℝ i₀ j := by
      simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    rw [← mul_assoc, mul_comm t (G.adjMatrix ℝ i₀ j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx_le j) hnn
  have hle : G.adjSpectralRadius * (t * z i₀) ≤ c * (t * z i₀) := by
    have := mul_le_mul_of_nonneg_left (hAz i₀) ht_pos.le
    linarith [hrow_x, hrow_le]
  exact le_of_mul_le_mul_right hle (mul_pos ht_pos (hz i₀))

/-! ### 2. Connectedness and Exact Spectral Radii of `joinIndepMatchingGraph` -/

/-- `joinIndepMatchingGraph a b c` is connected whenever `1 ≤ a` and `1 ≤ b ∨ 1 ≤ c`. -/
theorem connected_joinIndepMatchingGraph {a b c : ℕ} (ha : 1 ≤ a) (hbc : 1 ≤ b ∨ 1 ≤ c) :
    (joinIndepMatchingGraph a b c).Connected := by
  let x₀ : Fin a := ⟨0, ha⟩
  rcases hbc with hb | hc
  · let r₀ : (Fin b × Fin 2) ⊕ Fin c := Sum.inl (⟨0, hb⟩, 0)
    refine (connected_iff_exists_forall_reachable _).mpr ⟨Sum.inl x₀, fun z ↦ ?_⟩
    rcases z with x | r
    · exact (Adj.reachable (joinIndepMatchingGraph_adj_inl_inr x₀ r₀)).trans
        (Adj.reachable (joinIndepMatchingGraph_adj_inr_inl r₀ x))
    · exact Adj.reachable (joinIndepMatchingGraph_adj_inl_inr x₀ r)
  · let r₀ : (Fin b × Fin 2) ⊕ Fin c := Sum.inr ⟨0, hc⟩
    refine (connected_iff_exists_forall_reachable _).mpr ⟨Sum.inl x₀, fun z ↦ ?_⟩
    rcases z with x | r
    · exact (Adj.reachable (joinIndepMatchingGraph_adj_inl_inr x₀ r₀)).trans
        (Adj.reachable (joinIndepMatchingGraph_adj_inr_inl r₀ x))
    · exact Adj.reachable (joinIndepMatchingGraph_adj_inl_inr x₀ r)

private lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) - C (M 0 1) * C (M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_sub]
  ring

private lemma charpoly_fin_three_eq (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      (X - C (M 0 0)) * ((X - C (M 1 1)) * (X - C (M 2 2)) - C (M 1 2) * C (M 2 1)) -
      C (M 0 1) * (C (M 1 0) * (X - C (M 2 2)) + C (M 1 2) * C (M 2 0)) -
      C (M 0 2) * (C (M 1 0) * C (M 2 1) + (X - C (M 1 1)) * C (M 2 0)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, zero_sub]
  ring

/-- When `b = 0`, `joinIndepMatchingGraph a 0 c` is isomorphic to $K_{a,c}$, with spectral radius
$\sqrt{ac}$. -/
theorem adjSpectralRadius_joinIndepMatchingGraph_b_zero (a c : ℕ) :
    (joinIndepMatchingGraph a 0 c).adjSpectralRadius = Real.sqrt ((a : ℝ) * (c : ℝ)) := by
  classical
  let e : Fin a ⊕ ((Fin 0 × Fin 2) ⊕ Fin c) ≃ Fin a ⊕ Fin c :=
    Equiv.sumCongr (Equiv.refl (Fin a))
      { toFun := fun | .inl p => Fin.elim0 p.1 | .inr y => y
        invFun := Sum.inr
        left_inv := fun | .inl p => Fin.elim0 p.1 | .inr _ => rfl
        right_inv := fun _ => rfl }
  have hiso : joinIndepMatchingGraph a 0 c ≃g completeBipartiteGraph (Fin a) (Fin c) :=
    { toEquiv := e
      map_rel_iff' := by
        rintro (x₁ | ⟨p₁ | y₁⟩) (x₂ | ⟨p₂ | y₂⟩)
        · simp [e]
        · exact Fin.elim0 p₂.1
        · simp [e]
        · exact Fin.elim0 p₁.1
        · exact Fin.elim0 p₁.1
        · exact Fin.elim0 p₁.1
        · simp [e]
        · exact Fin.elim0 p₂.1
        · simp [e] }
  rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ _ (Classical.decRel _) hiso,
    SimpleGraph.adjSpectralRadius_completeBipartiteGraph_fin]

/-- Exact spectral radius of $aK_1 \vee bK_2$ (`c = 0`, `1 ≤ a`, `1 ≤ b`):
$\rho(aK_1 \vee bK_2) = (1 + \sqrt{1 + 8ab}) / 2$. -/
theorem adjSpectralRadius_joinIndepMatchingGraph_c_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (joinIndepMatchingGraph a b 0).adjSpectralRadius =
      (1 + Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ))) / 2 := by
  have : Nonempty (Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 0)) := ⟨Sum.inl ⟨0, ha⟩⟩
  let π : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 0) → Fin 2
    | .inl _ => 0
    | .inr _ => 1
  let Bfun : Fin 2 → Fin 2 → ℝ
    | 0, 0 => 0
    | 0, 1 => 2 * (b : ℝ)
    | 1, 0 => (a : ℝ)
    | 1, 1 => 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of Bfun
  have hπ : Function.Surjective π := fun k ↦ by
    fin_cases k
    · exact ⟨Sum.inl ⟨0, ha⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl (⟨0, hb⟩, 0)), rfl⟩
  have hEq : Matrix.IsEquitablePartition π B ((joinIndepMatchingGraph a b 0).adjMatrix ℝ) := by
    intro u k
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, Finset.filter_filter,
      B, Matrix.of_apply]
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases u with x | (⟨i, p⟩ | z)
    · rcases hk with rfl | rfl
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 0) ↦
            π j = 0 ∧ (joinIndepMatchingGraph a b 0).Adj (Sum.inl x) j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro (y | (⟨_, _⟩ | z)) <;> simp [π]
        rw [heq, Finset.card_empty]; simp [Bfun, π]
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 0) ↦
            π j = 1 ∧ (joinIndepMatchingGraph a b 0).Adj (Sum.inl x) j) =
            Finset.univ.map ⟨fun q : Fin b × Fin 2 ↦ Sum.inr (Sum.inl q),
              fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩ := by
          ext (y | (q | z))
          · simp [π]
          · exact ⟨fun _ ↦ Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩,
              fun _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, rfl, joinIndepMatchingGraph_adj_inl_inr _ _⟩⟩
          · exact Fin.elim0 z
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        push_cast; simp [Bfun, π]; ring
    · rcases hk with rfl | rfl
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 0) ↦
            π j = 0 ∧ (joinIndepMatchingGraph a b 0).Adj (Sum.inr (Sum.inl (i, p))) j) =
            Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext (y | (q | z))
          · simp [π]
          · simp [π]
          · exact Fin.elim0 z
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 0) ↦
            π j = 1 ∧ (joinIndepMatchingGraph a b 0).Adj (Sum.inr (Sum.inl (i, p))) j) =
            {Sum.inr (Sum.inl (i, if p = 0 then 1 else 0))} := by
          ext (y | (⟨j, q⟩ | z))
          · simp [π]
          · simp only [Finset.mem_filter, Finset.mem_univ, π, joinIndepMatchingGraph_adj_inr_inr,
              sum_adj, disjointCopies_adj, top_adj, ne_eq, true_and, Finset.mem_singleton,
              Sum.inr.injEq, Sum.inl.injEq, Prod.ext_iff]
            fin_cases p <;> fin_cases q <;> simp <;> tauto
          · exact Fin.elim0 z
        rw [heq, Finset.card_singleton]; simp [Bfun, π]
    · exact Fin.elim0 z
  have hcp : B.charpoly = X ^ 2 - X - C (2 * (a : ℝ) * (b : ℝ)) := by
    rw [charpoly_fin_two_eq]; simp [B, Bfun]; ring
  have hgreat := (equitableQuotient_isRoot_and_adjSpectralRadius hπ hEq).2.1
  have hrad_pos : 0 < 1 + 8 * (a : ℝ) * (b : ℝ) := by positivity
  set s := Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + 8 * (a : ℝ) * (b : ℝ) := Real.sq_sqrt hrad_pos.le
  have hgreat2 : IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} ((1 + s) / 2) := by
    refine ⟨?_, fun μ hμ ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hcp]
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      nlinarith [hs_sq]
    · rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hcp] at hμ
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hμ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (2 * μ - 1) ^ 2 = s ^ 2 by nlinarith [hs_sq])
        with hpos | hneg <;> linarith [hs_nn]
  exact hgreat.unique hgreat2

/-- Cubic quotient polynomial $x^3 - x^2 - a(2b+1)x + a$ of $aK_1 \vee (bK_2 \cup K_1)$. -/
noncomputable def joinCubicPoly (a b : ℕ) : ℝ[X] :=
  X ^ 3 - X ^ 2 - C ((a : ℝ) * (2 * (b : ℝ) + 1)) * X + C (a : ℝ)

/-- Definitional unfolding of `joinCubicPoly`. -/
lemma joinCubicPoly_def (a b : ℕ) :
    joinCubicPoly a b =
      X ^ 3 - X ^ 2 - C ((a : ℝ) * (2 * (b : ℝ) + 1)) * X + C (a : ℝ) := by rfl

@[simp]
lemma eval_joinCubicPoly (a b : ℕ) (x : ℝ) :
    (joinCubicPoly a b).eval x =
      x ^ 3 - x ^ 2 - (a : ℝ) * (2 * (b : ℝ) + 1) * x + (a : ℝ) := by
  rw [joinCubicPoly_def]; simp

/-- For `1 ≤ a` and `1 ≤ b`, the adjacency spectral radius of `joinIndepMatchingGraph a b 1` is
the greatest real root of `joinCubicPoly a b`. -/
theorem isGreatest_isRoot_joinCubicPoly_adjSpectralRadius {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsGreatest {μ : ℝ | (joinCubicPoly a b).IsRoot μ}
      (joinIndepMatchingGraph a b 1).adjSpectralRadius := by
  have : Nonempty (Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1)) := ⟨Sum.inl ⟨0, ha⟩⟩
  let π : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) → Fin 3
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 2
  let Bfun : Fin 3 → Fin 3 → ℝ
    | 0, 0 => 0
    | 0, 1 => 2 * (b : ℝ)
    | 0, 2 => 1
    | 1, 0 => (a : ℝ)
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => (a : ℝ)
    | 2, 1 => 0
    | 2, 2 => 0
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of Bfun
  have hπ : Function.Surjective π := fun k ↦ by
    fin_cases k
    · exact ⟨Sum.inl ⟨0, ha⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl (⟨0, hb⟩, 0)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr 0), rfl⟩
  have hEq : Matrix.IsEquitablePartition π B ((joinIndepMatchingGraph a b 1).adjMatrix ℝ) := by
    intro u k
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, Finset.filter_filter,
      B, Matrix.of_apply]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases u with x | (⟨i, p⟩ | z)
    · rcases hk with rfl | rfl | rfl
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 0 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inl x) j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro (y | (q | w)) <;> simp [π]
        rw [heq, Finset.card_empty]; simp [Bfun, π]
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 1 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inl x) j) =
            Finset.univ.map ⟨fun q : Fin b × Fin 2 ↦ Sum.inr (Sum.inl q),
              fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩ := by
          ext (y | (q | w))
          · simp [π]
          · exact ⟨fun _ ↦ Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩,
              fun _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, rfl, joinIndepMatchingGraph_adj_inl_inr _ _⟩⟩
          · exact ⟨fun h ↦ by simp [π] at h,
              fun h ↦ by obtain ⟨q, _, hq⟩ := Finset.mem_map.mp h; cases hq⟩
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        push_cast; simp [Bfun, π]; ring
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 2 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inl x) j) =
            {Sum.inr (Sum.inr 0)} := by
          ext (y | (q | w))
          · simp [π]
          · simp [π]
          · simp [π, Fin.eq_zero w]
        rw [heq, Finset.card_singleton]; simp [Bfun, π]
    · rcases hk with rfl | rfl | rfl
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 0 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inr (Sum.inl (i, p))) j) =
            Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext (y | (q | w)) <;> simp [π]
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 1 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inr (Sum.inl (i, p))) j) =
            {Sum.inr (Sum.inl (i, if p = 0 then 1 else 0))} := by
          ext (y | (⟨j, q⟩ | w))
          · simp [π]
          · simp only [Finset.mem_filter, Finset.mem_univ, π, joinIndepMatchingGraph_adj_inr_inr,
              sum_adj, disjointCopies_adj, top_adj, ne_eq, true_and, Finset.mem_singleton,
              Sum.inr.injEq, Sum.inl.injEq, Prod.ext_iff]
            fin_cases p <;> fin_cases q <;> simp <;> tauto
          · simp [π]
        rw [heq, Finset.card_singleton]; simp [Bfun, π]
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 2 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inr (Sum.inl (i, p))) j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro (y | (q | w)) <;> simp [π]
        rw [heq, Finset.card_empty]; simp [Bfun, π]
    · rcases hk with rfl | rfl | rfl
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 0 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inr (Sum.inr z)) j) =
            Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext (y | (q | w)) <;> simp [π]
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 1 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inr (Sum.inr z)) j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro (y | (q | w)) <;> simp [π]
        rw [heq, Finset.card_empty]; simp [Bfun, π]
      · have heq : (Finset.univ.filter fun j : Fin a ⊕ ((Fin b × Fin 2) ⊕ Fin 1) ↦
            π j = 2 ∧ (joinIndepMatchingGraph a b 1).Adj (Sum.inr (Sum.inr z)) j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro (y | (q | w)) <;> simp [π]
        rw [heq, Finset.card_empty]; simp [Bfun, π]
  have hcp : B.charpoly = joinCubicPoly a b := by
    rw [charpoly_fin_three_eq, joinCubicPoly_def]; simp [B, Bfun]; ring
  have hgreat := (equitableQuotient_isRoot_and_adjSpectralRadius hπ hEq).2.1
  rwa [hcp] at hgreat

/-! ### 3. Exact Spectral Radius of `graphHn` and Monotonicity/Comparison Bounds -/

private lemma adjSpectralRadius_congr_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.adjSpectralRadius = G₂.adjSpectralRadius := by
  cases h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

private lemma adjSpectralRadius_joinIndepMatchingGraph_eq {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    (joinIndepMatchingGraph a₁ b₁ c₁).adjSpectralRadius =
      (joinIndepMatchingGraph a₂ b₂ c₂).adjSpectralRadius := by
  subst ha; subst hb; subst hc
  exact SimpleGraph.adjSpectralRadius_congr _ _

private lemma hnPartA_eq (n : ℕ) :
    hnPartA n =
      if n % 4 = 1 then (n + 1) / 2 else if n % 4 = 3 then (n - 1) / 2 else n / 2 := rfl

private lemma hnPartB_eq (n : ℕ) :
    hnPartB n =
      if n % 4 = 1 then (n - 1) / 4
      else if n % 4 = 3 then (n + 1) / 4
      else if n % 4 = 0 then n / 4 else (n - 2) / 4 := rfl

private lemma hnPartC_eq (n : ℕ) :
    hnPartC n = if n % 4 = 2 then 1 else 0 := rfl

/-- Exact spectral radius of `graphHn n` ($H_n$) for all `6 ≤ n`:
`(graphHn n).adjSpectralRadius = fanFourSpectralBound n`. -/
theorem adjSpectralRadius_graphHn {n : ℕ} (hn : 6 ≤ n) :
    (graphHn n).adjSpectralRadius = fanFourSpectralBound n := by
  rw [adjSpectralRadius_congr_graph (graphHn_def n)
    (d₂ := instDecidableRelJoinIndepMatchingGraphAdj (hnPartA n) (hnPartB n) (hnPartC n)),
    fanFourSpectralBound_def]
  have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hn4 with h0 | h1 | h2 | h3
  · have ha : hnPartA n = n / 2 := by
      rw [hnPartA_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hb : hnPartB n = n / 4 := by
      rw [hnPartB_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega)]
    have hc : hnPartC n = 0 := by rw [hnPartC_eq, ite_eq_right_iff.mpr (by omega)]
    rw [adjSpectralRadius_joinIndepMatchingGraph_eq ha hb hc,
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      adjSpectralRadius_joinIndepMatchingGraph_c_zero (by omega) (by omega)]
    have hdiv2 : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by
      exact_mod_cast (by omega : n / 2 * 2 = n)
    have hdiv4 : ((n / 4 : ℕ) : ℝ) * 4 = (n : ℝ) := by
      exact_mod_cast (by omega : n / 4 * 4 = n)
    have hmul : 8 * ((n / 2 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by nlinarith
    rw [hmul, add_comm 1 ((n : ℝ) ^ 2)]
  · have ha : hnPartA n = (n + 1) / 2 := by rw [hnPartA_eq, ite_eq_left_iff.mpr (by omega)]
    have hb : hnPartB n = (n - 1) / 4 := by rw [hnPartB_eq, ite_eq_left_iff.mpr (by omega)]
    have hc : hnPartC n = 0 := by rw [hnPartC_eq, ite_eq_right_iff.mpr (by omega)]
    rw [adjSpectralRadius_joinIndepMatchingGraph_eq ha hb hc,
      ite_eq_left_iff.mpr (by omega),
      adjSpectralRadius_joinIndepMatchingGraph_c_zero (by omega) (by omega)]
    have ha' : (((n + 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) + 1 := by
      exact_mod_cast (by omega : (n + 1) / 2 * 2 = n + 1)
    have hb' : (((n - 1) / 4 : ℕ) : ℝ) * 4 = (n : ℝ) - 1 := by
      have : (n - 1) / 4 * 4 + 1 = n := by omega
      have hcast : (((n - 1) / 4 : ℕ) : ℝ) * 4 + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    have hmul : 1 + 8 * (((n + 1) / 2 : ℕ) : ℝ) * (((n - 1) / 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      nlinarith
    rw [hmul, Real.sqrt_sq (Nat.cast_nonneg n)]; ring
  · have ha : hnPartA n = n / 2 := by
      rw [hnPartA_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hb : hnPartB n = (n - 2) / 4 := by
      rw [hnPartB_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
    have hc : hnPartC n = 1 := by rw [hnPartC_eq, ite_eq_left_iff.mpr (by omega)]
    rw [adjSpectralRadius_joinIndepMatchingGraph_eq ha hb hc,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hgreat := isGreatest_isRoot_joinCubicPoly_adjSpectralRadius
      (a := n / 2) (b := (n - 2) / 4) (by omega) (by omega)
    have hpoly : joinCubicPoly (n / 2) ((n - 2) / 4) = etaPoly n := by
      rw [joinCubicPoly_def, etaPoly_def]
      have ha' : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
        have h : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by exact_mod_cast (by omega : n / 2 * 2 = n)
        linarith
      have hb' : (2 * (((n - 2) / 4 : ℕ) : ℝ) + 1) = (n : ℝ) / 2 := by
        have h : 4 * (((n - 2) / 4 : ℕ) : ℝ) + 2 = (n : ℝ) := by
          exact_mod_cast (by omega : 4 * ((n - 2) / 4) + 2 = n)
        linarith
      rw [ha', hb']; ring_nf
    rw [hpoly] at hgreat
    exact hgreat.unique (isGreatest_isRoot_etaPoly (by omega)).1
  · have ha : hnPartA n = (n - 1) / 2 := by
      rw [hnPartA_eq, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    have hb : hnPartB n = (n + 1) / 4 := by
      rw [hnPartB_eq, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    have hc : hnPartC n = 0 := by rw [hnPartC_eq, ite_eq_right_iff.mpr (by omega)]
    rw [adjSpectralRadius_joinIndepMatchingGraph_eq ha hb hc,
      ite_eq_left_iff.mpr (by omega),
      adjSpectralRadius_joinIndepMatchingGraph_c_zero (by omega) (by omega)]
    have ha' : (((n - 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) - 1 := by
      have h : (((n - 1) / 2 : ℕ) : ℝ) * 2 + 1 = (n : ℝ) := by
        exact_mod_cast (by omega : (n - 1) / 2 * 2 + 1 = n)
      linarith
    have hb' : (((n + 1) / 4 : ℕ) : ℝ) * 4 = (n : ℝ) + 1 := by
      exact_mod_cast (by omega : (n + 1) / 4 * 4 = n + 1)
    have hmul : 1 + 8 * (((n - 1) / 2 : ℕ) : ℝ) * (((n + 1) / 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      nlinarith
    rw [hmul, Real.sqrt_sq (Nat.cast_nonneg n)]; ring

/-- `graphHn n` ($H_n$) is connected for all `2 ≤ n`. -/
theorem connected_graphHn {n : ℕ} (hn : 2 ≤ n) : (graphHn n).Connected := by
  rw [graphHn_def]
  have ha : 1 ≤ hnPartA n := by
    rw [hnPartA_eq]
    split_ifs <;> omega
  have hbc : 1 ≤ hnPartB n ∨ 1 ≤ hnPartC n := by
    rw [hnPartB_eq, hnPartC_eq]
    split_ifs <;> omega
  exact connected_joinIndepMatchingGraph ha hbc

/-- For `6 ≤ n`, `(n : ℝ) / 2 < fanFourSpectralBound n`. -/
theorem div_two_lt_fanFourSpectralBound {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) / 2 < fanFourSpectralBound n := by
  rw [fanFourSpectralBound_def]
  split_ifs with h2 h4
  · linarith
  · have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlt : (n : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 1) :=
      (Real.sqrt_sq hn_nn).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
    linarith
  · exact (isGreatest_isRoot_etaPoly (by omega)).2

/-- For `n % 4 ≠ 2`, `((n : ℝ) + 1) / 2 ≤ fanFourSpectralBound n`. -/
theorem one_add_div_two_le_fanFourSpectralBound_of_not_mod_four_eq_two {n : ℕ}
    (hmod : n % 4 ≠ 2) :
    ((n : ℝ) + 1) / 2 ≤ fanFourSpectralBound n := by
  rw [fanFourSpectralBound_def]
  split_ifs with h2 h4
  · exact le_rfl
  · have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hle : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 1) :=
      (Real.sqrt_sq hn_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    linarith
  · omega

private lemma degree_quad_lt_three (a b : ℝ) :
    (X ^ 2 + C a * X - C b : ℝ[X]).degree < ((3 : ℕ) : WithBot ℕ) := by
  refine (degree_sub_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (by decide)))
  refine (degree_add_le _ _).trans_lt (max_lt ((degree_X_pow_le 2).trans_lt (by decide)) ?_)
  exact ((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)).trans_lt (by decide)

/-- For `6 ≤ n`, `((n : ℝ) ^ 2 + 2 * n - 2) / 4 < (etaRoot n) ^ 2`. -/
theorem sq_gt_sub_two_div_four_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 2) / 4 < (etaRoot n) ^ 2 := by
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hnsq36 : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := mul_self_le_mul_self (by norm_num) hn6
    linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
  set A : ℝ := ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 2) / 4
  have hA_pos : 0 < A := by dsimp [A]; linarith
  set t : ℝ := Real.sqrt A
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hA_pos
  have ht_sq : t ^ 2 = A := Real.sq_sqrt hA_pos.le
  have heval : (etaPoly n).eval t < 0 := by
    rw [eval_etaPoly]
    have h1 : t ^ 3 - (n : ℝ) ^ 2 / 4 * t = ((n : ℝ) - 1) / 2 * t := by
      rw [show t ^ 3 = t * t ^ 2 by ring, ht_sq]; dsimp [A]; ring
    have h2 : -t ^ 2 + (n : ℝ) / 2 = -(((n : ℝ) ^ 2 - 2) / 4) := by rw [ht_sq]; dsimp [A]; ring
    have hdiff : (((n : ℝ) ^ 2 - 2) / 4) ^ 2 - (((n : ℝ) - 1) / 2 * t) ^ 2 =
        ((n : ℝ) * ((n : ℝ) - 6) + 6) / 16 := by rw [mul_pow, ht_sq]; dsimp [A]; ring
    have hpos_d : 0 < (n : ℝ) * ((n : ℝ) - 6) + 6 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (by linarith)) (by norm_num)
    have hsq_lt : (((n : ℝ) - 1) / 2 * t) ^ 2 < (((n : ℝ) ^ 2 - 2) / 4) ^ 2 := by linarith
    have hpos_r : 0 < ((n : ℝ) ^ 2 - 2) / 4 := by linarith
    have hlt_abs : ((n : ℝ) - 1) / 2 * t < ((n : ℝ) ^ 2 - 2) / 4 := by
      by_contra! hge
      have := mul_self_le_mul_self hpos_r.le hge
      linarith [show (((n : ℝ) - 1) / 2 * t) ^ 2 =
        (((n : ℝ) - 1) / 2 * t) * (((n : ℝ) - 1) / 2 * t) by ring,
        show (((n : ℝ) ^ 2 - 2) / 4) ^ 2 =
          (((n : ℝ) ^ 2 - 2) / 4) * (((n : ℝ) ^ 2 - 2) / 4) by ring]
    linarith [h1, h2]
  have hmon : (etaPoly n).Monic := by
    rw [etaPoly_def]
    have heq : (X ^ 3 - X ^ 2 - C ((n : ℝ) ^ 2 / 4) * X + C ((n : ℝ) / 2) : ℝ[X]) =
        X ^ 3 - (X ^ 2 + C ((n : ℝ) ^ 2 / 4) * X - C ((n : ℝ) / 2)) := by ring
    rw [heq]
    exact Polynomial.monic_X_pow_sub (degree_quad_lt_three _ _)
  have ht_lt : t < etaRoot n :=
    gt_of_isGreatest_isRoot_of_eval_neg (isGreatest_isRoot_etaPoly (by omega)).1 hmon heval
  have hsq : t ^ 2 < (etaRoot n) ^ 2 := pow_lt_pow_left₀ ht_lt ht_pos.le (by norm_num)
  rwa [ht_sq] at hsq

/-- Universal integer neighborhood-sum lower bound for `6 ≤ n`: if `fanFourSpectralBound n ≤ ρ`
and `ρ ^ 2 ≤ (m : ℝ)`, then `n * (n + 2) / 4 ≤ m`. Also at `n = 8`, `21 ≤ m`. -/
theorem nat_mul_add_two_div_four_le_of_fanFourSpectralBound_sq_le {n m : ℕ} (hn : 6 ≤ n)
    {ρ : ℝ} (hρ : fanFourSpectralBound n ≤ ρ) (hm : ρ ^ 2 ≤ (m : ℝ)) :
    n * (n + 2) / 4 ≤ m ∧ (n = 8 → 21 ≤ m) := by
  have hb_pos : 0 < fanFourSpectralBound n :=
    lt_trans (by positivity : (0 : ℝ) < (n : ℝ) / 2) (div_two_lt_fanFourSpectralBound hn)
  have hsq_le : (fanFourSpectralBound n) ^ 2 ≤ (m : ℝ) :=
    (pow_le_pow_left₀ hb_pos.le hρ 2).trans hm
  have h8 : n = 8 → 21 ≤ m := by
    intro rfl
    rw [fanFourSpectralBound_def] at hsq_le
    norm_num at hsq_le
    have hgt8 : (8 : ℝ) < Real.sqrt 65 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hsq65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    have hid8 : ((1 + Real.sqrt 65) / 2) ^ 2 =
        (1 + 2 * Real.sqrt 65 + Real.sqrt 65 ^ 2) / 4 := by ring
    have hgt : (20 : ℝ) < (m : ℝ) := by linarith
    have hlt_nat : 20 < m := by exact_mod_cast hgt
    omega
  refine ⟨?_, h8⟩
  by_cases hmod2 : n % 4 = 2
  · have hfb : fanFourSpectralBound n = etaRoot n := by
      rw [fanFourSpectralBound_def, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega)]
    rw [hfb] at hsq_le
    have hlt := (sq_gt_sub_two_div_four_of_six_le hn).trans_le hsq_le
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    have hprod_eq :
        (4 * k + 2) * (4 * k + 2 + 2) = 4 * (2 * (2 * k + 1) * (k + 1)) := by ring
    have hdiv : (4 * k + 2) * (4 * k + 2 + 2) / 4 = 2 * (2 * k + 1) * (k + 1) := by
      rw [hprod_eq, Nat.mul_div_cancel_left _ (by omega)]
    have hid_r : (((2 * (2 * k + 1) * (k + 1) * 4 : ℕ) : ℝ)) =
        ((4 * k + 2 : ℕ) : ℝ) ^ 2 + 2 * ((4 * k + 2 : ℕ) : ℝ) := by push_cast; ring
    have h4m : ((4 * m + 2 : ℕ) : ℝ) = 4 * (m : ℝ) + 2 := by push_cast; ring
    have hlt' : (((2 * (2 * k + 1) * (k + 1) * 4 : ℕ) : ℝ)) < ((4 * m + 2 : ℕ) : ℝ) := by
      rw [hid_r, h4m]; linarith
    have hlt_nat : 2 * (2 * k + 1) * (k + 1) * 4 < 4 * m + 2 := by exact_mod_cast hlt'
    rw [hdiv]; omega
  · have hle := one_add_div_two_le_fanFourSpectralBound_of_not_mod_four_eq_two hmod2
    have hsq_nn : (((n : ℝ) + 1) / 2) ^ 2 ≤ (m : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hle 2).trans hsq_le
    have hle4 : (n + 1) ^ 2 ≤ 4 * m := by
      exact_mod_cast (by linarith : ((n : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ))
    have hdiv : 4 * (n * (n + 2) / 4) ≤ (n + 1) ^ 2 := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h0 : (k + k) % 4 = 0 := by omega
        obtain ⟨q, hq⟩ : ∃ q, k + k = 4 * q := ⟨(k + k) / 4, by omega⟩
        rw [hq, show 4 * q * (4 * q + 2) = 4 * (q * (4 * q + 2)) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
        have hle_eq : 4 * (q * (4 * q + 2)) + 1 = (4 * q + 1) ^ 2 := by ring
        omega
      · have hprod : (2 * k + 1) * (2 * k + 1 + 2) = 3 + 4 * (k ^ 2 + 2 * k) := by ring
        have hd : (2 * k + 1) * (2 * k + 1 + 2) / 4 = k ^ 2 + 2 * k := by
          rw [hprod, Nat.add_mul_div_left _ _ (by omega)]; norm_num
        rw [hd]
        have hle_eq : 4 * (k ^ 2 + 2 * k) + 4 = (2 * k + 1 + 1) ^ 2 := by ring
        omega
    omega

private lemma eval_nonneg_of_ge_isGreatest {p : ℝ[X]} {η x : ℝ}
    (hgreat : IsGreatest {μ : ℝ | p.IsRoot μ} η) (hp : p.Monic) (hx : η ≤ x) :
    0 ≤ p.eval x := by
  by_contra! hneg
  have hlt : η < x := lt_of_le_of_ne hx fun heq ↦ by linarith [heq ▸ hgreat.1.eq_zero]
  exact absurd (gt_of_isGreatest_isRoot_of_eval_neg hgreat hp hneg) (not_lt.mpr hx)

private lemma joinCubicPoly_monic (a b : ℕ) : (joinCubicPoly a b).Monic := by
  rw [joinCubicPoly_def]
  have heq : (X ^ 3 - X ^ 2 - C ((a : ℝ) * (2 * (b : ℝ) + 1)) * X + C (a : ℝ) : ℝ[X]) =
      X ^ 3 - (X ^ 2 + C ((a : ℝ) * (2 * (b : ℝ) + 1)) * X - C (a : ℝ)) := by ring
  rw [heq]
  exact Polynomial.monic_X_pow_sub (degree_quad_lt_three _ _)

/-- `etaPoly n` is monic of degree `3`. -/
lemma etaPoly_monic (n : ℕ) : (etaPoly n).Monic := by
  rw [etaPoly_def]
  have heq : (X ^ 3 - X ^ 2 - C ((n : ℝ) ^ 2 / 4) * X + C ((n : ℝ) / 2) : ℝ[X]) =
      X ^ 3 - (X ^ 2 + C ((n : ℝ) ^ 2 / 4) * X - C ((n : ℝ) / 2)) := by ring
  rw [heq]
  exact Polynomial.monic_X_pow_sub (degree_quad_lt_three _ _)

/-- Rational lower bound `3.39 < etaRoot 6` (`fanFourSpectralBound 6`). -/
theorem three_three_nine_lt_etaRoot_six : (339 : ℝ) / 100 < etaRoot 6 := by
  have hev : (etaPoly 6).eval ((339 : ℝ) / 100) < 0 := by rw [eval_etaPoly]; norm_num
  exact gt_of_isGreatest_isRoot_of_eval_neg (isGreatest_isRoot_etaPoly (by omega)).1
    (etaPoly_monic 6) hev

private lemma sq_ge_of_le_natAbs (k : ℕ) (z : ℤ) (h : k ≤ Int.natAbs z) :
    ((k : ℝ) ^ 2) ≤ (z : ℝ) ^ 2 := by
  have hnat : (k : ℤ) ^ 2 ≤ (Int.natAbs z : ℤ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left h 2
  rw [Int.natAbs_sq] at hnat
  exact_mod_cast hnat

/-- Strict spectral maximality of `graphHn n` within `joinIndepMatchingGraph a b c`
(`a + 2b + c = n`, `c ∈ {0, 1}`): unless `(a, b, c) = (hnPartA n, hnPartB n, hnPartC n)`,
`(joinIndepMatchingGraph a b c).adjSpectralRadius < fanFourSpectralBound n`. -/
theorem adjSpectralRadius_joinIndepMatchingGraph_lt_fanFourSpectralBound {n a b c : ℕ}
    (hn : 6 ≤ n) (ha : 1 ≤ a) (hc : c = 0 ∨ c = 1) (hsum : a + 2 * b + c = n)
    (hne : (a, b, c) ≠ (hnPartA n, hnPartB n, hnPartC n)) :
    (joinIndepMatchingGraph a b c).adjSpectralRadius < fanFourSpectralBound n := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [adjSpectralRadius_joinIndepMatchingGraph_b_zero]
    have hac : (a : ℝ) + (c : ℝ) = n := by exact_mod_cast (by omega : a + c = n)
    have hident : 4 * ((a : ℝ) * (c : ℝ)) = ((a : ℝ) + (c : ℝ)) ^ 2 - ((a : ℝ) - (c : ℝ)) ^ 2 := by
      ring
    have hsq_nn : 0 ≤ ((a : ℝ) - (c : ℝ)) ^ 2 := sq_nonneg _
    have hprod : (a : ℝ) * (c : ℝ) ≤ ((n : ℝ) / 2) ^ 2 := by rw [hac] at hident; linarith
    have hle : Real.sqrt ((a : ℝ) * (c : ℝ)) ≤ (n : ℝ) / 2 :=
      (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    exact hle.trans_lt (div_two_lt_fanFourSpectralBound hn)
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  rcases hc with rfl | rfl
  · rw [adjSpectralRadius_joinIndepMatchingGraph_c_zero ha hb1]
    have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hn4 with h0 | h1 | h2 | h3
    · have ha_ne : a ≠ n / 2 := fun heq ↦ hne <| by
        have hA : hnPartA n = n / 2 := by
          rw [hnPartA_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        have hB : hnPartB n = n / 4 := by
          rw [hnPartB_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega)]
        have hC : hnPartC n = 0 := by rw [hnPartC_eq, ite_eq_right_iff.mpr (by omega)]
        rw [hA, hB, hC, heq, show b = n / 4 by omega]
      have hdiff_ne : (n : ℝ) - 2 * (a : ℝ) ≠ 0 := fun heq ↦ ha_ne <| by
        have : n = 2 * a := by exact_mod_cast (by linarith : (n : ℝ) = 2 * (a : ℝ))
        omega
      have h2b : (a : ℝ) + 2 * (b : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : a + 2 * b = n)
      have hid : 8 * (a : ℝ) * (b : ℝ) = (n : ℝ) ^ 2 - ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        rw [show 8 * (a : ℝ) * (b : ℝ) = 4 * (a : ℝ) * (2 * (b : ℝ)) by ring,
          show 2 * (b : ℝ) = (n : ℝ) - (a : ℝ) by linarith]
        ring
      have hsq : 0 < ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := sq_pos_of_ne_zero hdiff_ne
      have hprod : 8 * (a : ℝ) * (b : ℝ) < (n : ℝ) ^ 2 := by linarith
      have hfb : fanFourSpectralBound n = (1 + Real.sqrt ((n : ℝ) ^ 2 + 1)) / 2 := by
        rw [fanFourSpectralBound_def, ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]
      rw [hfb]
      linarith [Real.sqrt_lt_sqrt (by positivity : 0 ≤ 1 + 8 * (a : ℝ) * (b : ℝ))
        (by linarith : 1 + 8 * (a : ℝ) * (b : ℝ) < (n : ℝ) ^ 2 + 1)]
    · have ha_ne : a ≠ (n + 1) / 2 := fun heq ↦ hne <| by
        have hA : hnPartA n = (n + 1) / 2 := by rw [hnPartA_eq, ite_eq_left_iff.mpr (by omega)]
        have hB : hnPartB n = (n - 1) / 4 := by rw [hnPartB_eq, ite_eq_left_iff.mpr (by omega)]
        have hC : hnPartC n = 0 := by rw [hnPartC_eq, ite_eq_right_iff.mpr (by omega)]
        rw [hA, hB, hC, heq, show b = (n - 1) / 4 by omega]
      have ha_ne' : a ≠ (n - 1) / 2 := fun heq ↦ by omega
      have hdiff : 3 ≤ Int.natAbs ((n : ℤ) - 2 * (a : ℤ)) := by omega
      have hdiff_sq : (9 : ℝ) ≤ ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        have := sq_ge_of_le_natAbs 3 ((n : ℤ) - 2 * (a : ℤ)) hdiff
        norm_num at this; exact this
      have h2b : (a : ℝ) + 2 * (b : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : a + 2 * b = n)
      have hid : 8 * (a : ℝ) * (b : ℝ) = (n : ℝ) ^ 2 - ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        rw [show 8 * (a : ℝ) * (b : ℝ) = 4 * (a : ℝ) * (2 * (b : ℝ)) by ring,
          show 2 * (b : ℝ) = (n : ℝ) - (a : ℝ) by linarith]
        ring
      have hprod : 1 + 8 * (a : ℝ) * (b : ℝ) < (n : ℝ) ^ 2 := by linarith
      have hfb : fanFourSpectralBound n = ((n : ℝ) + 1) / 2 := by
        rw [fanFourSpectralBound_def, ite_eq_left_iff.mpr (by omega)]
      rw [hfb]
      have hlt : Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ)) < (n : ℝ) :=
        (Real.sqrt_lt_sqrt (by positivity) hprod).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))
      linarith
    · have hdiff : 2 ≤ Int.natAbs ((n : ℤ) - 2 * (a : ℤ)) := by omega
      have hdiff_sq : (4 : ℝ) ≤ ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        have := sq_ge_of_le_natAbs 2 ((n : ℤ) - 2 * (a : ℤ)) hdiff
        norm_num at this; exact this
      have h2b : (a : ℝ) + 2 * (b : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : a + 2 * b = n)
      have hid : 8 * (a : ℝ) * (b : ℝ) = (n : ℝ) ^ 2 - ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        rw [show 8 * (a : ℝ) * (b : ℝ) = 4 * (a : ℝ) * (2 * (b : ℝ)) by ring,
          show 2 * (b : ℝ) = (n : ℝ) - (a : ℝ) by linarith]
        ring
      have hprod : 1 + 8 * (a : ℝ) * (b : ℝ) ≤ (n : ℝ) ^ 2 - 3 := by linarith
      have hfb : fanFourSpectralBound n = etaRoot n := by
        rw [fanFourSpectralBound_def, ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)]
      rw [hfb]
      set r : ℝ := (1 + Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ))) / 2
      have hle_r : r ≤ (1 + Real.sqrt ((n : ℝ) ^ 2 - 3)) / 2 := by
        dsimp [r]; linarith [Real.sqrt_le_sqrt hprod]
      set r₀ : ℝ := (1 + Real.sqrt ((n : ℝ) ^ 2 - 3)) / 2
      have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
      have hnsq3 : 0 ≤ (n : ℝ) ^ 2 - 3 := by
        have := mul_self_le_mul_self (by norm_num) hn6
        linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
      have hr₀_sq : r₀ ^ 2 = r₀ + (n : ℝ) ^ 2 / 4 - 1 := by
        dsimp [r₀]; rw [div_pow, add_sq, Real.sq_sqrt hnsq3]; ring
      have hr₀_gt : (n : ℝ) / 2 < r₀ := by
        dsimp [r₀]
        have hsq_gt : ((n : ℝ) - 1) ^ 2 < (n : ℝ) ^ 2 - 3 := by
          linarith [show ((n : ℝ) ^ 2 - 3) - ((n : ℝ) - 1) ^ 2 = 2 * (n : ℝ) - 4 by ring]
        have hlt : (n : ℝ) - 1 < Real.sqrt ((n : ℝ) ^ 2 - 3) :=
          (Real.sqrt_sq (by linarith : 0 ≤ (n : ℝ) - 1)).symm.trans_lt
            (Real.sqrt_lt_sqrt (by positivity) hsq_gt)
        linarith
      have heval : (etaPoly n).eval r₀ < 0 := by
        rw [eval_etaPoly]
        have hid_ev : r₀ ^ 3 - r₀ ^ 2 - (n : ℝ) ^ 2 / 4 * r₀ + (n : ℝ) / 2 =
            r₀ * (r₀ ^ 2 - (r₀ + (n : ℝ) ^ 2 / 4 - 1)) + ((n : ℝ) / 2 - r₀) := by ring
        rw [hid_ev, hr₀_sq]; linarith
      have hr₀_lt := gt_of_isGreatest_isRoot_of_eval_neg
        (isGreatest_isRoot_etaPoly (by omega)).1 (etaPoly_monic n) heval
      exact hle_r.trans_lt hr₀_lt
    · have ha_ne : a ≠ (n - 1) / 2 := fun heq ↦ hne <| by
        have hA : hnPartA n = (n - 1) / 2 := by
          rw [hnPartA_eq, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        have hB : hnPartB n = (n + 1) / 4 := by
          rw [hnPartB_eq, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        have hC : hnPartC n = 0 := by rw [hnPartC_eq, ite_eq_right_iff.mpr (by omega)]
        rw [hA, hB, hC, heq, show b = (n + 1) / 4 by omega]
      have ha_ne' : a ≠ (n + 1) / 2 := fun heq ↦ by omega
      have hdiff : 3 ≤ Int.natAbs ((n : ℤ) - 2 * (a : ℤ)) := by omega
      have hdiff_sq : (9 : ℝ) ≤ ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        have := sq_ge_of_le_natAbs 3 ((n : ℤ) - 2 * (a : ℤ)) hdiff
        norm_num at this; exact this
      have h2b : (a : ℝ) + 2 * (b : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : a + 2 * b = n)
      have hid : 8 * (a : ℝ) * (b : ℝ) = (n : ℝ) ^ 2 - ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        rw [show 8 * (a : ℝ) * (b : ℝ) = 4 * (a : ℝ) * (2 * (b : ℝ)) by ring,
          show 2 * (b : ℝ) = (n : ℝ) - (a : ℝ) by linarith]
        ring
      have hprod : 1 + 8 * (a : ℝ) * (b : ℝ) < (n : ℝ) ^ 2 := by linarith
      have hfb : fanFourSpectralBound n = ((n : ℝ) + 1) / 2 := by
        rw [fanFourSpectralBound_def, ite_eq_left_iff.mpr (by omega)]
      rw [hfb]
      have hlt : Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ)) < (n : ℝ) :=
        (Real.sqrt_lt_sqrt (by positivity) hprod).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))
      linarith
  · have hgreat := isGreatest_isRoot_joinCubicPoly_adjSpectralRadius ha hb1
    have h2b1 : (a : ℝ) + (2 * (b : ℝ) + 1) = (n : ℝ) := by
      exact_mod_cast (by omega : a + 2 * b + 1 = n)
    have hid_ab : 4 * (a : ℝ) * (2 * (b : ℝ) + 1) =
        (n : ℝ) ^ 2 - ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
      rw [show 2 * (b : ℝ) + 1 = (n : ℝ) - (a : ℝ) by linarith]; ring
    by_cases hmod2 : n % 2 = 1
    · have hdiff : 1 ≤ Int.natAbs ((n : ℤ) - 2 * (a : ℤ)) := by omega
      have hdiff_sq : (1 : ℝ) ≤ ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
        simpa using sq_ge_of_le_natAbs 1 ((n : ℤ) - 2 * (a : ℤ)) hdiff
      have hprod : (a : ℝ) * (2 * (b : ℝ) + 1) ≤ ((n : ℝ) ^ 2 - 1) / 4 := by linarith
      have hfb : fanFourSpectralBound n = ((n : ℝ) + 1) / 2 := by
        rw [fanFourSpectralBound_def, ite_eq_left_iff.mpr (by omega)]
      rw [hfb]
      refine lt_of_isGreatest_isRoot_of_forall_ge_eval_pos hgreat fun x hx ↦ ?_
      rw [eval_joinCubicPoly]
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
      have hx_pos : 0 < x := by linarith
      have hfact : x * (x - 1) - ((n : ℝ) ^ 2 - 1) / 4 =
          (x - ((n : ℝ) + 1) / 2) * (x + ((n : ℝ) - 1) / 2) := by ring
      have hmul_nn : 0 ≤ (x - ((n : ℝ) + 1) / 2) * (x + ((n : ℝ) - 1) / 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hquad : (a : ℝ) * (2 * (b : ℝ) + 1) ≤ x * (x - 1) := by linarith
      have heval_eq : x ^ 3 - x ^ 2 - (a : ℝ) * (2 * (b : ℝ) + 1) * x + (a : ℝ) =
          x * (x * (x - 1) - (a : ℝ) * (2 * (b : ℝ) + 1)) + (a : ℝ) := by ring
      have hterm_nn : 0 ≤ x * (x * (x - 1) - (a : ℝ) * (2 * (b : ℝ) + 1)) :=
        mul_nonneg hx_pos.le (by linarith)
      linarith
    · by_cases hmod4 : n % 4 = 0
      · have hdiff : 1 ≤ Int.natAbs ((n : ℤ) - 2 * (a : ℤ)) := by omega
        have hdiff_sq : (1 : ℝ) ≤ ((n : ℝ) - 2 * (a : ℝ)) ^ 2 := by
          simpa using sq_ge_of_le_natAbs 1 ((n : ℤ) - 2 * (a : ℤ)) hdiff
        have hprod : (a : ℝ) * (2 * (b : ℝ) + 1) ≤ ((n : ℝ) ^ 2 - 1) / 4 := by linarith
        have hfb : fanFourSpectralBound n = (1 + Real.sqrt ((n : ℝ) ^ 2 + 1)) / 2 := by
          rw [fanFourSpectralBound_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega)]
        rw [hfb]
        set r₀ : ℝ := (1 + Real.sqrt ((n : ℝ) ^ 2 + 1)) / 2
        have hr₀_sq : r₀ ^ 2 - r₀ = (n : ℝ) ^ 2 / 4 := by
          dsimp [r₀]; rw [div_pow, add_sq, Real.sq_sqrt (by positivity)]; ring
        have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
        have hr₀_gt : 3 < r₀ := by
          dsimp [r₀]
          have hnsq36 : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by
            have := mul_self_le_mul_self (by norm_num) hn6
            linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
          have hgt6 : (6 : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 1) :=
            (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)).symm.trans_lt
              (Real.sqrt_lt_sqrt (by norm_num) (by linarith))
          linarith
        refine lt_of_isGreatest_isRoot_of_forall_ge_eval_pos hgreat fun x hx ↦ ?_
        rw [eval_joinCubicPoly]
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        have hfact : x ^ 2 - x - (r₀ ^ 2 - r₀) = (x - r₀) * (x + r₀ - 1) := by ring
        have hmul_nn : 0 ≤ (x - r₀) * (x + r₀ - 1) := mul_nonneg (by linarith) (by linarith)
        have hquad : (a : ℝ) * (2 * (b : ℝ) + 1) ≤ x ^ 2 - x := by linarith
        have heval_eq : x ^ 3 - x ^ 2 - (a : ℝ) * (2 * (b : ℝ) + 1) * x + (a : ℝ) =
            x * (x ^ 2 - x - (a : ℝ) * (2 * (b : ℝ) + 1)) + (a : ℝ) := by ring
        have hterm_nn : 0 ≤ x * (x ^ 2 - x - (a : ℝ) * (2 * (b : ℝ) + 1)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      · have hmod4_2 : n % 4 = 2 := by omega
        have hfb : fanFourSpectralBound n = etaRoot n := by
          rw [fanFourSpectralBound_def, ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega)]
        rw [hfb]
        have ha_ne : a ≠ n / 2 := fun heq ↦ hne <| by
          have hA : hnPartA n = n / 2 := by
            rw [hnPartA_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          have hB : hnPartB n = (n - 2) / 4 := by
            rw [hnPartB_eq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega)]
          have hC : hnPartC n = 1 := by rw [hnPartC_eq, ite_eq_left_iff.mpr (by omega)]
          rw [hA, hB, hC, heq, show b = (n - 2) / 4 by omega]
        set d : ℝ := (a : ℝ) - (n : ℝ) / 2
        have hn_half : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := by
          have h : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by exact_mod_cast (by omega : n / 2 * 2 = n)
          linarith
        have hd_abs : 1 ≤ |d| := by
          have hd_int : (a : ℤ) - (n / 2 : ℕ) ≠ 0 := by omega
          have h1 : (1 : ℤ) ≤ |(a : ℤ) - (n / 2 : ℕ)| := Int.one_le_abs hd_int
          have h1R : (1 : ℝ) ≤ |((a : ℝ) - ((n / 2 : ℕ) : ℝ))| := by exact_mod_cast h1
          rwa [← hn_half] at h1R
        have hgreat_eta := (isGreatest_isRoot_etaPoly (n := n) (by omega)).1
        have heta_gt3 : (3 : ℝ) < etaRoot n := by
          have := (isGreatest_isRoot_etaPoly (n := n) (by omega)).2
          have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        refine lt_of_isGreatest_isRoot_of_forall_ge_eval_pos hgreat fun x hx ↦ ?_
        have heta_nn : 0 ≤ (etaPoly n).eval x :=
          eval_nonneg_of_ge_isGreatest hgreat_eta (etaPoly_monic n) hx
        have hdiff_eq : (joinCubicPoly a b).eval x = (etaPoly n).eval x + d * (d * x + 1) := by
          rw [eval_joinCubicPoly, eval_etaPoly]
          have : 2 * (b : ℝ) + 1 = (n : ℝ) - (a : ℝ) := by linarith
          rw [this]; dsimp [d]; ring
        have hx_gt3 : 3 < x := lt_of_lt_of_le heta_gt3 hx
        have hpos_term : 0 < d * (d * x + 1) := by
          rcases le_or_gt 1 d with hdp | hdn
          · have hdx : x ≤ d * x := by
              simpa [one_mul] using mul_le_mul_of_nonneg_right hdp (by linarith : 0 ≤ x)
            exact mul_pos (by linarith) (by linarith)
          · have hdm : d ≤ -1 := by rcases le_abs.mp hd_abs with h | h <;> linarith
            have hdx : d * x ≤ -x := by
              simpa [neg_mul, one_mul] using mul_le_mul_of_nonneg_right hdm (by linarith : 0 ≤ x)
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith [hdiff_eq, heta_nn, hpos_term]

/-! ### 4. Finite 6- and 7-Vertex Collatz-Wielandt Spectral Upper Bounds -/

private lemma sum_fin_eq_list_sum : ∀ {m : ℕ} (f : Fin m → ℕ),
    (∑ j : Fin m, f j) = ((List.finRange m).map f).sum
  | 0, _ => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons,
      List.map_map, sum_fin_eq_list_sum (fun i : Fin m ↦ f i.succ)]
    rfl

private lemma adjSpectralRadius_lt_nat_div_of_forall_sum_lt {m : ℕ} (hm : 0 < m)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (z : Fin m → ℕ) (p q : ℕ) (hq : 0 < q)
    (hz : ∀ i, 0 < z i)
    (hrow : ∀ i, q * (∑ j : Fin m, if H.Adj i j then z j else 0) < p * z i) :
    H.adjSpectralRadius < (p : ℝ) / (q : ℝ) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  refine collatzWielandt_lt_of_forall_mulVec_lt
    (z := fun i ↦ (z i : ℝ)) (c := (p : ℝ) / (q : ℝ)) (fun i ↦ by exact_mod_cast hz i)
    fun i ↦ ?_
  rw [SimpleGraph.adjMatrix_mulVec_apply, div_mul_eq_mul_div, lt_div_iff₀' hqR]
  have hsum : (∑ j ∈ H.neighborFinset i, (z j : ℝ)) =
      (((∑ j : Fin m, if H.Adj i j then z j else 0 : ℕ)) : ℝ) := by
    rw [← Finset.sum_filter]
    push_cast
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [mem_neighborFinset]
  rw [hsum]
  exact_mod_cast hrow i

private def avoidEdge {m : ℕ} (E : List (Fin m × Fin m)) (i j : Fin m) : Bool :=
  E.any (fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))

private lemma avoidEdge_symm {m : ℕ} (E : List (Fin m × Fin m)) (i j : Fin m) :
    avoidEdge E i j = avoidEdge E j i := by
  dsimp [avoidEdge]
  congr 1; funext p; simp [Bool.or_comm]

private lemma adjSpectralRadius_lt_of_avoid {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm_pos : 0 < m)
    (hcard : Fintype.card V = m) (g : Fin m → V) (hg : Function.Injective g)
    (E : List (Fin m × Fin m)) (z : Fin m → ℕ) (p q : ℕ) (hq : 0 < q)
    (hz : ∀ i, 0 < z i)
    (hrow : ∀ i : Fin m,
      q * ((List.finRange m).map
        (fun j ↦ if i ≠ j ∧ avoidEdge E i j = false then z j else 0)).sum < p * z i)
    (havoid : ∀ e ∈ E, ¬ G.Adj (g e.1) (g e.2)) :
    G.adjSpectralRadius < (p : ℝ) / (q : ℝ) := by
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp [hcard]⟩
  let e : Fin m ≃ V := Equiv.ofBijective g hbij
  let H : SimpleGraph (Fin m) :=
    { Adj := fun i j ↦ i ≠ j ∧ avoidEdge E i j = false
      symm := ⟨fun _ _ ⟨hne, hb⟩ ↦ ⟨hne.symm, by rwa [avoidEdge_symm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let dH : DecidableRel H.Adj :=
    fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ avoidEdge E i j = false))
  let dG' : DecidableRel (G.comap g).Adj :=
    fun i j ↦ inferInstanceAs (Decidable (G.Adj (g i) (g j)))
  have hG_le : G.comap g ≤ H := fun i j hij ↦ by
    refine ⟨fun heq ↦ G.loopless.irrefl (g i) (heq ▸ hij), ?_⟩
    by_contra hne
    have htrue : avoidEdge E i j = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨ed, hedE, hed⟩ := List.any_eq_true.mp htrue
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hed
    rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact havoid ed hedE hij
    · exact havoid ed hedE hij.symm
  have hiso : G.comap g ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have heq_spec : (G.comap g).adjSpectralRadius = G.adjSpectralRadius :=
    Iso.adjSpectralRadius_eq hiso
  have hle_spec : (G.comap g).adjSpectralRadius ≤ H.adjSpectralRadius :=
    adjSpectralRadius_mono hG_le
  have hH_lt : H.adjSpectralRadius < (p : ℝ) / (q : ℝ) :=
    adjSpectralRadius_lt_nat_div_of_forall_sum_lt hm_pos H z p q hq hz fun i ↦ by
      rw [sum_fin_eq_list_sum]
      have hi := hrow i
      convert hi using 2
  linarith

/-- Spectral bound `< etaRoot 6` on a `6`-vertex graph whose neighborhood of `g 0` has a
triangle `{g 1, g 2, g 3}`, a non-triangle neighbor `g 4`, and a non-neighbor `g 5` missing
`g 2` and `g 3`. -/
theorem adjSpectralRadius_lt_etaRoot_six_of_avoid_triangle_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 6)
    (g : Fin 6 → V) (hg : Function.Injective g)
    (h05 : ¬ G.Adj (g 0) (g 5))
    (h14 : ¬ G.Adj (g 1) (g 4)) (h24 : ¬ G.Adj (g 2) (g 4)) (h34 : ¬ G.Adj (g 3) (g 4))
    (h25 : ¬ G.Adj (g 2) (g 5)) (h35 : ¬ G.Adj (g 3) (g 5)) :
    G.adjSpectralRadius < etaRoot 6 := by
  have hlt : G.adjSpectralRadius < ((339 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) := by
    refine adjSpectralRadius_lt_of_avoid (by omega) hcard g hg
      [(0, 5), (1, 4), (2, 4), (3, 4), (2, 5), (3, 5)]
      ![10, 10, 9, 9, 5, 5] 339 100 (by omega) (by decide) (by decide) ?_
    rintro ed hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  norm_num at hlt
  exact hlt.trans three_three_nine_lt_etaRoot_six

/-- Spectral bound `< etaRoot 6` on a `6`-vertex graph whose neighborhood of `g 0` has a
triangle `{g 1, g 2, g 3}` and two non-triangle neighbors `g 4, g 5`. -/
theorem adjSpectralRadius_lt_etaRoot_six_of_avoid_triangle_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 6)
    (g : Fin 6 → V) (hg : Function.Injective g)
    (h14 : ¬ G.Adj (g 1) (g 4)) (h24 : ¬ G.Adj (g 2) (g 4)) (h34 : ¬ G.Adj (g 3) (g 4))
    (h15 : ¬ G.Adj (g 1) (g 5)) (h25 : ¬ G.Adj (g 2) (g 5)) (h35 : ¬ G.Adj (g 3) (g 5)) :
    G.adjSpectralRadius < etaRoot 6 := by
  have hlt : G.adjSpectralRadius < ((339 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) := by
    refine adjSpectralRadius_lt_of_avoid (by omega) hcard g hg
      [(1, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5)]
      ![11, 9, 9, 9, 5, 5] 339 100 (by omega) (by decide) (by decide) ?_
    rintro ed hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  norm_num at hlt
  exact hlt.trans three_three_nine_lt_etaRoot_six

/-- Spectral bound `< 4` on a `7`-vertex graph whose neighborhood of `g 0` has a triangle
`{g 1, g 2, g 3}`, two non-triangle neighbors `g 4, g 5`, and a non-neighbor `g 6` missing
`g 2` and `g 3`. -/
theorem adjSpectralRadius_lt_four_of_avoid_triangle_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    (g : Fin 7 → V) (hg : Function.Injective g)
    (h06 : ¬ G.Adj (g 0) (g 6))
    (h14 : ¬ G.Adj (g 1) (g 4)) (h24 : ¬ G.Adj (g 2) (g 4)) (h34 : ¬ G.Adj (g 3) (g 4))
    (h15 : ¬ G.Adj (g 1) (g 5)) (h25 : ¬ G.Adj (g 2) (g 5)) (h35 : ¬ G.Adj (g 3) (g 5))
    (h26 : ¬ G.Adj (g 2) (g 6)) (h36 : ¬ G.Adj (g 3) (g 6)) :
    G.adjSpectralRadius < 4 := by
  have hlt : G.adjSpectralRadius < ((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    refine adjSpectralRadius_lt_of_avoid (by omega) hcard g hg
      [(0, 6), (1, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5), (2, 6), (3, 6)]
      ![10, 8, 7, 7, 7, 7, 6] 4 1 (by omega) (by decide) (by decide) ?_
    rintro ed hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simpa using hlt

/-- Spectral bound `< 4` on a `7`-vertex graph whose neighborhood of `g 0` has a triangle
`{g 1, g 2, g 3}` and three non-triangle neighbors `g 4, g 5, g 6` with `¬ G.Adj (g 5) (g 6)`. -/
theorem adjSpectralRadius_lt_four_of_avoid_triangle_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    (g : Fin 7 → V) (hg : Function.Injective g)
    (h14 : ¬ G.Adj (g 1) (g 4)) (h24 : ¬ G.Adj (g 2) (g 4)) (h34 : ¬ G.Adj (g 3) (g 4))
    (h15 : ¬ G.Adj (g 1) (g 5)) (h25 : ¬ G.Adj (g 2) (g 5)) (h35 : ¬ G.Adj (g 3) (g 5))
    (h16 : ¬ G.Adj (g 1) (g 6)) (h26 : ¬ G.Adj (g 2) (g 6)) (h36 : ¬ G.Adj (g 3) (g 6))
    (h56 : ¬ G.Adj (g 5) (g 6)) :
    G.adjSpectralRadius < 4 := by
  have hlt : G.adjSpectralRadius < ((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    refine adjSpectralRadius_lt_of_avoid (by omega) hcard g hg
      [(1, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5), (1, 6), (2, 6), (3, 6), (5, 6)]
      ![10, 7, 7, 7, 7, 5, 5] 4 1 (by omega) (by decide) (by decide) ?_
    rintro ed hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simpa using hlt

/-- Spectral bound `< 4` on a `7`-vertex graph whose neighborhood of `g 0` partitions into two
disjoint triangles `{g 1, g 2, g 3}` and `{g 4, g 5, g 6}`. -/
theorem adjSpectralRadius_lt_four_of_avoid_two_triangles {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    (g : Fin 7 → V) (hg : Function.Injective g)
    (h14 : ¬ G.Adj (g 1) (g 4)) (h24 : ¬ G.Adj (g 2) (g 4)) (h34 : ¬ G.Adj (g 3) (g 4))
    (h15 : ¬ G.Adj (g 1) (g 5)) (h25 : ¬ G.Adj (g 2) (g 5)) (h35 : ¬ G.Adj (g 3) (g 5))
    (h16 : ¬ G.Adj (g 1) (g 6)) (h26 : ¬ G.Adj (g 2) (g 6)) (h36 : ¬ G.Adj (g 3) (g 6)) :
    G.adjSpectralRadius < 4 := by
  have hlt : G.adjSpectralRadius < ((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    refine adjSpectralRadius_lt_of_avoid (by omega) hcard g hg
      [(1, 4), (2, 4), (3, 4), (1, 5), (2, 5), (3, 5), (1, 6), (2, 6), (3, 6)]
      ![10, 6, 6, 6, 6, 6, 6] 4 1 (by omega) (by decide) (by decide) ?_
    rintro ed hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simpa using hlt

/-! ### 5. Join-Matching Supergraph Decomposition -/

section JoinDecomposition

open Finset

private def insertPairMatchingEquiv {V : Type*} [DecidableEq V] {B : Finset V} {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (hxy_ne : x ≠ y) {b' c : ℕ}
    (eB' : ↥((B.erase x).erase y) ≃ (Fin b' × Fin 2) ⊕ Fin c) :
    ↥B ≃ (Fin (b' + 1) × Fin 2) ⊕ Fin c :=
  have hx_nB' : x ∉ (B.erase x).erase y :=
    fun h ↦ absurd rfl (mem_erase.mp (mem_of_mem_erase h)).1
  have hy_nB' : y ∉ (B.erase x).erase y := fun h ↦ absurd rfl (mem_erase.mp h).1
  let toFun : ↥B → (Fin (b' + 1) × Fin 2) ⊕ Fin c := fun ⟨z, hz⟩ ↦
    if hzx : z = x then Sum.inl (Fin.last b', 0)
    else if hzy : z = y then Sum.inl (Fin.last b', 1)
    else match eB' ⟨z, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩⟩ with
      | .inl (i, p) => Sum.inl (i.castSucc, p)
      | .inr r => Sum.inr r
  let invFun : (Fin (b' + 1) × Fin 2) ⊕ Fin c → ↥B
    | .inl (i, p) =>
      if hi : i.1 < b' then
        let z' := eB'.symm (Sum.inl (⟨i.1, hi⟩, p))
        ⟨z'.1, mem_of_mem_erase (mem_of_mem_erase z'.2)⟩
      else if p = 0 then ⟨x, hx⟩ else ⟨y, hy⟩
    | .inr r =>
      let z' := eB'.symm (Sum.inr r)
      ⟨z'.1, mem_of_mem_erase (mem_of_mem_erase z'.2)⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun ⟨z, hz⟩ ↦ by
      dsimp [toFun, invFun]
      by_cases hzx : z = x
      · simp [hzx]
      · by_cases hzy : z = y
        · simp [hzy, hxy_ne.symm]
        · split_ifs
          rcases heq : eB' ⟨z, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩⟩ with ⟨i, p⟩ | r
          · simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta]
            have hsym : eB'.symm (Sum.inl (i, p)) =
                ⟨z, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩⟩ := by
              rw [← heq, Equiv.symm_apply_apply]
            exact Subtype.ext (congrArg (fun t : ↥((B.erase x).erase y) ↦ t.1) hsym)
          · simp only
            have hsym : eB'.symm (Sum.inr r) =
                ⟨z, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩⟩ := by
              rw [← heq, Equiv.symm_apply_apply]
            exact Subtype.ext (congrArg (fun t : ↥((B.erase x).erase y) ↦ t.1) hsym)
    right_inv := fun w ↦ by
      rcases w with ⟨i, p⟩ | r
      · dsimp [toFun, invFun]
        by_cases hi : i.1 < b'
        · simp only [hi, ↓reduceDIte]
          set z' := eB'.symm (Sum.inl (⟨i.1, hi⟩, p))
          have hzx : z'.1 ≠ x := fun h ↦ hx_nB' (by have hz2 := z'.2; rw [h] at hz2; exact hz2)
          have hzy : z'.1 ≠ y := fun h ↦ hy_nB' (by have hz2 := z'.2; rw [h] at hz2; exact hz2)
          split_ifs with h1
          · exact absurd h1 hzx
          · have he : eB' ⟨z'.1, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx,
                mem_of_mem_erase (mem_of_mem_erase z'.2)⟩⟩⟩ = Sum.inl (⟨i.1, hi⟩, p) := by
              change eB' z' = Sum.inl (⟨i.1, hi⟩, p); exact eB'.apply_symm_apply _
            rw [he]
            exact congrArg Sum.inl (Prod.ext (Fin.ext rfl) rfl)
        · have hil : i = Fin.last b' :=
            Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          simp only [hi, ↓reduceDIte]
          fin_cases p <;> simp [hil, hxy_ne.symm]
      · dsimp [toFun, invFun]
        set z' := eB'.symm (Sum.inr r)
        have hzx : z'.1 ≠ x := fun h ↦ hx_nB' (by have hz2 := z'.2; rw [h] at hz2; exact hz2)
        have hzy : z'.1 ≠ y := fun h ↦ hy_nB' (by have hz2 := z'.2; rw [h] at hz2; exact hz2)
        split_ifs with h1
        · exact absurd h1 hzx
        · have he : eB' ⟨z'.1, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx,
              mem_of_mem_erase (mem_of_mem_erase z'.2)⟩⟩⟩ = Sum.inr r := by
            change eB' z' = Sum.inr r; exact eB'.apply_symm_apply _
          rw [he] }

private lemma insertPairMatchingEquiv_left {V : Type*} [DecidableEq V] {B : Finset V} {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (hxy_ne : x ≠ y) {b' c : ℕ}
    (eB' : ↥((B.erase x).erase y) ≃ (Fin b' × Fin 2) ⊕ Fin c) :
    insertPairMatchingEquiv hx hy hxy_ne eB' ⟨x, hx⟩ = Sum.inl (Fin.last b', 0) := by
  change (if _ : x = x then _ else _) = _; simp

private lemma insertPairMatchingEquiv_right {V : Type*} [DecidableEq V] {B : Finset V} {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (hxy_ne : x ≠ y) {b' c : ℕ}
    (eB' : ↥((B.erase x).erase y) ≃ (Fin b' × Fin 2) ⊕ Fin c) :
    insertPairMatchingEquiv hx hy hxy_ne eB' ⟨y, hy⟩ = Sum.inl (Fin.last b', 1) := by
  change (if _ : y = x then _ else if _ : y = y then _ else _) = _
  simp [hxy_ne.symm]

private lemma insertPairMatchingEquiv_other {V : Type*} [DecidableEq V] {B : Finset V} {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (hxy_ne : x ≠ y) {b' c : ℕ}
    (eB' : ↥((B.erase x).erase y) ≃ (Fin b' × Fin 2) ⊕ Fin c)
    {z : V} (hz : z ∈ B) (hzx : z ≠ x) (hzy : z ≠ y) :
    insertPairMatchingEquiv hx hy hxy_ne eB' ⟨z, hz⟩ =
      match eB' ⟨z, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩⟩ with
      | .inl (i, p) => Sum.inl (i.castSucc, p)
      | .inr r => Sum.inr r := by
  change (if _ : z = x then _ else if _ : z = y then _ else _) = _
  split_ifs with h1
  · exact absurd h1 hzx
  · rfl

private lemma matching_decomposition_of_degIn_le_one {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ m : ℕ, ∀ B : Finset V, B.card = m → (∀ z ∈ B, degIn G B z ≤ 1) →
      ∃ (b c : ℕ) (eB : B ≃ (Fin b × Fin 2) ⊕ Fin c),
        (c = 0 ∨ c = 1) ∧ 2 * b + c = B.card ∧
          ∀ z₁ z₂ : B, G.Adj z₁.1 z₂.1 →
            ((disjointCopies b (⊤ : SimpleGraph (Fin 2))) ⊕g (⊥ : SimpleGraph (Fin c))).Adj
              (eB z₁) (eB z₂) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro B hBm hdeg
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hBe : B = ∅ := card_eq_zero.mp hBm
      subst hBe
      refine ⟨0, 0, Equiv.equivOfIsEmpty _ _, Or.inl rfl, by simp, fun z₁ _ ↦ ?_⟩
      exact False.elim (notMem_empty z₁.1 z₁.2)
    · by_cases h1 : ∃ x ∈ B, degIn G B x = 1
      · obtain ⟨x, hx, hdx⟩ := h1
        obtain ⟨y, hy_eq⟩ := card_eq_one.mp (degIn_apply G B x ▸ hdx)
        obtain ⟨hy, hxy⟩ := mem_filter.mp (hy_eq ▸ mem_singleton_self y)
        have hxy_ne : x ≠ y := hxy.ne
        let B' := (B.erase x).erase y
        have hy_ex : y ∈ B.erase x := mem_erase.mpr ⟨hxy_ne.symm, hy⟩
        have hB2 : 1 < B.card := one_lt_card.mpr ⟨x, hx, y, hy, hxy_ne⟩
        have hB'card : B'.card + 2 = B.card := by
          rw [card_erase_of_mem hy_ex, card_erase_of_mem hx]; omega
        have hB'lt : B'.card < m := by omega
        have hdeg' : ∀ z ∈ B', degIn G B' z ≤ 1 := fun z hz ↦
          (degIn_mono G ((erase_subset _ _).trans (erase_subset _ _)) z).trans
            (hdeg z (mem_of_mem_erase (mem_of_mem_erase hz)))
        obtain ⟨b', c, eB', hc, hcard', hadj'⟩ := ih B'.card hB'lt B' rfl hdeg'
        let eB := insertPairMatchingEquiv hx hy hxy_ne eB'
        have h_only_y : ∀ z ∈ B, G.Adj x z → z = y := fun z hz hxz ↦
          mem_singleton.mp (hy_eq ▸ mem_filter.mpr ⟨hz, hxz⟩)
        have h_only_x : ∀ z ∈ B, G.Adj y z → z = x := fun z hz hyz ↦ by
          have hy_deg := hdeg y hy
          have hsub : ({x, z} : Finset V) ⊆ B.filter (G.Adj y) := fun t ht ↦ by
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact mem_filter.mpr ⟨hx, hxy.symm⟩
            · exact mem_filter.mpr ⟨hz, hyz⟩
          by_contra hne
          have h2 : 2 ≤ (B.filter (G.Adj y)).card := by
            simpa [card_pair (Ne.symm hne)] using card_le_card hsub
          rw [← degIn_apply] at h2; omega
        refine ⟨b' + 1, c, eB, hc, by omega, fun z₁ z₂ h12 ↦ ?_⟩
        rcases z₁ with ⟨u₁, hu₁⟩; rcases z₂ with ⟨u₂, hu₂⟩
        by_cases h1x : u₁ = x
        · subst h1x; obtain rfl := h_only_y u₂ hu₂ h12
          rw [show (⟨u₁, hu₁⟩ : ↥B) = ⟨u₁, hx⟩ from rfl,
            show (⟨u₂, hu₂⟩ : ↥B) = ⟨u₂, hy⟩ from rfl]
          dsimp [eB]
          rw [insertPairMatchingEquiv_left, insertPairMatchingEquiv_right]
          simp
        · by_cases h1y : u₁ = y
          · subst h1y; obtain rfl := h_only_x u₂ hu₂ h12
            rw [show (⟨u₁, hu₁⟩ : ↥B) = ⟨u₁, hy⟩ from rfl,
              show (⟨u₂, hu₂⟩ : ↥B) = ⟨u₂, hx⟩ from rfl]
            dsimp [eB]
            rw [insertPairMatchingEquiv_right, insertPairMatchingEquiv_left]
            simp
          · by_cases h2x : u₂ = x
            · subst h2x; exact absurd (h_only_y u₁ hu₁ h12.symm) h1y
            · by_cases h2y : u₂ = y
              · subst h2y; exact absurd (h_only_x u₁ hu₁ h12.symm) h1x
              · dsimp [eB]
                rw [insertPairMatchingEquiv_other hx hy hxy_ne eB' hu₁ h1x h1y,
                  insertPairMatchingEquiv_other hx hy hxy_ne eB' hu₂ h2x h2y]
                have h_e := hadj' ⟨u₁, mem_erase.mpr ⟨h1y, mem_erase.mpr ⟨h1x, hu₁⟩⟩⟩
                  ⟨u₂, mem_erase.mpr ⟨h2y, mem_erase.mpr ⟨h2x, hu₂⟩⟩⟩ h12
                rcases h_a : eB' ⟨u₁, mem_erase.mpr ⟨h1y, mem_erase.mpr ⟨h1x, hu₁⟩⟩⟩ with
                    ⟨i₁, p₁⟩ | r₁ <;>
                  rcases h_b : eB' ⟨u₂, mem_erase.mpr ⟨h2y, mem_erase.mpr ⟨h2x, hu₂⟩⟩⟩ with
                    ⟨i₂, p₂⟩ | r₂ <;>
                  rw [h_a, h_b] at h_e
                · simp only [sum_adj, disjointCopies_adj, top_adj, ne_eq] at h_e ⊢
                  exact ⟨Fin.ext (by simp [h_e.1]), h_e.2⟩
                · simp at h_e
                · simp at h_e
                · simp at h_e
      · have h0 : ∀ x ∈ B, degIn G B x = 0 := fun x hx ↦
          Nat.eq_zero_of_not_pos fun hpos ↦ h1 ⟨x, hx, by have := hdeg x hx; omega⟩
        have hno_adj : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ¬ G.Adj z₁ z₂ := fun z₁ hz₁ z₂ hz₂ hadj ↦ by
          have hpos : 0 < (B.filter (G.Adj z₁)).card :=
            card_pos.mpr ⟨z₂, mem_filter.mpr ⟨hz₂, hadj⟩⟩
          rw [← degIn_apply, h0 z₁ hz₁] at hpos
          omega
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
        · have hB1 : B.card = 1 := hBm.trans hm1.symm
          obtain ⟨x, rfl⟩ := card_eq_one.mp hB1
          refine ⟨0, 1,
            { toFun := fun _ ↦ Sum.inr 0
              invFun := fun | .inl p => Fin.elim0 p.1 | .inr _ => ⟨x, mem_singleton_self x⟩
              left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (mem_singleton.mp hz).symm
              right_inv := fun
                | .inl p => Fin.elim0 p.1
                | .inr r => congrArg Sum.inr (Fin.ext (by omega)) },
            Or.inr rfl, by simp, fun z₁ z₂ hadj ↦ absurd hadj (hno_adj z₁.1 z₁.2 z₂.1 z₂.2)⟩
        · obtain ⟨x, hx, y, hy, hxy_ne⟩ := one_lt_card.mp (by omega : 1 < B.card)
          let B' := (B.erase x).erase y
          have hy_ex : y ∈ B.erase x := mem_erase.mpr ⟨hxy_ne.symm, hy⟩
          have hB2 : 1 < B.card := one_lt_card.mpr ⟨x, hx, y, hy, hxy_ne⟩
          have hB'card : B'.card + 2 = B.card := by
            rw [card_erase_of_mem hy_ex, card_erase_of_mem hx]; omega
          have hB'lt : B'.card < m := by omega
          have hdeg' : ∀ z ∈ B', degIn G B' z ≤ 1 := fun z hz ↦
            (degIn_mono G ((erase_subset _ _).trans (erase_subset _ _)) z).trans
              (hdeg z (mem_of_mem_erase (mem_of_mem_erase hz)))
          obtain ⟨b', c, eB', hc, hcard', _⟩ := ih B'.card hB'lt B' rfl hdeg'
          exact ⟨b' + 1, c, insertPairMatchingEquiv hx hy hxy_ne eB', hc, by omega,
            fun z₁ z₂ hadj ↦ absurd hadj (hno_adj z₁.1 z₁.2 z₂.1 z₂.2)⟩

/-- If `V` partitions into an independent set `A` and a subset `B` with maximum induced degree
at most `1`, then `G` is a spanning subgraph of a graph isomorphic to
`joinIndepMatchingGraph A.card b c` with `c ∈ {0, 1}` and `A.card + 2 * b + c = Fintype.card V`. -/
theorem exists_supergraph_joinIndepMatchingGraph_of_parts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = univ)
    (hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hdeg : ∀ z ∈ B, degIn G B z ≤ 1) :
    ∃ (b c : ℕ) (J : SimpleGraph V),
      (c = 0 ∨ c = 1) ∧ A.card + 2 * b + c = Fintype.card V ∧ G ≤ J ∧
        Nonempty (J ≃g joinIndepMatchingGraph A.card b c) := by
  obtain ⟨b, c, eB, hc, hcardB, hadjB⟩ := matching_decomposition_of_degIn_le_one G B.card B rfl hdeg
  have hcard_tot : A.card + B.card = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, huniv, card_univ]
  have eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  have hmem_or : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ mem_union.mp (huniv ▸ mem_univ v)
  let eAB : V ≃ A ⊕ B :=
    { toFun := fun v ↦ if hv : v ∈ A then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, (hmem_or v).resolve_left hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := fun s ↦ by
        rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hvA : v ∉ A := fun h ↦ disjoint_left.mp hdisj h hv
          simp [hvA] }
  let e : V ≃ Fin A.card ⊕ ((Fin b × Fin 2) ⊕ Fin c) := eAB.trans (Equiv.sumCongr eA eB)
  let J : SimpleGraph V := (joinIndepMatchingGraph A.card b c).comap e
  have hGJ : G ≤ J := fun v₁ v₂ h12 ↦ by
    change (joinIndepMatchingGraph A.card b c).Adj (e v₁) (e v₂)
    dsimp [e, eAB]
    by_cases h1 : v₁ ∈ A <;> by_cases h2 : v₂ ∈ A
    · exact absurd h12 (hind v₁ h1 v₂ h2)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, ↓reduceDIte, h2, Equiv.sumCongr_apply, Sum.map_inr,
        joinIndepMatchingGraph_adj_inr_inr]
      exact hadjB ⟨v₁, (hmem_or v₁).resolve_left h1⟩ ⟨v₂, (hmem_or v₂).resolve_left h2⟩ h12
  exact ⟨b, c, J, hc, by omega, hGJ, ⟨{ toEquiv := e, map_rel_iff' := Iff.rfl }⟩⟩

/-- Parameter equality induces a graph isomorphism between `joinIndepMatchingGraph`s. -/
def joinIndepMatchingGraph_iso_of_eq {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    joinIndepMatchingGraph a₁ b₁ c₁ ≃g joinIndepMatchingGraph a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; exact SimpleGraph.Iso.refl

end JoinDecomposition

end Papers.arxiv_2406_17820

end
