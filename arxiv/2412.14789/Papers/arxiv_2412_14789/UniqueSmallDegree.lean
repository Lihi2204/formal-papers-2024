module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Yi-Zheng Fan, Yi Wang, Wenyan
   Wang, "On the Spread of Graph-Related Matrices", arXiv:2412.14789,
   https://arxiv.org/abs/2412.14789. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14789.VertexSets

/-!
# Unique Small-Degree Vertex for Connected $A_\alpha$-Spread Maximizers

This module proves that every sufficiently large connected maximizer `G` of the generalized
$A_\alpha$-spread objective
$\lambda_1^{(\alpha)}(G) - \beta \cdot \lambda_n^{(\gamma)}(G)$ possesses a unique vertex of
sublinear degree $o(n)$ (and all remaining vertices have degree $\Omega(n)$) in Lean with standard
axioms, formalizing Lemma 3.10 (`\label{lem:unique-vetex-o(n)-for-Aalpha}`, lines 550–646) of Lele
Liu, Yi-Zheng Fan, Yi Wang, and Wenyan Wang, *On the Spread of Graph-Related Matrices*
(`arXiv:2412.14789`):

1. **Small-degree vertex set API (`smallDegFinset`)**:
   definition, membership characterization, complement degree lower bound, monotonicity, and the
   $O(1)$ cardinality bounds `card_smallDegFinset_lt_div` and `card_smallDegFinset_le_two_mul`.
2. **Spectral upper bound on $\lambda_1^{(\alpha)}(G)$**:
   quadratic-form bound `sum_edgeAlphaTerm_subset_le` on the induced subgraph $G[U]$ and
   `maxAlphaEig_le_card_sub_card_smallDegFinset` bounding $\lambda_1^{(\alpha)}(G)$ above by
   $n - |M| - 1 + 12 |M| c$.
3. **Eliminating $|M| \ge 2$**:
   edgewise signless-Laplacian lower bound `mul_add_sq_le_minAlphaEig_of_adj`, the lower bound
   `minAlphaEig_gt_of_card_smallDegFinset_eq_two` ($\lambda_n^{(\gamma)}(G) > \gamma^2(1-\gamma)/12$
   when $|M| = 2$), and the explicit threshold constant `smallDegConst`.
4. **Unique small-degree vertex theorems**:
   `card_smallDegFinset_eq_one_of_le_smallDegConst`, `exists_threshold_card_smallDegFinset_eq_one`,
   `exists_unique_small_degree_vertex`, and the uniform $o(n)$ separation theorem
   `exists_unique_vertex_degree_o_n`.

## Main declarations

- **Small-degree vertex finset (`Papers.arxiv_2412_14789`)**:
  `smallDegFinset`, `smallDegFinset_def`, `mem_smallDegFinset_iff`,
  `le_degree_of_not_mem_smallDegFinset`, `smallDegFinset_mono`, `card_smallDegFinset_lt_div`,
  `card_smallDegFinset_le_two_mul`.
- **Spectral bounds (`Papers.arxiv_2412_14789`)**:
  `sum_edgeAlphaTerm_subset_le`, `maxAlphaEig_le_card_sub_card_smallDegFinset`,
  `mul_add_sq_le_minAlphaEig_of_adj`, `minAlphaEig_gt_of_card_smallDegFinset_eq_two`.
- **Unique small-degree vertex (`Papers.arxiv_2412_14789`)**:
  `smallDegConst`, `smallDegConst_def`, `smallDegConst_pos`,
  `card_smallDegFinset_eq_one_of_le_smallDegConst`,
  `exists_threshold_card_smallDegFinset_eq_one`, `exists_unique_small_degree_vertex`,
  `exists_unique_vertex_degree_o_n`.

## Source correspondence

Corresponds to `On_the_spread_of_graph-related_matrices.tex`
(`arXiv:2412.14789`, Section 3.2, lines 550–646):
- `\label{lem:unique-vetex-o(n)-for-Aalpha}`:
  `card_smallDegFinset_lt_div`, `card_smallDegFinset_le_two_mul`,
  `maxAlphaEig_le_card_sub_card_smallDegFinset`, `minAlphaEig_gt_of_card_smallDegFinset_eq_two`,
  `card_smallDegFinset_eq_one_of_le_smallDegConst`, `exists_threshold_card_smallDegFinset_eq_one`,
  `exists_unique_small_degree_vertex`, `exists_unique_vertex_degree_o_n`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2412_14789

/-! ### 1. Small-Degree Vertex Set API and $O(1)$ Cardinality Bound -/

section SmallDegFinsetAPI

variable {V : Type*} [Fintype V]

/-- The finset `M` of vertices in `G` whose degree is strictly below `c * |V|`. -/
noncomputable def smallDegFinset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : Finset V :=
  Finset.univ.filter fun v ↦ (G.degree v : ℝ) < c * (Fintype.card V : ℝ)

/-- Definitional expansion of `smallDegFinset`. -/
theorem smallDegFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    smallDegFinset G c =
      Finset.univ.filter fun v ↦ (G.degree v : ℝ) < c * (Fintype.card V : ℝ) :=
  rfl

/-- Membership characterization for `smallDegFinset`. -/
@[simp, grind =]
theorem mem_smallDegFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} {v : V} :
    v ∈ smallDegFinset G c ↔ (G.degree v : ℝ) < c * (Fintype.card V : ℝ) := by
  simp [smallDegFinset]

/-- Every vertex outside `smallDegFinset G c` has degree at least `c * |V|`. -/
theorem le_degree_of_not_mem_smallDegFinset {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ}
    {v : V} (hv : v ∉ smallDegFinset G c) :
    c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) :=
  not_lt.mp (hv ∘ mem_smallDegFinset_iff.mpr)

/-- Monotonicity of `smallDegFinset G c` with respect to the threshold parameter `c`. -/
theorem smallDegFinset_mono (G : SimpleGraph V) [DecidableRel G.Adj] {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    smallDegFinset G c₁ ⊆ smallDegFinset G c₂ := by
  intro v hv
  rw [mem_smallDegFinset_iff] at hv ⊢
  exact hv.trans_le (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

end SmallDegFinsetAPI

section SmallDegCardBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quantitative $O(1)$ upper bound on `#(smallDegFinset G c)` for any `c < 1` on a connected
maximizer `G`. -/
theorem card_smallDegFinset_lt_div {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ)
    (hβγ1 : β * γ ≤ 1) (hmax : IsConnectedMaximizer G α β γ) {c : ℝ} (hc : c < 1) :
    ((smallDegFinset G c).card : ℝ) < ((3 - α + 2 * β) / (1 - α)) / (1 - c) := by
  have : Nonempty V := hmax.1.nonempty
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
  let M : Finset V := smallDegFinset G c
  have hdeg_sum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsplit :
      (∑ v ∈ Finset.univ \ M, (G.degree v : ℝ)) + (∑ v ∈ M, (G.degree v : ℝ)) =
        ∑ v : V, (G.degree v : ℝ) :=
    Finset.sum_sdiff (s₁ := M) (s₂ := Finset.univ) (Finset.subset_univ M)
      (f := fun v ↦ (G.degree v : ℝ))
  have hM_sum : ∑ v ∈ M, (G.degree v : ℝ) ≤ (M.card : ℝ) * (c * n) := by
    calc ∑ v ∈ M, (G.degree v : ℝ)
        ≤ ∑ _v ∈ M, c * n :=
            Finset.sum_le_sum fun v hv ↦ (mem_smallDegFinset_iff.mp hv).le
      _ = (M.card : ℝ) * (c * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcompl_card : ((Finset.univ \ M).card : ℝ) = n - (M.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ M)]
  have hcompl_sum : ∑ v ∈ Finset.univ \ M, (G.degree v : ℝ) ≤ (n - (M.card : ℝ)) * n := by
    calc ∑ v ∈ Finset.univ \ M, (G.degree v : ℝ)
        ≤ ∑ _v ∈ Finset.univ \ M, n :=
            Finset.sum_le_sum fun v _ ↦ (Nat.cast_lt.mpr (G.degree_lt_card_verts v)).le
      _ = (n - (M.card : ℝ)) * n := by rw [Finset.sum_const, nsmul_eq_mul, hcompl_card]
  have h2e_le : 2 * (G.edgeFinset.card : ℝ) ≤ n ^ 2 - (M.card : ℝ) * (1 - c) * n := by
    linarith
  have h2e_gt := two_mul_card_edgeFinset_gt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax
  have hmul_lt : (M.card : ℝ) * (1 - c) * n < ((3 - α + 2 * β) / (1 - α)) * n := by
    dsimp only [n] at h2e_le ⊢
    linarith
  have h1 := lt_of_mul_lt_mul_right hmul_lt hn_pos.le
  exact (lt_div_iff₀ h1c_pos).mpr h1

/-- Uniform $O(1)$ bound on `#(smallDegFinset G c)` when `c ≤ 1 / 2` on a connected
maximizer `G`. -/
theorem card_smallDegFinset_le_two_mul {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ)
    (hβγ1 : β * γ ≤ 1) (hmax : IsConnectedMaximizer G α β γ) {c : ℝ} (hc : c ≤ 1 / 2) :
    ((smallDegFinset G c).card : ℝ) ≤ 2 * (3 - α + 2 * β) / (1 - α) := by
  have hc1 : c < 1 := by linarith
  have hlt := card_smallDegFinset_lt_div hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hc1
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hK_pos : 0 < (3 - α + 2 * β) / (1 - α) := div_pos (by linarith) h1α_pos
  have hdiv_le : ((3 - α + 2 * β) / (1 - α)) / (1 - c) ≤ 2 * (3 - α + 2 * β) / (1 - α) := by
    have h1 : ((3 - α + 2 * β) / (1 - α)) / (1 - c) ≤ ((3 - α + 2 * β) / (1 - α)) / (1 / 2) :=
      div_le_div_of_nonneg_left hK_pos.le (by norm_num) (by linarith)
    have h2 : ((3 - α + 2 * β) / (1 - α)) / (1 / 2) = 2 * (3 - α + 2 * β) / (1 - α) := by ring
    linarith
  exact (hlt.trans_le hdiv_le).le

end SmallDegCardBound

/-! ### 2. Spectral Upper Bound on $\lambda_1^{(\alpha)}(G)$ via `smallDegFinset` -/

section SpectralUpperBound

private lemma sq_sum_le_card_mul_sum_sq {V : Type*} (s : Finset V) (f : V → ℝ) :
    (∑ u ∈ s, f u) ^ 2 ≤ (s.card : ℝ) * ∑ u ∈ s, f u ^ 2 := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    let m : ℝ := (∑ u ∈ s, f u) / (s.card : ℝ)
    have hm : m * (s.card : ℝ) = ∑ u ∈ s, f u := div_mul_cancel₀ _ hpos.ne'
    have hnn : 0 ≤ ∑ u ∈ s, (f u - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp :
        (s.card : ℝ) * (∑ u ∈ s, (f u - m) ^ 2) =
          (s.card : ℝ) * (∑ u ∈ s, f u ^ 2) - (∑ u ∈ s, f u) ^ 2 := by
      have hsum :
          (∑ u ∈ s, (f u - m) ^ 2) =
            (∑ u ∈ s, f u ^ 2) - 2 * m * (∑ u ∈ s, f u) + (s.card : ℝ) * m ^ 2 := by
        calc (∑ u ∈ s, (f u - m) ^ 2)
            = ∑ u ∈ s, (f u ^ 2 - 2 * m * f u + m ^ 2) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ u ∈ s, (f u ^ 2 - 2 * m * f u)) + ∑ _u ∈ s, m ^ 2 := Finset.sum_add_distrib
          _ = (∑ u ∈ s, f u ^ 2) - (∑ u ∈ s, 2 * m * f u) + (s.card : ℝ) * m ^ 2 := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = (∑ u ∈ s, f u ^ 2) - 2 * m * (∑ u ∈ s, f u) + (s.card : ℝ) * m ^ 2 := by
                rw [← Finset.mul_sum]
      rw [hsum]
      calc (s.card : ℝ) * ((∑ u ∈ s, f u ^ 2) - 2 * m * (∑ u ∈ s, f u) + (s.card : ℝ) * m ^ 2)
          = (s.card : ℝ) * (∑ u ∈ s, f u ^ 2) -
              2 * (m * (s.card : ℝ)) * (∑ u ∈ s, f u) + (m * (s.card : ℝ)) ^ 2 := by ring
        _ = (s.card : ℝ) * (∑ u ∈ s, f u ^ 2) - (∑ u ∈ s, f u) ^ 2 := by
              rw [hm]; ring
    linarith [mul_nonneg hpos.le hnn]

private lemma sum_edgeFinset_filter_eq_half_double_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (g : Sym2 V → ℝ) :
    (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∈ U), g e) =
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then g s(u, v) else 0) / 2 := by
  let D_U : Finset G.Dart := Finset.univ.filter fun d ↦ d.fst ∈ U ∧ d.snd ∈ U
  let E_U : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ U
  have hdart : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then g s(u, v) else 0) =
      ∑ d ∈ D_U, g d.edge := by
    calc (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then g s(u, v) else 0)
        = ∑ p ∈ (U ×ˢ U).filter (fun p : V × V ↦ G.Adj p.1 p.2), g s(p.1, p.2) := by
            rw [Finset.sum_filter, Finset.sum_product]
      _ = ∑ d ∈ D_U, g d.edge := by
            refine (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
              (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
              (fun d hd ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr (Finset.mem_filter.mp hd).2, d.adj⟩)
              (fun p hp ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_product.mp (Finset.mem_filter.mp hp).1⟩)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  have hmaps : ∀ d ∈ D_U, d.edge ∈ E_U := by
    intro d hd
    have hmem := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr d.edge_mem, fun u hu ↦ ?_⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact hmem.1
    · exact hmem.2
  rw [hdart, ← Finset.sum_fiberwise_of_maps_to (s := D_U) (t := E_U)
    (g := SimpleGraph.Dart.edge) hmaps]
  have htwo : ∀ e ∈ E_U,
      (∑ d ∈ D_U.filter (fun d' : G.Dart ↦ d'.edge = e), g d.edge) = 2 * g e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨heG, heU⟩ := Finset.mem_filter.mp he
      have ha : a ∈ U := heU a (Sym2.mem_mk_left a b)
      have hb : b ∈ U := heU b (Sym2.mem_mk_right a b)
      let d : G.Dart := ⟨(a, b), G.mem_edgeFinset.mp heG⟩
      have hd_edge : d.edge = s(a, b) := rfl
      have hds_edge : d.symm.edge = s(a, b) := (G.dart_edge_eq_iff d.symm d).mpr (Or.inr rfl)
      have hfib : D_U.filter (fun d' : G.Dart ↦ d'.edge = s(a, b)) = {d, d.symm} := by
        ext d'
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, D_U,
          Finset.mem_univ, true_and]
        refine ⟨fun h ↦ G.dart_edge_eq_iff d' d |>.mp h.2, fun h ↦ ?_⟩
        rcases h with rfl | rfl
        · exact ⟨⟨ha, hb⟩, rfl⟩
        · exact ⟨⟨hb, ha⟩, hds_edge⟩
      rw [hfib, Finset.sum_pair d.symm_ne.symm, hd_edge, hds_edge]
      ring
  rw [Finset.sum_congr rfl htwo, ← Finset.mul_sum]
  change (∑ i ∈ E_U, g i) = (2 * ∑ x ∈ E_U, g x) / 2
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper bound on the `edgeAlphaTerm` sum over edges induced by a nonempty vertex subset `U` for
a nonnegative unit vector `x` and `0 ≤ α ≤ 1`. -/
theorem sum_edgeAlphaTerm_subset_le (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : V → ℝ} (hx_nn : ∀ u, 0 ≤ x u) (hx1 : x ⬝ᵥ x = 1)
    {U : Finset V} (hU : U.Nonempty) :
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∈ U), edgeAlphaTerm α x e ≤ (U.card : ℝ) - 1 := by
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hhalf :
      2 * (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∈ U), edgeAlphaTerm α x e) =
        ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then α * (x u - x v) ^ 2 + 2 * x u * x v else 0 := by
    rw [sum_edgeFinset_filter_eq_half_double_sum G U (edgeAlphaTerm α x)]
    simp only [edgeAlphaTerm_mk]
    ring
  have hdiag_le :
      (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then α * (x u - x v) ^ 2 + 2 * x u * x v else 0) ≤
        ∑ u ∈ U, ∑ v ∈ U, if u ≠ v then α * (x u - x v) ^ 2 + 2 * x u * x v else 0 := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · simp [hadj, G.ne_of_adj hadj]
    · by_cases hne : u = v
      · simp [hne]
      · simp only [hadj, ↓reduceIte, hne, ne_eq, not_false_eq_true]
        exact add_nonneg (mul_nonneg hα0 (sq_nonneg _))
          (mul_nonneg (mul_nonneg zero_le_two (hx_nn u)) (hx_nn v))
  have hexpand :
      (∑ u ∈ U, ∑ v ∈ U, if u ≠ v then α * (x u - x v) ^ 2 + 2 * x u * x v else 0) =
        2 * α * (U.card : ℝ) * (∑ u ∈ U, x u ^ 2) + 2 * (1 - α) * (∑ u ∈ U, x u) ^ 2 -
          2 * ∑ u ∈ U, x u ^ 2 := by
    have hpt : ∀ u v : V,
        (if u ≠ v then α * (x u - x v) ^ 2 + 2 * x u * x v else 0) =
          (α * x u ^ 2 + α * x v ^ 2 + 2 * (1 - α) * (x u * x v)) -
            (if u = v then 2 * x u ^ 2 else 0) := fun u v ↦ by
      by_cases h : u = v
      · subst h; simp; ring
      · simp [h]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ u ∈ U, ∑ _v ∈ U, α * x u ^ 2) = α * (U.card : ℝ) * ∑ u ∈ U, x u ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have h2 : (∑ _u ∈ U, ∑ v ∈ U, α * x v ^ 2) = α * (U.card : ℝ) * ∑ v ∈ U, x v ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have h3 :
        (∑ u ∈ U, ∑ v ∈ U, 2 * (1 - α) * (x u * x v)) = 2 * (1 - α) * (∑ u ∈ U, x u) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have h4 : (∑ u ∈ U, ∑ v ∈ U, if u = v then 2 * x u ^ 2 else 0) = 2 * ∑ u ∈ U, x u ^ 2 := by
      have hinner : ∀ u ∈ U, (∑ v ∈ U, if u = v then 2 * x u ^ 2 else 0) = 2 * x u ^ 2 :=
        fun u hu ↦ by simp [hu]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [h1, h2, h3, h4]
    ring
  have hcs :
      2 * (1 - α) * (∑ u ∈ U, x u) ^ 2 ≤
        2 * (1 - α) * ((U.card : ℝ) * ∑ u ∈ U, x u ^ 2) :=
    mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq U x) (by positivity)
  have hnorm_le : ∑ u ∈ U, x u ^ 2 ≤ 1 := by
    calc ∑ u ∈ U, x u ^ 2
        = ∑ u ∈ U, x u * x u := Finset.sum_congr rfl fun _ _ ↦ sq _
      _ ≤ ∑ u : V, x u * x u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
              fun u _ _ ↦ mul_self_nonneg _
      _ = 1 := hx1
  have hU_ge : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hU)
  have hfinal :
      2 * α * (U.card : ℝ) * (∑ u ∈ U, x u ^ 2) +
          2 * (1 - α) * ((U.card : ℝ) * ∑ u ∈ U, x u ^ 2) - 2 * ∑ u ∈ U, x u ^ 2 ≤
        2 * ((U.card : ℝ) - 1) := by
    have hfac :
        2 * α * (U.card : ℝ) * (∑ u ∈ U, x u ^ 2) +
            2 * (1 - α) * ((U.card : ℝ) * ∑ u ∈ U, x u ^ 2) - 2 * ∑ u ∈ U, x u ^ 2 =
          2 * ((U.card : ℝ) - 1) * (∑ u ∈ U, x u ^ 2) := by
      ring
    rw [hfac]
    nlinarith
  linarith

private lemma card_edgeFinset_cut_le (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) :
    ((G.edgeFinset.filter fun e ↦ ¬ ∀ u ∈ e, u ∉ M).card : ℝ) ≤ ∑ u ∈ M, (G.degree u : ℝ) := by
  have hsub :
      (G.edgeFinset.filter fun e ↦ ¬ ∀ u ∈ e, u ∉ M) ⊆
        M.biUnion fun u ↦ G.incidenceFinset u := by
    intro e he
    obtain ⟨heG, heM⟩ := Finset.mem_filter.mp he
    push Not at heM
    obtain ⟨u, hu_mem, huM⟩ := heM
    exact Finset.mem_biUnion.mpr ⟨u, huM, G.mem_incidenceFinset.mpr
      ⟨G.mem_edgeFinset.mp heG, hu_mem⟩⟩
  have hnat :
      (G.edgeFinset.filter fun e ↦ ¬ ∀ u ∈ e, u ∉ M).card ≤ ∑ u ∈ M, G.degree u := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [G.card_incidenceFinset_eq_degree u]
  exact_mod_cast hnat

/-- Spectral upper bound on $\lambda_1^{(\alpha)}(G)$ for a connected maximizer `G` in terms of
`|M| := #(smallDegFinset G c)` and `c`. -/
theorem maxAlphaEig_le_card_sub_card_smallDegFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ)
    (hβγ1 : β * γ ≤ 1) (hmax : IsConnectedMaximizer G α β γ)
    (hn : 8 / (1 - α) < (Fintype.card V : ℝ)) {c : ℝ}
    (hM_lt : (smallDegFinset G c).card < Fintype.card V) :
    maxAlphaEig G α ≤
      (Fintype.card V : ℝ) - ((smallDegFinset G c).card : ℝ) - 1 +
        12 * ((smallDegFinset G c).card : ℝ) * c := by
  have : Nonempty V := hmax.1.nonempty
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let M : Finset V := smallDegFinset G c
  let U : Finset V := Finset.univ \ M
  have hU_ne : U.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]
    exact Nat.sub_pos_of_lt hM_lt
  have hU_card : (U.card : ℝ) = n - (M.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ M)]
  obtain ⟨x, hx_nn, hx1, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1.le
  rw [← maxAlphaEig_def] at hx_eig
  have hquad : maxAlphaEig G α = ∑ e ∈ G.edgeFinset, edgeAlphaTerm α x e := by
    have h1 := dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset G α x
    rwa [hx_eig, dotProduct_smul, smul_eq_mul, hx1, mul_one] at h1
  have hpart :
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ M), edgeAlphaTerm α x e) +
          (∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ u ∈ e, u ∉ M), edgeAlphaTerm α x e) =
        ∑ e ∈ G.edgeFinset, edgeAlphaTerm α x e :=
    Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e ↦ ∀ u ∈ e, u ∉ M)
      (edgeAlphaTerm α x)
  have hfilter_eq :
      (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∉ M) =
        G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ U := by
    ext e
    simp [U]
  have hEin_le :
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ u ∈ e, u ∉ M), edgeAlphaTerm α x e) ≤
        n - (M.card : ℝ) - 1 := by
    rw [hfilter_eq]
    exact (sum_edgeAlphaTerm_subset_le G hα0 hα1.le hx_nn hx1 hU_ne).trans_eq (by rw [hU_card])
  have hx_ub : ∀ v : V, x v ≤ 2 / Real.sqrt n := fun v ↦ by
    have hlt := eigenvector_max_entry_lt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hn hx_nn hx1 hx_eig v
    have hdiv_lt : (8 / (1 - α)) / n < 1 := (div_lt_one hn_pos).mpr hn
    have hrew : (8 / (1 - α)) / (n * Real.sqrt n) = ((8 / (1 - α)) / n) / Real.sqrt n := by
      field_simp
    have hterm_lt : (8 / (1 - α)) / (n * Real.sqrt n) < 1 / Real.sqrt n := by
      rw [hrew]
      exact div_lt_div_of_pos_right hdiv_lt hsqrt_pos
    have h2 : 1 / Real.sqrt n + 1 / Real.sqrt n = 2 / Real.sqrt n := by ring
    dsimp only [n] at hterm_lt h2 ⊢
    linarith
  have hterm_le : ∀ e : Sym2 V, edgeAlphaTerm α x e ≤ 12 / n := fun e ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeAlphaTerm_mk]
      have ha0 : 0 ≤ x a := hx_nn a
      have hb0 : 0 ≤ x b := hx_nn b
      have ha2 : x a ≤ 2 / Real.sqrt n := hx_ub a
      have hb2 : x b ≤ 2 / Real.sqrt n := hx_ub b
      have hsq_bound : (2 / Real.sqrt n) ^ 2 = 4 / n := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        norm_num
      have hdiff_sq : (x a - x b) ^ 2 ≤ 4 / n := by
        have hle1 : x a - x b ≤ 2 / Real.sqrt n := by linarith
        have hle2 : -(2 / Real.sqrt n) ≤ x a - x b := by linarith
        have hsq : (x a - x b) ^ 2 ≤ (2 / Real.sqrt n) ^ 2 := by nlinarith only [hle1, hle2]
        linarith
      have hα_term : α * (x a - x b) ^ 2 ≤ 4 / n := by
        have h1 : α * (x a - x b) ^ 2 ≤ 1 * (x a - x b) ^ 2 :=
          mul_le_mul_of_nonneg_right hα1.le (sq_nonneg _)
        linarith
      have hprod_term : 2 * x a * x b ≤ 8 / n := by
        have h1 : x a * x b ≤ 4 / n := hsq_bound ▸ by nlinarith only [ha0, hb0, ha2, hb2]
        calc 2 * x a * x b = 2 * (x a * x b) := by ring
          _ ≤ 2 * (4 / n) := by linarith
          _ = 8 / n := by ring
      calc α * (x a - x b) ^ 2 + 2 * x a * x b ≤ 4 / n + 8 / n := add_le_add hα_term hprod_term
        _ = 12 / n := by ring
  have hcut_card :
      ((G.edgeFinset.filter fun e ↦ ¬ ∀ u ∈ e, u ∉ M).card : ℝ) ≤ (M.card : ℝ) * (c * n) := by
    have h1 := card_edgeFinset_cut_le G M
    have h2 : ∑ u ∈ M, (G.degree u : ℝ) ≤ (M.card : ℝ) * (c * n) := by
      calc ∑ u ∈ M, (G.degree u : ℝ)
          ≤ ∑ _u ∈ M, c * n :=
              Finset.sum_le_sum fun u hu ↦ (mem_smallDegFinset_iff.mp hu).le
        _ = (M.card : ℝ) * (c * n) := by rw [Finset.sum_const, nsmul_eq_mul]
    exact h1.trans h2
  have hEcut_le :
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ u ∈ e, u ∉ M), edgeAlphaTerm α x e) ≤
        12 * (M.card : ℝ) * c := by
    calc (∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ u ∈ e, u ∉ M), edgeAlphaTerm α x e)
        ≤ ∑ _e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ u ∈ e, u ∉ M), (12 / n) :=
            Finset.sum_le_sum fun e _ ↦ hterm_le e
      _ = ((G.edgeFinset.filter fun e ↦ ¬ ∀ u ∈ e, u ∉ M).card : ℝ) * (12 / n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M.card : ℝ) * (c * n)) * (12 / n) :=
            mul_le_mul_of_nonneg_right hcut_card (div_nonneg (by norm_num) hn_pos.le)
      _ = 12 * (M.card : ℝ) * c := by field_simp
  linarith

end SpectralUpperBound

/-! ### 3. Eliminating $|M| = 2$ and $|M| \ge 3$ -/

private lemma exists_adj_of_walk_mem_not_mem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  classical
  induction p with
  | nil => exact absurd ha hb
  | @cons x y _ hadj q ih =>
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hadj⟩

private lemma gt_sq_mul_sub_div_of_sq_sub_lt {γ μ x : ℝ} (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1)
    (hx : 4 / 9 < x) (hμ : (μ - γ) ^ 2 * x < 4 * (1 - γ) * μ) :
    γ ^ 2 * (1 - γ) / 12 < μ := by
  have hγ_pos : 0 < γ := by linarith
  have h1γ_pos : 0 < 1 - γ := by linarith
  by_contra hle
  push Not at hle
  have h1 : γ ^ 2 * (1 - γ) / 12 < γ / 2 := by nlinarith only [hγ0, hγ1]
  have h2 : γ * (1 - γ) ≤ γ / 2 := by nlinarith only [hγ0, hγ1]
  have hγμ_gt : γ * (1 - γ) < γ - μ := by linarith
  have hsq_pos : 0 < (μ - γ) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have h12_gt : (μ - γ) ^ 2 < 12 * (1 - γ) * μ := by nlinarith only [hx, hμ, hsq_pos]
  have h12_le : 12 * (1 - γ) * μ ≤ γ ^ 2 * (1 - γ) ^ 2 := by nlinarith only [hle, h1γ_pos]
  have hsum_pos : 0 < (γ - μ) + γ * (1 - γ) := by nlinarith only [hγμ_gt, hγ_pos, h1γ_pos]
  have hsq_lb : γ ^ 2 * (1 - γ) ^ 2 < (μ - γ) ^ 2 := by
    nlinarith only [hγμ_gt, hsum_pos]
  linarith

section EliminateMultipleSmallDeg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edgewise lower bound `(1 - γ) * (z a + z b)^2 ≤ minAlphaEig G γ` for every edge `G.Adj a b`
and unit eigenvector `z` of `minAlphaEig G γ` when `1 / 2 ≤ γ < 1`. -/
theorem mul_add_sq_le_minAlphaEig_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {γ : ℝ}
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1)
    (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z) {a b : V} (hab : G.Adj a b) :
    (1 - γ) * (z a + z b) ^ 2 ≤ minAlphaEig G γ := by
  have hquad := dotProduct_convexAdjMatrix_mulVec_eq_deg_add_sum_sq G γ z
  rw [hz_eig, dotProduct_smul, smul_eq_mul, hz1, mul_one] at hquad
  have hdeg_nn : 0 ≤ (2 * γ - 1) * ∑ u : V, (G.degree u : ℝ) * z u ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (sq_nonneg _))
  have hedge_le : (z a + z b) ^ 2 ≤ ∑ e ∈ G.edgeFinset, edgeSumSq z e := by
    have hmem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hab
    have hnn : ∀ e ∈ G.edgeFinset, 0 ≤ edgeSumSq z e := fun e _ ↦ by
      induction e using Sym2.ind with
      | _ x y => rw [edgeSumSq_mk]; exact sq_nonneg _
    simpa [edgeSumSq_mk] using Finset.single_le_sum hnn hmem
  have hmul := mul_le_mul_of_nonneg_left hedge_le (sub_nonneg.mpr hγ1.le)
  linarith

/-- Lower bound $\lambda_n^{(\gamma)}(G) > \gamma^2 (1 - \gamma) / 12$ in the case
`#(smallDegFinset G c) = 2`, provided `|z s|` is sufficiently small outside `smallDegFinset G c`. -/
theorem minAlphaEig_gt_of_card_smallDegFinset_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {γ : ℝ} (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hG : G.Connected) (hcard : 4 ≤ Fintype.card V)
    {c : ℝ} (hM_card : (smallDegFinset G c).card = 2) {z : V → ℝ} (hz1 : z ⬝ᵥ z = 1)
    (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z)
    (hz_small : ∀ s : V, s ∉ smallDegFinset G c →
      |z s| < min (1 / 4) (γ * (1 - γ) / 24) / Real.sqrt (Fintype.card V)) :
    γ ^ 2 * (1 - γ) / 12 < minAlphaEig G γ := by
  have : Nonempty V := hG.nonempty
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge4 : (4 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hcard
  have hn_pos : 0 < n := by linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt n := by
    have h1 := Real.sqrt_le_sqrt hn_ge4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h1
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hγ_pos : 0 < γ := by linarith
  let M : Finset V := smallDegFinset G c
  let η : ℝ := min (1 / 4) (γ * (1 - γ) / 24)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 / 4 := min_le_left _ _
  have hη_le2 : η ≤ γ * (1 - γ) / 24 := min_le_right _ _
  have hη_sqrt_le : η / Real.sqrt n ≤ η / 2 :=
    div_le_div_of_nonneg_left hη_pos.le zero_lt_two hsqrt_ge2
  obtain ⟨u₀, v₀, huv₀, hM₀⟩ := Finset.card_eq_two.mp hM_card
  obtain ⟨u, v, huv, hM_eq, hzv_le⟩ :
      ∃ u v : V, u ≠ v ∧ M = {u, v} ∧ |z v| ≤ |z u| := by
    rcases le_total |z v₀| |z u₀| with h | h
    · exact ⟨u₀, v₀, huv₀, hM₀, h⟩
    · exact ⟨v₀, u₀, huv₀.symm, hM₀.trans (Finset.pair_comm u₀ v₀), h⟩
  have hnotM_pair : ∀ s : V, s ∉ ({u, v} : Finset V) → s ∉ M := by
    intro s hs; rwa [hM_eq]
  have hcompl_sq : ∑ s ∈ Finset.univ \ ({u, v} : Finset V), z s ^ 2 ≤ 1 / 16 := by
    have hterm : ∀ s ∈ Finset.univ \ ({u, v} : Finset V), z s ^ 2 ≤ η ^ 2 / n := fun s hs ↦ by
      have hsM : s ∉ M := hnotM_pair s (Finset.mem_sdiff.mp hs).2
      have hlt := hz_small s hsM
      have hsq : z s ^ 2 ≤ (η / Real.sqrt n) ^ 2 := by
        rw [← sq_abs (z s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      have hrhs : (η / Real.sqrt n) ^ 2 = η ^ 2 / n := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      linarith
    calc ∑ s ∈ Finset.univ \ ({u, v} : Finset V), z s ^ 2
        ≤ ∑ _s ∈ Finset.univ \ ({u, v} : Finset V), η ^ 2 / n := Finset.sum_le_sum hterm
      _ = ((Finset.univ \ ({u, v} : Finset V)).card : ℝ) * (η ^ 2 / n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (η ^ 2 / n) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
      _ = η ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
      _ ≤ (1 / 4) ^ 2 := by nlinarith only [hη_pos, hη_le1]
      _ = 1 / 16 := by norm_num
  have hpair_sq : 15 / 16 ≤ z u ^ 2 + z v ^ 2 := by
    have hsplit :=
      Finset.sum_sdiff (s₁ := ({u, v} : Finset V)) (s₂ := Finset.univ)
        (Finset.subset_univ _) (f := fun s ↦ z s ^ 2)
    have hsum1 : ∑ s : V, z s ^ 2 = 1 := by
      rw [← hz1, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ sq _
    have hpair : ∑ s ∈ ({u, v} : Finset V), z s ^ 2 = z u ^ 2 + z v ^ 2 := Finset.sum_pair huv
    linarith
  have hzu_sq : 4 / 9 < z u ^ 2 := by
    have hsq_le : z v ^ 2 ≤ z u ^ 2 := by
      rw [← sq_abs (z v), ← sq_abs (z u)]
      exact pow_le_pow_left₀ (abs_nonneg _) hzv_le 2
    linarith
  have hzu_abs : 2 / 3 < |z u| := by
    nlinarith only [hzu_sq, abs_nonneg (z u), sq_abs (z u)]
  by_cases hnbr_other : ∃ w ∈ G.neighborFinset u, w ≠ v
  · obtain ⟨w, hw_nbr, hwv⟩ := hnbr_other
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw_nbr
    have hwu : w ≠ u := (G.ne_of_adj hadj).symm
    have hw_notM : w ∉ M := by
      rw [hM_eq, Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨hwu, hwv⟩
    have hzw_lt : |z w| < 1 / 8 := by
      have h1 := hz_small w hw_notM
      linarith
    have hadd_gt : 1 / 2 < |z u + z w| := by
      have htri : |z u| ≤ |z u + z w| + |z w| := by
        simpa [add_sub_cancel_right] using abs_add_le (z u + z w) (-z w)
      linarith
    have hsq_gt : 1 / 4 < (z u + z w) ^ 2 := by
      rw [← sq_abs (z u + z w)]
      nlinarith only [hadd_gt]
    have hγ_sq : γ ^ 2 / 12 < (z u + z w) ^ 2 := by
      have hγlt1 : γ ^ 2 < 1 := by nlinarith only [hγ_pos, hγ1]
      linarith
    have hmul_le := mul_add_sq_le_minAlphaEig_of_adj hγ0 hγ1 hz1 hz_eig hadj
    nlinarith only [hmul_le, hγ_sq, h1γ_pos]
  · push Not at hnbr_other
    have hN_ne : (G.neighborFinset u).Nonempty := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨t, htu⟩ := exists_ne u
      obtain ⟨p⟩ := hG u t
      cases p with
      | nil => exact absurd rfl htu
      | @cons _ w _ hadj _ => exact ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
    have hN_eq : G.neighborFinset u = {v} := by
      ext w
      refine ⟨fun hw ↦ Finset.mem_singleton.mpr (hnbr_other w hw), fun hw ↦ ?_⟩
      rw [Finset.mem_singleton.mp hw]
      obtain ⟨w₀, hw₀⟩ := hN_ne
      rwa [← hnbr_other w₀ hw₀]
    have hdeg_u : G.degree u = 1 := by
      rw [← G.card_neighborFinset_eq_degree, hN_eq, Finset.card_singleton]
    have hs_ex : ∃ s : V, s ∉ ({u, v} : Finset V) := by
      have hcard_lt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_pair huv, Finset.card_univ]
        omega
      obtain ⟨s, _, hs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      exact ⟨s, hs_not⟩
    obtain ⟨s, hs_not⟩ := hs_ex
    obtain ⟨p⟩ := hG u s
    obtain ⟨a, ha_in, w, hw_not, hadj_aw⟩ :=
      exists_adj_of_walk_mem_not_mem p (Finset.mem_insert_self u {v}) hs_not
    have hadj_vw : G.Adj v w := by
      rcases Finset.mem_insert.mp ha_in with rfl | ha_v
      · have hw_eq_v : w = v := hnbr_other w ((G.mem_neighborFinset a w).mpr hadj_aw)
        exact absurd (hw_eq_v.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hw_not
      · rwa [Finset.mem_singleton.mp ha_v] at hadj_aw
    have hw_notM : w ∉ M := hnotM_pair w hw_not
    have hzw_lt : |z w| < η / 2 := (hz_small w hw_notM).trans_le hη_sqrt_le
    let μ : ℝ := minAlphaEig G γ
    have hrow : (μ - γ) * z u = (1 - γ) * z v := by
      have h1 := convexAdjMatrix_eigenvector_eq hz_eig u
      rw [hdeg_u, Nat.cast_one, mul_one, hN_eq, Finset.sum_singleton] at h1
      dsimp only [μ]
      linarith
    by_cases hzv_small : |z v| ≤ γ * (1 - γ) / 12
    · have habs_row : |μ - γ| * |z u| = (1 - γ) * |z v| := by
        have h := congrArg abs hrow
        rwa [abs_mul, abs_mul, abs_of_pos h1γ_pos] at h
      have hrhs_le : (1 - γ) * |z v| ≤ γ / 48 := by
        have h1 : (1 - γ) * |z v| ≤ (1 - γ) * (γ * (1 - γ) / 12) :=
          mul_le_mul_of_nonneg_left hzv_small h1γ_pos.le
        have h2 : (1 - γ) ^ 2 ≤ 1 / 4 := by nlinarith only [hγ0, hγ1]
        nlinarith only [h1, h2, hγ_pos]
      have hdiff_lt : |μ - γ| < γ / 2 := by
        have h1 : (2 / 3) * |μ - γ| ≤ |z u| * |μ - γ| :=
          mul_le_mul_of_nonneg_right hzu_abs.le (abs_nonneg _)
        linarith
      have hμ_gt : γ / 2 < μ := by
        have h1 : γ - μ ≤ |μ - γ| := by
          simpa only [← abs_neg (μ - γ), neg_sub] using le_abs_self (γ - μ)
        linarith
      have hcmp : γ ^ 2 * (1 - γ) / 12 < γ / 2 := by
        nlinarith only [hγ_pos, hγ1, h1γ_pos]
      exact hcmp.trans hμ_gt
    · push Not at hzv_small
      have hzw_half : |z w| < |z v| / 2 := by linarith
      have hadd_gt : |z v| / 2 < |z v + z w| := by
        have htri : |z v| ≤ |z v + z w| + |z w| := by
          simpa [add_sub_cancel_right] using abs_add_le (z v + z w) (-z w)
        linarith
      have hsq_gt : z v ^ 2 / 4 < (z v + z w) ^ 2 := by
        have h1 : (|z v| / 2) ^ 2 < |z v + z w| ^ 2 := by
          nlinarith only [hadd_gt, abs_nonneg (z v)]
        rwa [div_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      have hμ_lb1 : (1 - γ) / 4 * z v ^ 2 < μ := by
        have hmul := mul_add_sq_le_minAlphaEig_of_adj hγ0 hγ1 hz1 hz_eig hadj_vw
        have hmul2 : (1 - γ) * (z v ^ 2 / 4) < (1 - γ) * (z v + z w) ^ 2 :=
          mul_lt_mul_of_pos_left hsq_gt h1γ_pos
        linarith
      have hμ_lb2 : (μ - γ) ^ 2 * z u ^ 2 < 4 * (1 - γ) * μ := by
        have hmul := mul_lt_mul_of_pos_left hμ_lb1 (show 0 < 4 * (1 - γ) by positivity)
        have hlhs_eq : 4 * (1 - γ) * ((1 - γ) / 4 * z v ^ 2) = ((1 - γ) * z v) ^ 2 := by ring
        rw [hlhs_eq, ← hrow, mul_pow] at hmul
        exact hmul
      exact gt_sq_mul_sub_div_of_sq_sub_lt hγ0 hγ1 hzu_sq hμ_lb2

/-- Explicit positive degree-ratio threshold `c₀(α, β, γ)` below which every sufficiently large
connected maximizer has at most one vertex of degree `< c * |V|`. -/
noncomputable def smallDegConst (α β γ : ℝ) : ℝ :=
  min (1 / 2) (min ((1 - α) / (48 * (3 - α + 2 * β))) (β * γ ^ 2 * (1 - γ) / 576))

/-- Definitional expansion of `smallDegConst`. -/
theorem smallDegConst_def (α β γ : ℝ) :
    smallDegConst α β γ =
      min (1 / 2) (min ((1 - α) / (48 * (3 - α + 2 * β))) (β * γ ^ 2 * (1 - γ) / 576)) :=
  rfl

/-- Positivity of `smallDegConst α β γ` in the Section 3 parameter regime. -/
theorem smallDegConst_pos {α β γ : ℝ} (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1)
    (hβγ0 : 0 < β * γ) :
    0 < smallDegConst α β γ := by
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [smallDegConst_def]
  exact lt_min (by norm_num) (lt_min (div_pos h1α_pos (by linarith)) (by positivity))

private lemma card_smallDegFinset_le_one_of_threshold {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) {c : ℝ} (hc0 : 0 < c)
    (hc_le : c ≤ smallDegConst α β γ) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        (smallDegFinset G c).card ≤ 1 := by
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  let η : ℝ := min (1 / 4) (γ * (1 - γ) / 24)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨N₁, hN₁⟩ := forall_pos_exists_abs_eigenvector_min_lt_of_degree_ge hα0 hα1 hγ0 hγ1 hβγ0
    hβγ1 hc0 hη_pos
  let B : ℝ := max (8 / (1 - α)) (2 * (3 - α + 2 * β) / (1 - α))
  refine ⟨max N₁ (max 4 (Nat.floor B + 1)), fun {V} _ _ hN G _ hmax ↦ ?_⟩
  by_contra hgt1
  have hM_ge2 : 2 ≤ (smallDegFinset G c).card := by omega
  have hN1_le : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hN
  have h4_le : 4 ≤ Fintype.card V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hB_lt : B < (Fintype.card V : ℝ) := by
    have hfl : Nat.floor B + 1 ≤ Fintype.card V :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    exact (Nat.lt_floor_add_one B).trans_le (by exact_mod_cast hfl)
  have hn_8 : 8 / (1 - α) < (Fintype.card V : ℝ) := (le_max_left _ _).trans_lt hB_lt
  have hn_K : 2 * (3 - α + 2 * β) / (1 - α) < (Fintype.card V : ℝ) :=
    (le_max_right _ _).trans_lt hB_lt
  have hc_half : c ≤ 1 / 2 := hc_le.trans (min_le_left _ _)
  have hc_case3 : c ≤ (1 - α) / (48 * (3 - α + 2 * β)) :=
    hc_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_case2 : c ≤ β * γ ^ 2 * (1 - γ) / 576 :=
    hc_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM_le_K := card_smallDegFinset_le_two_mul hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax hc_half
  have hM_lt : (smallDegFinset G c).card < Fintype.card V := by
    exact_mod_cast hM_le_K.trans_lt hn_K
  have hmax_ub := maxAlphaEig_le_card_sub_card_smallDegFinset hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax
    hn_8 hM_lt
  rcases Nat.eq_or_lt_of_le hM_ge2 with hM_eq2 | hM_gt2
  · have hM_card : (smallDegFinset G c).card = 2 := hM_eq2.symm
    have : Nonempty V := hmax.1.nonempty
    obtain ⟨z, hz1, hz_eig⟩ := (G.isSymm_convexAdjMatrix γ).exists_unit_eigenvector_minEigenvalue
    rw [← minAlphaEig_def] at hz_eig
    have hz_small : ∀ s : V, s ∉ smallDegFinset G c →
        |z s| < η / Real.sqrt (Fintype.card V) := fun s hs ↦
      hN₁ hN1_le G hmax z hz1 hz_eig s (le_degree_of_not_mem_smallDegFinset hs)
    have hmin_gt := minAlphaEig_gt_of_card_smallDegFinset_eq_two hγ0 hγ1 hmax.1 h4_le hM_card
      hz1 hz_eig hz_small
    have hobj_gt := alphaBetaGammaObj_gt_card_sub_two_sub hα0 hα1 hγ0 hγ1 hβγ0 hmax
    rw [alphaBetaGammaObj_def] at hobj_gt
    have hβ_min_gt : β * (γ ^ 2 * (1 - γ) / 12) < β * minAlphaEig G γ :=
      mul_lt_mul_of_pos_left hmin_gt hβ_pos
    have hmax_lb :
        (Fintype.card V : ℝ) - 3 + β * γ ^ 2 * (1 - γ) / 12 < maxAlphaEig G α := by
      linarith
    have hmax_ub2 : maxAlphaEig G α ≤ (Fintype.card V : ℝ) - 3 + β * γ ^ 2 * (1 - γ) / 24 := by
      rw [hM_card] at hmax_ub
      norm_num at hmax_ub
      linarith
    have hpos_gap : 0 < β * γ ^ 2 * (1 - γ) := by positivity
    linarith
  · have hM_ge3 : (3 : ℝ) ≤ ((smallDegFinset G c).card : ℝ) := by exact_mod_cast hM_gt2
    have hcut_half : 12 * ((smallDegFinset G c).card : ℝ) * c ≤ 1 / 2 := by
      have h1 : 12 * ((smallDegFinset G c).card : ℝ) * c ≤
          12 * (2 * (3 - α + 2 * β) / (1 - α)) * ((1 - α) / (48 * (3 - α + 2 * β))) := by
        have hM_nn : (0 : ℝ) ≤ (smallDegFinset G c).card := Nat.cast_nonneg _
        have hK_pos : 0 < 2 * (3 - α + 2 * β) / (1 - α) := div_pos (by linarith) h1α_pos
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM_le_K (by norm_num)) hc_case3 hc0.le
          (by positivity)
      have h2 :
          12 * (2 * (3 - α + 2 * β) / (1 - α)) * ((1 - α) / (48 * (3 - α + 2 * β))) = 1 / 2 := by
        have h3_ne : 3 - α + 2 * β ≠ 0 := by linarith
        have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
        field_simp
        ring
      linarith
    have hmax_gt := (maxAlphaEig_gt_and_minAlphaEig_bounds hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax).1
    linarith

end EliminateMultipleSmallDeg

/-! ### 4. Unique Small-Degree Vertex Theorems -/

section MainTheorems

/-- Explicit-constant form: for any `c` with `0 < c ≤ smallDegConst α β γ`, every sufficiently
large connected maximizer `G` has `(smallDegFinset G c).card = 1`. -/
theorem card_smallDegFinset_eq_one_of_le_smallDegConst {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) {c : ℝ} (hc0 : 0 < c)
    (hc_le : c ≤ smallDegConst α β γ) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
        (smallDegFinset G c).card = 1 := by
  obtain ⟨N₁, hN₁⟩ := card_smallDegFinset_le_one_of_threshold hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hc0 hc_le
  obtain ⟨N₂, hN₂⟩ := exists_vertex_degree_lt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hc0
  refine ⟨max N₁ N₂, fun {V} _ _ hN G _ hmax ↦ ?_⟩
  have hle1 : (smallDegFinset G c).card ≤ 1 := hN₁ ((le_max_left _ _).trans hN) G hmax
  obtain ⟨w, hw⟩ := hN₂ ((le_max_right _ _).trans hN) G hmax
  have hge1 : 1 ≤ (smallDegFinset G c).card :=
    Finset.card_pos.mpr ⟨w, mem_smallDegFinset_iff.mpr hw⟩
  omega

/-- Existence of a uniform linear threshold `c₀ > 0` below which every sufficiently large
connected maximizer `G` satisfies `(smallDegFinset G c).card = 1`. -/
theorem exists_threshold_card_smallDegFinset_eq_one {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
          (smallDegFinset G c).card = 1 :=
  ⟨smallDegConst α β γ, smallDegConst_pos hα1 hγ0 hγ1 hβγ0,
    fun _ hc0 hc_le ↦ card_smallDegFinset_eq_one_of_le_smallDegConst hα0 hα1 hγ0 hγ1 hβγ0 hβγ1
      hc0 hc_le⟩

/-- Uniqueness of the small-degree vertex: there exists `c₀ > 0` such that for every `c` with
`0 < c ≤ c₀` and every sufficiently large connected maximizer `G`, there exists a unique vertex
`w : V` of degree strictly below `c * |V|`. -/
theorem exists_unique_small_degree_vertex {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsConnectedMaximizer G α β γ →
          ∃! w : V, (G.degree w : ℝ) < c * (Fintype.card V : ℝ) := by
  obtain ⟨c₀, hc₀, hcard⟩ :=
    exists_threshold_card_smallDegFinset_eq_one hα0 hα1 hγ0 hγ1 hβγ0 hβγ1
  refine ⟨c₀, hc₀, fun c hc0 hc_le ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hcard c hc0 hc_le
  refine ⟨N₀, fun {V} _ _ hN G _ hmax ↦ ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hN₀ hN G hmax)
  refine ⟨w, mem_smallDegFinset_iff.mp (hw ▸ Finset.mem_singleton_self w), fun u hu ↦ ?_⟩
  have hu_mem : u ∈ ({w} : Finset V) := hw ▸ mem_smallDegFinset_iff.mpr hu
  exact Finset.mem_singleton.mp hu_mem

/-- Uniform $o(n)$-degree separation for connected maximizers: there exists `c₀ > 0` such that for
every `ε > 0`, for all sufficiently large `|V|` and every connected maximizer `G`, there is a unique
vertex `w : V` of degree strictly below `c₀ * |V|`, and this vertex simultaneously has degree
strictly below `ε * |V|` while every `u ≠ w` has degree at least `c₀ * |V|`. -/
theorem exists_unique_vertex_degree_o_n {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) :
    ∃ c₀ > 0, ∀ ε > 0, ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        IsConnectedMaximizer G α β γ →
          ∃! w : V, (G.degree w : ℝ) < c₀ * (Fintype.card V : ℝ) ∧
            (G.degree w : ℝ) < ε * (Fintype.card V : ℝ) ∧
            ∀ u : V, u ≠ w → c₀ * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) := by
  let c₀ : ℝ := smallDegConst α β γ
  have hc₀_pos : 0 < c₀ := smallDegConst_pos hα1 hγ0 hγ1 hβγ0
  obtain ⟨N₁, hN₁⟩ :=
    card_smallDegFinset_eq_one_of_le_smallDegConst hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hc₀_pos le_rfl
  refine ⟨c₀, hc₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := exists_vertex_degree_lt hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 (lt_min hε hc₀_pos)
  refine ⟨max N₁ N₂, fun {V} _ _ hN G _ hmax ↦ ?_⟩
  obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp (hN₁ ((le_max_left _ _).trans hN) G hmax)
  obtain ⟨w', hw'_lt⟩ := hN₂ ((le_max_right _ _).trans hN) G hmax
  have hw'_c₀ : (G.degree w' : ℝ) < c₀ * (Fintype.card V : ℝ) :=
    hw'_lt.trans_le (mul_le_mul_of_nonneg_right (min_le_right ε c₀) (Nat.cast_nonneg _))
  have hw'_eq : w' = w := by
    have hmem : w' ∈ ({w} : Finset V) := hw_sing ▸ mem_smallDegFinset_iff.mpr hw'_c₀
    exact Finset.mem_singleton.mp hmem
  have hw_ε : (G.degree w : ℝ) < ε * (Fintype.card V : ℝ) := by
    rw [← hw'_eq]
    exact hw'_lt.trans_le (mul_le_mul_of_nonneg_right (min_le_left ε c₀) (Nat.cast_nonneg _))
  have hw_c₀ : (G.degree w : ℝ) < c₀ * (Fintype.card V : ℝ) := hw'_eq ▸ hw'_c₀
  have hother : ∀ u : V, u ≠ w → c₀ * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) := fun u huw ↦
    le_degree_of_not_mem_smallDegFinset (by rw [hw_sing]; exact Finset.notMem_singleton.mpr huw)
  refine ⟨w, ⟨hw_c₀, hw_ε, hother⟩, fun u hu ↦ ?_⟩
  have hu_mem : u ∈ ({w} : Finset V) := hw_sing ▸ mem_smallDegFinset_iff.mpr hu.1
  exact Finset.mem_singleton.mp hu_mem

end MainTheorems

end Papers.arxiv_2412_14789
