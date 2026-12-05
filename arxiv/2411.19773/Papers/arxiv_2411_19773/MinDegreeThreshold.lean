module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Allan Lo, Cong Luo,
   Jie Ma, and Yi Zhao, "Complete tripartite subgraphs of balanced tripartite graphs with large
   minimum degree", arXiv:2411.19773, https://arxiv.org/abs/2411.19773. Original paper copyright
   (c) 2024-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz
public import Papers.arxiv_2411_19773.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

/-!
# Minimum Degree Thresholds for Complete Equipartite Subgraphs of Balanced Tripartite Graphs

This module formalizes the minimum-degree thresholds guaranteeing triangles and complete
equipartite subgraphs $K_3(s)$ (`SimpleGraph.completeEquipartiteGraph 3 s`) in balanced tripartite
graphs $G = G_3(n)$ (`IsBalancedTripartite`) in Lean with standard axioms:

1. **Symmetric Kővári–Sós–Turán / Zarankiewicz bound**: upper bounds on
   `SimpleGraph.zarankiewicz m n s s` and on `#G.edgeFinset` for $K_{s, s}$-free bipartite graphs
   `G ≤ completeBipartiteGraph V W` when `1 ≤ s`.
2. **Oriented neighborhood double-counting and extremal triangle lower bounds**: maximizing
   $\sum_{x \in T} d_G^+(x)$ over $t$-element subsets $T \subseteq V_i$ produces
   $T_1 \subseteq V_1$ and $t$-element in-neighborhood subsets $T_x \subseteq N_G^-(x)$
   satisfying $t^3 \le \sum_{x \in T_1} \sum_{y \in T_x} T_G(xy)$, yielding the
   Bollobás–Erdős–Szemerédi bound $t^3 \le f(n, t)$
   (`pow_three_le_minTrianglesBalancedTripartite`), Graver's theorem that $\delta(G) \ge n + 1$
   forces a triangle in $G_3(n)$, and a matching $\delta(G) = n$ triangle-free sharpness
   construction for every $n \in \mathbb{N}$.
3. **Improved minimum-degree threshold for $K_3(s)$ and the octahedron $K_3(2)$**: discrete
   convexity of $\binom{\cdot}{s}$, averaging over $s$-element subsets of $V_2$, and the symmetric
   Zarankiewicz bound prove that every balanced tripartite graph $G = G_3(n)$ with $n \ge 1$ and
   $\delta(G) \ge n + 2 (s - 1)^{1 / (s + 1)} n^{1 - 1 / (s(s + 1))}$ contains $K_3(s)$ (hence in
   particular the asymptotic `∃ n₀` threshold and the octahedral specialization
   $\delta(G) \ge n + 2 n^{5/6} \implies K_3(2) \sqsubseteq G$).
4. **Asymptotic Bhalkikar–Zhao threshold**: for every $s \ge 2$ and $\varepsilon > 0$,
   $1 - 1 / (s(s + 1)) < 1 - 1 / (3 s^2)$ yields the Bhalkikar–Zhao threshold
   $\delta(G) \ge n + (1 + \varepsilon)(s - 1)^{1 / (3 s^2)} n^{1 - 1 / (3 s^2)}$ (and
   $n + (1 + \varepsilon) n^{11 / 12}$ for $s = 2$) as a corollary.
5. **Intended-domain non-vacuity and sharpness witnesses**: explicit verification that
   `completeEquipartiteGraph 3 n` satisfies all hypotheses of the $K_3(s)$ threshold whenever
   $n \ge (2^{s + 1}(s - 1))^s$ ($n \ge 64$ for $s = 2$), and that $n \ge 1$ is sharp at $n = 0$.

## Main declarations

- **Symmetric Zarankiewicz bounds**:
  `zarankiewicz_symm_le`,
  `card_edgeFinset_le_of_free_completeBipartiteGraph_symm`.
- **Double-counting triangle bounds & Graver's theorem**:
  `IsTripartiteWith.sum_edgeTriangleCount_eq_card_cliqueFinset_three`,
  `IsBalancedTripartiteWith.exists_shift_pow_three_le_sum_edgeTriangleCount`,
  `pow_three_le_card_cliqueFinset_three_of_isBalancedTripartite`,
  `pow_three_le_minTrianglesBalancedTripartite`,
  `not_cliqueFree_three_of_isBalancedTripartite`,
  `completeEquipartiteGraph_three_one_isContained_of_isBalancedTripartite`,
  `exists_isBalancedTripartite_minDegree_eq_cliqueFree_three`.
- **$K_3(s)$ and $K_3(2)$ minimum-degree thresholds**:
  `completeEquipartiteGraph_three_isContained_of_minDegree`,
  `eventually_completeEquipartiteGraph_three_isContained_of_minDegree`,
  `completeEquipartiteGraph_three_two_isContained_of_minDegree`,
  `eventually_completeEquipartiteGraph_three_two_isContained_of_minDegree`.
- **Bhalkikar–Zhao thresholds**:
  `eventually_completeEquipartiteGraph_three_isContained_bhalkikar_zhao`,
  `eventually_completeEquipartiteGraph_three_two_isContained_bhalkikar_zhao`.
- **Non-vacuity and boundary sharpness**:
  `isBalancedTripartite_and_minDegree_completeEquipartiteGraph_three`,
  `isBalancedTripartite_and_minDegree_completeEquipartiteGraph_three_two`,
  `not_completeEquipartiteGraph_three_isContained_zero`.

## Source correspondence

Corresponds to `revised_mindegree_triangles.tex`:
- Section 1, Graver's theorem and sharpness (line 98):
  `not_cliqueFree_three_of_isBalancedTripartite`,
  `completeEquipartiteGraph_three_one_isContained_of_isBalancedTripartite`,
  `exists_isBalancedTripartite_minDegree_eq_cliqueFree_three`.
- Section 1, `\label{thmzhao}` (Bhalkikar–Zhao):
  `eventually_completeEquipartiteGraph_three_isContained_bhalkikar_zhao`,
  `eventually_completeEquipartiteGraph_three_two_isContained_bhalkikar_zhao`.
- Section 1, `\label{thmk3s}` (and Section 2 proof):
  `completeEquipartiteGraph_three_isContained_of_minDegree`,
  `eventually_completeEquipartiteGraph_three_isContained_of_minDegree`,
  `completeEquipartiteGraph_three_two_isContained_of_minDegree`,
  `eventually_completeEquipartiteGraph_three_two_isContained_of_minDegree`.
- Section 1, Bollobás–Erdős–Szemerédi bound $f(n, t) \ge t^3$ (line 127):
  `pow_three_le_card_cliqueFinset_three_of_isBalancedTripartite`,
  `pow_three_le_minTrianglesBalancedTripartite`.
- Section 2, `\label{Zarankiewicz}` (under the paper's positive-integer `1 ≤ s` convention for
  $K_{s, s}$):
  `zarankiewicz_symm_le`,
  `card_edgeFinset_le_of_free_completeBipartiteGraph_symm`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

/-! ### 1. Symmetric Kővári–Sós–Turán / Zarankiewicz Bounds -/

section Zarankiewicz

/-- Symmetric Kővári–Sós–Turán upper bound on the Zarankiewicz number `zarankiewicz m n s s` for
`1 ≤ s`. -/
theorem zarankiewicz_symm_le (m n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (zarankiewicz m n s s : ℝ) ≤
      ((s : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
        ((s : ℝ) - 1) * (n : ℝ) :=
  zarankiewicz_le m n s s hs hs

/-- Symmetric Kővári–Sós–Turán upper bound on the edge count of any $K_{s, s}$-free bipartite
subgraph `G ≤ completeBipartiteGraph V W` for `1 ≤ s`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph_symm {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {s : ℕ} (hs : 1 ≤ s)
    (hG : G ≤ completeBipartiteGraph V W)
    (hfree : (completeBipartiteGraph (Fin s) (Fin s)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((s : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V : ℝ) *
        (Fintype.card W : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (Fintype.card W : ℝ) :=
  card_edgeFinset_le_of_free_completeBipartiteGraph hs hs hG hfree

end Zarankiewicz

/-! ### 2. Oriented Neighborhood Double Counting, BES Bound, and Graver's Theorem -/

section DoubleCountingTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem zmod_three_zero_sub_one : (0 : ZMod 3) - 1 = 2 := by decide
private theorem zmod_three_zero_add_one : (0 : ZMod 3) + 1 = 1 := by decide
private theorem zmod_three_two_sub_one : (2 : ZMod 3) - 1 = 1 := by decide

private theorem filter_part_one_eq_outNeighbors_inter_inNeighbors {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P)
    {x y : V} (hx : x ∈ P 0) (hy : y ∈ P 2) :
    (P 1).filter (fun z ↦ G.Adj x z ∧ G.Adj y z) = outNeighbors G P x ∩ inNeighbors G P y := by
  ext z
  have hy' : y ∈ P 2 := hy
  rw [Finset.mem_filter, Finset.mem_inter, mem_outNeighbors_of_mem hP hx,
    mem_inNeighbors_of_mem hP hy', zmod_three_zero_add_one, zmod_three_two_sub_one]
  tauto

/-- In any tripartite graph with tripartition `P`, summing `edgeTriangleCount G x y` over
`x ∈ P 0` and `y ∈ P 2` equals the total number of triangles `#(G.cliqueFinset 3)`. -/
theorem IsTripartiteWith.sum_edgeTriangleCount_eq_card_cliqueFinset_three
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} (hP : IsTripartiteWith G P) :
    ∑ x ∈ P 0, ∑ y ∈ P 2, edgeTriangleCount G x y = #(G.cliqueFinset 3) := by
  rw [hP.card_cliqueFinset_three]
  have hterm : ∀ x ∈ P 0, ∀ y ∈ P 2,
      edgeTriangleCount G x y =
        #((P 1).filter fun z ↦ G.Adj x z ∧ G.Adj z y ∧ G.Adj x y) := fun x hx y hy ↦ by
    by_cases hxy : G.Adj x y
    · have hy0 : y ∈ P ((0 : ZMod 3) - 1) := by rwa [zmod_three_zero_sub_one]
      rw [hP.edgeTriangleCount_eq_card_outNeighbors_inter_inNeighbors hx hy0 hxy,
        ← filter_part_one_eq_outNeighbors_inter_inNeighbors hP hx hy]
      congr 1; ext z; simp only [Finset.mem_filter, hxy, and_true, G.adj_comm]
    · rw [edgeTriangleCount_of_not_adj hxy]
      symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _ h; exact hxy h.2.2
  calc
    ∑ x ∈ P 0, ∑ y ∈ P 2, edgeTriangleCount G x y
      = ∑ x ∈ P 0, ∑ y ∈ P 2, #((P 1).filter fun z ↦ G.Adj x z ∧ G.Adj z y ∧ G.Adj x y) :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy
    _ = ∑ x ∈ P 0, ∑ y ∈ P 2, ∑ z ∈ P 1,
          if G.Adj x z ∧ G.Adj z y ∧ G.Adj x y then 1 else 0 := by
        simp_rw [Finset.card_filter]
    _ = ∑ x ∈ P 0, ∑ z ∈ P 1, ∑ y ∈ P 2,
          if G.Adj x z ∧ G.Adj z y ∧ G.Adj x y then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = #{p ∈ P 0 ×ˢ (P 1 ×ˢ P 2) | G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2} := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_product]

/-- Oriented neighborhood double-counting lemma: if `G` is `n`-balanced tripartite with `P`,
`1 ≤ t`, and `n + t ≤ G.minDegree`, then after a cyclic shift `P' = shiftTripartition P i₀` there
exist `T₁ ⊆ P' 0` of size `t` and a family `T_in : V → Finset V` with
`T_in x ⊆ inNeighbors G P' x` and `#(T_in x) = t` for every `x ∈ T₁` such that
`t ^ 3 ≤ ∑ x ∈ T₁, ∑ y ∈ T_in x, edgeTriangleCount G x y`. -/
theorem IsBalancedTripartiteWith.exists_shift_pow_three_le_sum_edgeTriangleCount
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V} {n t : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (ht : 1 ≤ t) (hdeg : n + t ≤ G.minDegree) :
    ∃ (i₀ : ZMod 3) (T₁ : Finset V) (T_in : V → Finset V),
      T₁ ⊆ shiftTripartition P i₀ 0 ∧ #T₁ = t ∧
      (∀ x ∈ T₁, T_in x ⊆ inNeighbors G (shiftTripartition P i₀) x ∧ #(T_in x) = t) ∧
      t ^ 3 ≤ ∑ x ∈ T₁, ∑ y ∈ T_in x, edgeTriangleCount G x y := by
  have hmin_le : G.minDegree ≤ 2 * n := hP.minDegree_le
  have htn : t ≤ n := by omega
  have hn : 1 ≤ n := by omega
  have _ : Nonempty V := hP.nonempty_verts hn
  have hP_bal : ∀ i : ZMod 3, #(P i) = n := (isBalancedTripartiteWith_iff.mp hP).2
  have hP_tri : IsTripartiteWith G P := (isBalancedTripartiteWith_iff.mp hP).1
  let candidates : Finset (Finset V) :=
    (Finset.univ : Finset (ZMod 3)).biUnion fun i ↦ (P i).powersetCard t
  have hcand_ne : candidates.Nonempty := by
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq (htn.trans_eq (hP_bal 0).symm)
    exact ⟨T₀, Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_univ 0, Finset.mem_powersetCard.mpr ⟨hT₀_sub, hT₀_card⟩⟩⟩
  obtain ⟨T₁, hT₁_mem, hT₁_max⟩ :=
    Finset.exists_max_image candidates (fun T ↦ ∑ x ∈ T, outDegree G P x) hcand_ne
  obtain ⟨i₀, -, hT₁_pow⟩ := Finset.mem_biUnion.mp hT₁_mem
  obtain ⟨hT₁_sub0, hT₁_card⟩ := Finset.mem_powersetCard.mp hT₁_pow
  let P' : ZMod 3 → Finset V := shiftTripartition P i₀
  have hP' : IsBalancedTripartiteWith G P' n := hP.shift i₀
  have hP'_tri : IsTripartiteWith G P' := (isBalancedTripartiteWith_iff.mp hP').1
  have hT₁_sub : T₁ ⊆ P' 0 := by simpa [P'] using hT₁_sub0
  have hin_ge : ∀ v : V, t ≤ #(inNeighbors G P' v) := fun v ↦ by
    rw [← inDegree_def G P' v]
    have hsum := outDegree_add_inDegree_eq_degree hP'_tri v
    have hout_le := outDegree_le_of_isBalancedTripartiteWith hP' v
    have hv_deg := hdeg.trans (G.minDegree_le_degree v)
    omega
  let T_in : V → Finset V := fun x ↦
    Classical.choose (Finset.exists_subset_card_eq (hin_ge x))
  have hT_in_spec : ∀ x : V, T_in x ⊆ inNeighbors G P' x ∧ #(T_in x) = t := fun x ↦
    Classical.choose_spec (Finset.exists_subset_card_eq (hin_ge x))
  have hT_in_le : ∀ x ∈ T₁, ∑ y ∈ T_in x, outDegree G P' y ≤ ∑ z ∈ T₁, outDegree G P' z := by
    intro x hx
    have hsub_P2 : T_in x ⊆ P' 2 := by
      intro y hy
      have hy_in := (hT_in_spec x).1 hy
      rw [mem_inNeighbors_of_mem hP'_tri (hT₁_sub hx), zmod_three_zero_sub_one] at hy_in
      exact hy_in.2
    have hmem_cand : T_in x ∈ candidates := by
      refine Finset.mem_biUnion.mpr ⟨2 + i₀, Finset.mem_univ _, Finset.mem_powersetCard.mpr ?_⟩
      exact ⟨by simpa [P'] using hsub_P2, (hT_in_spec x).2⟩
    simpa [P'] using hT₁_max (T_in x) hmem_cand
  have hpair_bound : ∀ x ∈ T₁, ∀ y ∈ T_in x,
      (t : ℤ) + (outDegree G P' x : ℤ) - (outDegree G P' y : ℤ) ≤
        (edgeTriangleCount G x y : ℤ) := by
    intro x hx y hy
    have hy_in := (hT_in_spec x).1 hy
    rw [mem_inNeighbors_of_mem hP'_tri (hT₁_sub hx)] at hy_in
    have htri_le := hP'.add_sub_le_edgeTriangleCount_of_mem_sub_one (hT₁_sub hx) hy_in.2 hy_in.1
    have hsum_y := outDegree_add_inDegree_eq_degree hP'_tri y
    have hy_deg := hdeg.trans (G.minDegree_le_degree y)
    omega
  have hinner : ∀ x ∈ T₁,
      (t : ℤ) ^ 2 + (t : ℤ) * (outDegree G P' x : ℤ) - ∑ z ∈ T₁, (outDegree G P' z : ℤ) ≤
        ∑ y ∈ T_in x, (edgeTriangleCount G x y : ℤ) := by
    intro x hx
    have hsum_y : ∑ y ∈ T_in x, ((t : ℤ) + (outDegree G P' x : ℤ) - (outDegree G P' y : ℤ)) ≤
        ∑ y ∈ T_in x, (edgeTriangleCount G x y : ℤ) :=
      Finset.sum_le_sum fun y hy ↦ hpair_bound x hx y hy
    have hlhs : ∑ y ∈ T_in x, ((t : ℤ) + (outDegree G P' x : ℤ) - (outDegree G P' y : ℤ)) =
        (t : ℤ) ^ 2 + (t : ℤ) * (outDegree G P' x : ℤ) -
          ∑ y ∈ T_in x, (outDegree G P' y : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, (hT_in_spec x).2, nsmul_eq_mul]
      ring
    have hmax_z : (∑ y ∈ T_in x, (outDegree G P' y : ℤ)) ≤
        ∑ z ∈ T₁, (outDegree G P' z : ℤ) := by exact_mod_cast hT_in_le x hx
    linarith
  have houter : (t : ℤ) ^ 3 ≤ ∑ x ∈ T₁, ∑ y ∈ T_in x, (edgeTriangleCount G x y : ℤ) := by
    have hsum_x := Finset.sum_le_sum hinner
    have hlhs : ∑ x ∈ T₁, ((t : ℤ) ^ 2 + (t : ℤ) * (outDegree G P' x : ℤ) -
          ∑ z ∈ T₁, (outDegree G P' z : ℤ)) =
        (t : ℤ) ^ 3 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.sum_const, hT₁_card, nsmul_eq_mul, nsmul_eq_mul]
      ring
    linarith
  exact ⟨i₀, T₁, T_in, hT₁_sub, hT₁_card, fun x _ ↦ hT_in_spec x, by exact_mod_cast houter⟩

/-- Every `n`-balanced tripartite graph `G` with `n + t ≤ G.minDegree` contains at least `t ^ 3`
triangles. -/
theorem pow_three_le_card_cliqueFinset_three_of_isBalancedTripartite
    {G : SimpleGraph V} [DecidableRel G.Adj] {n t : ℕ}
    (hG : IsBalancedTripartite G n) (hdeg : n + t ≤ G.minDegree) :
    t ^ 3 ≤ #(G.cliqueFinset 3) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · obtain ⟨P, hP⟩ := isBalancedTripartite_iff.mp hG
    obtain ⟨i₀, T₁, T_in, hT₁_sub, -, hT_in, hsum⟩ :=
      hP.exists_shift_pow_three_le_sum_edgeTriangleCount ht hdeg
    let P' := shiftTripartition P i₀
    have hP'_tri : IsTripartiteWith G P' := (isBalancedTripartiteWith_iff.mp (hP.shift i₀)).1
    have hT_sub2 : ∀ x ∈ T₁, T_in x ⊆ P' 2 := fun x hx y hy ↦ by
      have hy_in := (hT_in x hx).1 hy
      rw [mem_inNeighbors_of_mem hP'_tri (hT₁_sub hx), zmod_three_zero_sub_one] at hy_in
      exact hy_in.2
    calc
      t ^ 3 ≤ ∑ x ∈ T₁, ∑ y ∈ T_in x, edgeTriangleCount G x y := hsum
      _ ≤ ∑ x ∈ T₁, ∑ y ∈ P' 2, edgeTriangleCount G x y :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum_of_subset (hT_sub2 x hx)
      _ ≤ ∑ x ∈ P' 0, ∑ y ∈ P' 2, edgeTriangleCount G x y :=
          Finset.sum_le_sum_of_subset hT₁_sub
      _ = #(G.cliqueFinset 3) := hP'_tri.sum_edgeTriangleCount_eq_card_cliqueFinset_three

/-- Bollobás–Erdős–Szemerédi lower bound on the extremal triangle function: for `t ≤ n`,
`t ^ 3 ≤ minTrianglesBalancedTripartite n t`. -/
theorem pow_three_le_minTrianglesBalancedTripartite {n t : ℕ} (ht : t ≤ n) :
    t ^ 3 ≤ minTrianglesBalancedTripartite n t := by
  rw [le_minTrianglesBalancedTripartite_iff ht]
  intro G _ hle hdeg
  exact pow_three_le_card_cliqueFinset_three_of_isBalancedTripartite
    (isBalancedTripartite_of_le_completeEquipartiteGraph_three hle) hdeg

/-- Graver's theorem: every `n`-balanced tripartite graph `G` with minimum degree at least `n + 1`
contains a triangle (`¬ G.CliqueFree 3`). -/
theorem not_cliqueFree_three_of_isBalancedTripartite
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hG : IsBalancedTripartite G n) (hdeg : n + 1 ≤ G.minDegree) :
    ¬ G.CliqueFree 3 := by
  have h1 : 1 ≤ #(G.cliqueFinset 3) := by
    simpa using pow_three_le_card_cliqueFinset_three_of_isBalancedTripartite hG hdeg
  rw [← cliqueFinset_eq_empty_iff]
  exact Finset.card_pos.mp (by omega) |>.ne_empty

/-- Equipartite form of Graver's theorem: every `n`-balanced tripartite graph `G` with minimum
degree at least `n + 1` contains a copy of `completeEquipartiteGraph 3 1`. -/
theorem completeEquipartiteGraph_three_one_isContained_of_isBalancedTripartite
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hG : IsBalancedTripartite G n) (hdeg : n + 1 ≤ G.minDegree) :
    completeEquipartiteGraph 3 1 ⊑ G := by
  obtain ⟨P, hP⟩ := isBalancedTripartite_iff.mp hG
  have hP_tri : IsTripartiteWith G P := (isBalancedTripartiteWith_iff.mp hP).1
  have hpos : 0 < #(G.cliqueFinset 3) := by
    have h1 := pow_three_le_card_cliqueFinset_three_of_isBalancedTripartite hG hdeg
    omega
  rw [hP_tri.card_cliqueFinset_three, Finset.card_pos] at hpos
  obtain ⟨⟨a, b, c⟩, hp⟩ := hpos
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  refine completeEquipartiteGraph_three_isContained_of_parts (A := {a}) (B := {b}) (C := {c})
    (by simp) (by simp) (by simp) ?_ ?_ ?_
  · intro u hu w hw; simp_all
  · intro u hu w hw; simp_all
  · intro u hu w hw; simp_all

/-- Sharpness of Graver's minimum-degree bound: for every `n : ℕ`, there exists a spanning
subgraph `G ≤ completeEquipartiteGraph 3 n` with `IsBalancedTripartite G n` and `G.minDegree = n`
that is triangle-free (`G.CliqueFree 3` and `¬ (completeEquipartiteGraph 3 1 ⊑ G)`). -/
theorem exists_isBalancedTripartite_minDegree_eq_cliqueFree_three (n : ℕ) :
    ∃ (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj),
      IsBalancedTripartite G n ∧ G.minDegree = n ∧
        G.CliqueFree 3 ∧ ¬ (completeEquipartiteGraph 3 1 ⊑ G) := by
  let G : SimpleGraph (Fin 3 × Fin n) := {
    Adj p q := p.1 ≠ q.1 ∧ (p.1 = 1 ∨ q.1 = 1)
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩
  }
  let instG : DecidableRel G.Adj := fun p q ↦ by dsimp [G]; infer_instance
  have hle : G ≤ completeEquipartiteGraph 3 n := fun _ _ h ↦ h.1
  have hbal : IsBalancedTripartite G n :=
    isBalancedTripartite_of_le_completeEquipartiteGraph_three hle
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hdeg_zero : ∀ j : Fin n, G.degree (0, j) = n := fun j ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (0, j) = equipartiteTripartition n 1 := by
      ext ⟨i, k⟩
      fin_cases i <;> simp [G, mem_equipartiteTripartition_iff, h21]
    rw [hnb, card_equipartiteTripartition]
  have hdeg_two : ∀ j : Fin n, G.degree (2, j) = n := fun j ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (2, j) = equipartiteTripartition n 1 := by
      ext ⟨i, k⟩
      fin_cases i <;> simp [G, mem_equipartiteTripartition_iff, h21]
    rw [hnb, card_equipartiteTripartition]
  have hdeg_ge : ∀ p : Fin 3 × Fin n, n ≤ G.degree p := fun ⟨i, j⟩ ↦ by
    fin_cases i
    · exact (hdeg_zero j).ge
    · have hsub : equipartiteTripartition n 0 ⊆ G.neighborFinset (1, j) := by
        intro ⟨i', k⟩ hx
        have hi' : (i'.val : ZMod 3) = 0 := mem_equipartiteTripartition_iff.mp hx
        fin_cases i' <;> simp [G] at hi' ⊢
      calc
        n = #(equipartiteTripartition n 0) := (card_equipartiteTripartition n 0).symm
        _ ≤ #(G.neighborFinset (1, j)) := Finset.card_le_card hsub
        _ = G.degree (1, j) := G.card_neighborFinset_eq_degree (1, j)
    · exact (hdeg_two j).ge
  have hmin : G.minDegree = n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty (Fin 3 × Fin 0) := inferInstance
      simp
    · have _ : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
      apply le_antisymm
      · exact (G.minDegree_le_degree (0, ⟨0, hn⟩)).trans_eq (hdeg_zero ⟨0, hn⟩)
      · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
        rw [hv]; exact hdeg_ge v
  have hcf : G.CliqueFree 3 := by
    rw [← cliqueFinset_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := hs
    rcases p with ⟨i₁, _⟩; rcases q with ⟨i₂, _⟩; rcases r with ⟨i₃, _⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> simp [G] at hpq hpr hqr
  have hnot_k31 : ¬ (completeEquipartiteGraph 3 1 ⊑ G) := by
    intro hcont
    have hcf_k31 : (completeEquipartiteGraph 3 1).CliqueFree 3 := hcf.comap hcont
    have hcard : #((completeEquipartiteGraph 3 1).cliqueFinset 3) = 1 := by simp
    rw [← cliqueFinset_eq_empty_iff] at hcf_k31
    simp [hcf_k31] at hcard
  exact ⟨G, instG, hbal, hmin, hcf, hnot_k31⟩

end DoubleCountingTriangles

/-! ### 3. Minimum Degree Threshold for $K_3(s)$ and the Octahedron $K_3(2)$ -/

section MinDegreeThreshold

private lemma sub_mul_choose_le_choose_sub (a t r : ℕ) :
    ((a : ℤ) - (t : ℤ)) * (t.choose r : ℤ) ≤
      (a.choose (r + 1) : ℤ) - (t.choose (r + 1) : ℤ) := by
  let f : ℕ → ℤ := fun k ↦ (k.choose (r + 1) : ℤ)
  have hstep : ∀ k : ℕ, f (k + 1) - f k = (k.choose r : ℤ) := fun k ↦ by
    dsimp [f]
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rcases le_total t a with hta | hat
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hta
    have htel : ∑ k ∈ Finset.range d, (f (t + k + 1) - f (t + k)) = f (t + d) - f t := by
      simpa [add_assoc] using Finset.sum_range_sub (fun k ↦ f (t + k)) d
    have hmono : ∑ _k ∈ Finset.range d, (t.choose r : ℤ) ≤
        ∑ k ∈ Finset.range d, (f (t + k + 1) - f (t + k)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hstep]
      exact_mod_cast Nat.choose_le_choose r (Nat.le_add_right t k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, htel] at hmono
    dsimp [f] at hmono
    push_cast
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hat
    have htel : ∑ k ∈ Finset.range d, (f (a + k + 1) - f (a + k)) = f (a + d) - f a := by
      simpa [add_assoc] using Finset.sum_range_sub (fun k ↦ f (a + k)) d
    have hmono : ∑ k ∈ Finset.range d, (f (a + k + 1) - f (a + k)) ≤
        ∑ _k ∈ Finset.range d, ((a + d).choose r : ℤ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [hstep]
      exact_mod_cast Nat.choose_le_choose r (by have := Finset.mem_range.mp hk; omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, htel] at hmono
    dsimp [f] at hmono
    push_cast
    linarith

private lemma card_mul_choose_le_sum_choose {ι : Type*} (I : Finset ι) (g : ι → ℕ)
    {t s : ℕ} (hs : 1 ≤ s) (hsum : #I * t ≤ ∑ p ∈ I, g p) :
    #I * t.choose s ≤ ∑ p ∈ I, (g p).choose s := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 1 r]
  have hpt : ∀ p ∈ I,
      ((g p : ℤ) - (t : ℤ)) * (t.choose r : ℤ) ≤
        ((g p).choose (r + 1) : ℤ) - (t.choose (r + 1) : ℤ) :=
    fun p _ ↦ sub_mul_choose_le_choose_sub (g p) t r
  have hsum_z := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_z
  have hdiff_nonneg : (0 : ℤ) ≤ (∑ p ∈ I, (g p : ℤ)) - (#I : ℤ) * (t : ℤ) := by
    have : ((#I * t : ℕ) : ℤ) ≤ ∑ p ∈ I, (g p : ℤ) := by exact_mod_cast hsum
    push_cast at this; linarith
  have hprod_nonneg : (0 : ℤ) ≤
      ((∑ p ∈ I, (g p : ℤ)) - (#I : ℤ) * (t : ℤ)) * (t.choose r : ℤ) :=
    mul_nonneg hdiff_nonneg (Nat.cast_nonneg _)
  have hfinal : (#I : ℤ) * (t.choose (r + 1) : ℤ) ≤ ∑ p ∈ I, ((g p).choose (r + 1) : ℤ) := by
    linarith
  exact_mod_cast hfinal

private lemma pow_le_two_pow_mul_factorial_mul_choose {t s : ℕ} (ht : 2 * (s - 1) ≤ t) :
    t ^ s ≤ 2 ^ s * s.factorial * t.choose s := by
  rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    t ^ s = ∏ _i ∈ Finset.range s, t := by simp
    _ ≤ ∏ i ∈ Finset.range s, (2 * (t - i)) := by
      refine Finset.prod_le_prod fun i hi ↦ ?_
      have := Finset.mem_range.mp hi
      omega
    _ = 2 ^ s * ∏ i ∈ Finset.range s, (t - i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma exists_subsets_of_completeBipartiteGraph_isContained {α β : Type*}
    {B : Finset α} {C : Finset β} {E : Finset (α × β)} {s : ℕ} (hs : 1 ≤ s)
    (hcont : completeBipartiteGraph (Fin s) (Fin s) ⊑ E.bipartiteGraph B C) :
    ∃ A ⊆ B, ∃ C' ⊆ C, #A = s ∧ #C' = s ∧ ∀ a ∈ A, ∀ c ∈ C', (a, c) ∈ E := by
  have hleft_case :
      ∀ (f : Copy (completeBipartiteGraph (Fin s) (Fin s)) (E.bipartiteGraph B C)) (b₀ : ↥B),
        f (Sum.inl ⟨0, hs⟩) = Sum.inl b₀ →
        ∃ A ⊆ B, ∃ C' ⊆ C, #A = s ∧ #C' = s ∧ ∀ a ∈ A, ∀ c ∈ C', (a, c) ∈ E := by
    intro f b₀ hb₀
    let i₀ : Fin s := ⟨0, hs⟩
    have hR : ∀ j : Fin s, ∃ c : ↥C, f (Sum.inr j) = Sum.inr c := fun j ↦ by
      have hadj : (E.bipartiteGraph B C).Adj (f (Sum.inl i₀)) (f (Sum.inr j)) :=
        f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
      rw [hb₀] at hadj
      rcases hfj : f (Sum.inr j) with b' | c
      · rw [hfj] at hadj; exact False.elim (bipartiteGraph_adj_inl_inl E B C b₀ b' hadj)
      · exact ⟨c, rfl⟩
    obtain ⟨c₀, hc₀⟩ := hR i₀
    have hL : ∀ i : Fin s, ∃ b : ↥B, f (Sum.inl i) = Sum.inl b := fun i ↦ by
      have hadj : (E.bipartiteGraph B C).Adj (f (Sum.inl i)) (f (Sum.inr i₀)) :=
        f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
      rw [hc₀] at hadj
      rcases hfi : f (Sum.inl i) with b | c'
      · exact ⟨b, rfl⟩
      · rw [hfi] at hadj; exact False.elim (bipartiteGraph_adj_inr_inr E B C c' c₀ hadj)
    let gL : Fin s → ↥B := fun i ↦ Classical.choose (hL i)
    have hgL : ∀ i : Fin s, f (Sum.inl i) = Sum.inl (gL i) :=
      fun i ↦ Classical.choose_spec (hL i)
    let gR : Fin s → ↥C := fun j ↦ Classical.choose (hR j)
    have hgR : ∀ j : Fin s, f (Sum.inr j) = Sum.inr (gR j) :=
      fun j ↦ Classical.choose_spec (hR j)
    have hgL_inj : Function.Injective fun i : Fin s ↦ (gL i).1 := fun i₁ i₂ heq ↦ by
      have hsub : gL i₁ = gL i₂ := Subtype.ext heq
      have hsum : Sum.inl (gL i₁) = (Sum.inl (gL i₂) : ↥B ⊕ ↥C) := congrArg Sum.inl hsub
      rw [← hgL i₁, ← hgL i₂] at hsum
      exact Sum.inl.inj (f.injective hsum)
    have hgR_inj : Function.Injective fun j : Fin s ↦ (gR j).1 := fun j₁ j₂ heq ↦ by
      have hsub : gR j₁ = gR j₂ := Subtype.ext heq
      have hsum : Sum.inr (gR j₁) = (Sum.inr (gR j₂) : ↥B ⊕ ↥C) := congrArg Sum.inr hsub
      rw [← hgR j₁, ← hgR j₂] at hsum
      exact Sum.inr.inj (f.injective hsum)
    let A : Finset α := Finset.univ.map ⟨fun i ↦ (gL i).1, hgL_inj⟩
    let C' : Finset β := Finset.univ.map ⟨fun j ↦ (gR j).1, hgR_inj⟩
    refine ⟨A, ?_, C', ?_, by simp [A], by simp [C'], ?_⟩
    · intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha; exact (gL i).2
    · intro c hc; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc; exact (gR j).2
    · intro a ha c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
      have hadj : (E.bipartiteGraph B C).Adj (f (Sum.inl i)) (f (Sum.inr j)) :=
        f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
      rwa [hgL i, hgR j, bipartiteGraph_adj_inl_inr] at hadj
  obtain ⟨f⟩ := hcont
  let i₀ : Fin s := ⟨0, hs⟩
  rcases h0 : f (Sum.inl i₀) with b₀ | c₀
  · exact hleft_case f b₀ h0
  · have hadj0 : (E.bipartiteGraph B C).Adj (f (Sum.inl i₀)) (f (Sum.inr i₀)) :=
      f.toHom.map_adj (by simp [completeBipartiteGraph_adj])
    rw [h0] at hadj0
    rcases hr0 : f (Sum.inr i₀) with b₀ | c'
    · let swapIso := completeBipartiteGraphSwapIso (Fin s) (Fin s)
      let f' : Copy (completeBipartiteGraph (Fin s) (Fin s)) (E.bipartiteGraph B C) :=
        ⟨f.toHom.comp swapIso.toHom, f.injective.comp swapIso.injective⟩
      have hf'0 : f' (Sum.inl i₀) = Sum.inl b₀ := hr0
      exact hleft_case f' b₀ hf'0
    · rw [hr0] at hadj0
      exact False.elim (bipartiteGraph_adj_inr_inr E B C c₀ c' hadj0)

private lemma two_mul_rpow_pow_succ {s : ℕ} (hs : 2 ≤ s) :
    (2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1))) ^ (s + 1) =
      2 ^ (s + 1) * ((s : ℝ) - 1) := by
  have hsr : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
  rw [mul_pow, ← Real.rpow_natCast (((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1))) (s + 1),
    ← Real.rpow_mul (by linarith : 0 ≤ (s : ℝ) - 1)]
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast, one_div_mul_cancel (by linarith : (s : ℝ) + 1 ≠ 0), Real.rpow_one]

private lemma threshold_ge_two_mul_pred {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hle : 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
      (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤ (n : ℝ)) :
    2 * (s - 1) ≤
      ⌈2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
        (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)))⌉₊ := by
  let C : ℝ := 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1))
  have hsr_ge2 : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
  have hsr_sub1 : (1 : ℝ) ≤ (s : ℝ) - 1 := by linarith
  have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hpow_split :
      (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) *
        (n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) = (n : ℝ) := by
    rw [← Real.rpow_add hnr_pos, sub_add_cancel, Real.rpow_one]
  have hC_le : C ≤ (n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) := by
    have h1 : C * (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤
        (n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) *
          (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) := by
      rwa [mul_comm ((n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)))), hpow_split]
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hnr_pos _)
  have hC_pow : C ^ (s + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
    have hp := pow_le_pow_left₀ hC_nonneg hC_le (s + 1)
    have hrhs : ((n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)))) ^ (s + 1) =
        (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
      rw [← Real.rpow_natCast _ (s + 1), ← Real.rpow_mul hnr_pos.le]
      congr 1
      have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
      rw [hcast]; field_simp [show (s : ℝ) + 1 ≠ 0 by linarith]
    rwa [hrhs] at hp
  have hC_pow_eq : C ^ (s + 1) = 2 ^ (s + 1) * ((s : ℝ) - 1) := two_mul_rpow_pow_succ hs
  have hnr_root_le : (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) ≤ (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hnr_ge1
      ((div_le_one (by linarith : 0 < (s : ℝ))).mpr (by linarith))
  have hs_le_n : (s : ℝ) - 1 ≤ (n : ℝ) := by
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ s + 1))
    have := mul_le_mul_of_nonneg_right h2pow (by linarith : 0 ≤ (s : ℝ) - 1)
    linarith
  have hprod_ge : ((2 * (s - 1) : ℕ) : ℝ) ≤
      C * (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    have hnr_pow_ge : ((s : ℝ) - 1) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤
        (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) := by
      have hexp : (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith)
      exact Real.rpow_le_rpow (by linarith) hs_le_n (by linarith)
    have hexp_ge1 : (1 : ℝ) ≤
        (1 : ℝ) / ((s : ℝ) + 1) + (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) := by
      have := one_div_le_one_div_of_le (by linarith : 0 < (s : ℝ) + 1)
        (by nlinarith : (s : ℝ) + 1 ≤ (s : ℝ) * ((s : ℝ) + 1))
      linarith
    calc
      2 * ((s : ℝ) - 1) = 2 * ((s : ℝ) - 1) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ 2 * ((s : ℝ) - 1) ^
            ((1 : ℝ) / ((s : ℝ) + 1) + (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hsr_sub1 hexp_ge1)
            (by positivity)
      _ = C * ((s : ℝ) - 1) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) := by
          dsimp [C]; rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < (s : ℝ) - 1)]
      _ ≤ C * (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hnr_pow_ge hC_nonneg
  exact Nat.cast_le.mp (hprod_ge.trans (Nat.le_ceil _))

private lemma kst_upper_lt_of_pow_le {n s t m : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (ht_ge : 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
      (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤ (t : ℝ))
    (hnat_prod : t ^ (s + 2) ≤ 2 ^ s * n ^ s * m) :
    ((s : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (n : ℝ) < (m : ℝ) := by
  let C : ℝ := 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1))
  let α : ℝ := 1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))
  have hsr_ge2 : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
  have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hCn_nonneg : 0 ≤ C * (n : ℝ) ^ α :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_pos_of_pos hnr_pos _).le
  have hs1_rpow : ((s : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) ≤ (s : ℝ) - 1 := by
    conv_rhs => rw [← Real.rpow_one ((s : ℝ) - 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      ((div_le_one (by linarith : 0 < (s : ℝ))).mpr (by linarith))
  have hk_le : ((s : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (t : ℝ) *
      (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤
      ((s : ℝ) - 1) * (t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by gcongr
  have hα_mul : α * ((s + 1 : ℕ) : ℝ) = (s : ℝ) + (1 - (1 : ℝ) / (s : ℝ)) := by
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hcast]; dsimp [α]
    field_simp [show (s : ℝ) ≠ 0 by linarith, show (s : ℝ) + 1 ≠ 0 by linarith]; ring
  have hnr_pow_eq :
      ((n : ℝ) ^ α) ^ (s + 1) = (n : ℝ) ^ s * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    rw [← Real.rpow_natCast _ (s + 1), ← Real.rpow_mul hnr_pos.le, hα_mul,
      Real.rpow_add hnr_pos, Real.rpow_natCast]
  have ht_s1 : (2 ^ s * (n : ℝ) ^ s) * (2 * ((s : ℝ) - 1) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) ≤
      (t : ℝ) ^ (s + 1) := by
    have hp := pow_le_pow_left₀ hCn_nonneg ht_ge (s + 1)
    rw [mul_pow, two_mul_rpow_pow_succ hs, hnr_pow_eq] at hp
    have halg : 2 ^ (s + 1) * ((s : ℝ) - 1) *
        ((n : ℝ) ^ s * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) =
        (2 ^ s * (n : ℝ) ^ s) * (2 * ((s : ℝ) - 1) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) := by ring
    rwa [halg] at hp
  have hm_lower :
      2 * ((s : ℝ) - 1) * (t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) ≤ (m : ℝ) := by
    have hc : ((t ^ (s + 2) : ℕ) : ℝ) ≤ ((2 ^ s * n ^ s * m : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_prod
    push_cast at hc
    have hmul_t : (2 ^ s * (n : ℝ) ^ s) *
        (2 * ((s : ℝ) - 1) * (t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ))) ≤
          (t : ℝ) ^ (s + 2) := by
      calc
        (2 ^ s * (n : ℝ) ^ s) *
            (2 * ((s : ℝ) - 1) * (t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)))
          = (t : ℝ) * ((2 ^ s * (n : ℝ) ^ s) *
              (2 * ((s : ℝ) - 1) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)))) := by ring
        _ ≤ (t : ℝ) * (t : ℝ) ^ (s + 1) := mul_le_mul_of_nonneg_left ht_s1 (Nat.cast_nonneg t)
        _ = (t : ℝ) ^ (s + 2) := by ring
    exact le_of_mul_le_mul_left (hmul_t.trans hc) (by positivity)
  have ht_gt_nroot : (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) < (t : ℝ) := by
    have hexp_le : (1 : ℝ) / (s : ℝ) ≤ α := by
      dsimp [α]
      have h1 : (1 : ℝ) / (s : ℝ) + (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)) =
          ((s : ℝ) + 2) / ((s : ℝ) * ((s : ℝ) + 1)) := by
        field_simp [show (s : ℝ) ≠ 0 by linarith, show (s : ℝ) + 1 ≠ 0 by linarith]; ring
      have h2 : ((s : ℝ) + 2) / ((s : ℝ) * ((s : ℝ) + 1)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    have hnr_le : (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hnr_ge1 hexp_le
    have hC_ge2 : 2 ≤ C := by
      dsimp [C]
      have := Real.one_le_rpow (by linarith : 1 ≤ (s : ℝ) - 1)
        (by positivity : 0 ≤ 1 / ((s : ℝ) + 1))
      linarith
    have hpos_root : 0 < (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := Real.rpow_pos_of_pos hnr_pos _
    have h2_le := mul_le_mul hC_ge2 hnr_le hpos_root.le (by linarith)
    change C * (n : ℝ) ^ α ≤ (t : ℝ) at ht_ge
    linarith
  have htn_gt_n : (n : ℝ) < (t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    have hsplit :
        (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) = (n : ℝ) := by
      rw [← Real.rpow_add hnr_pos, add_sub_cancel, Real.rpow_one]
    calc
      (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := hsplit.symm
      _ < (t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) :=
          mul_lt_mul_of_pos_right ht_gt_nroot (Real.rpow_pos_of_pos hnr_pos _)
  have hdiff : 0 < ((s : ℝ) - 1) * ((t : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) - (n : ℝ)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Quantitative minimum-degree threshold for $K_3(s)$ in balanced tripartite graphs: for every
`1 ≤ n` and `2 ≤ s`, every `n`-balanced tripartite graph `G` with
`(n : ℝ) + 2 * (s - 1) ^ (1 / (s + 1)) * n ^ (1 - 1 / (s * (s + 1))) ≤ G.minDegree` contains a
copy of `completeEquipartiteGraph 3 s`. -/
theorem completeEquipartiteGraph_three_isContained_of_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (hG : IsBalancedTripartite G n)
    (hdeg : (n : ℝ) + 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
      (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤ (G.minDegree : ℝ)) :
    completeEquipartiteGraph 3 s ⊑ G := by
  classical
  obtain ⟨P, hP⟩ := isBalancedTripartite_iff.mp hG
  let C : ℝ := 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1))
  let α : ℝ := 1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))
  let t : ℕ := ⌈C * (n : ℝ) ^ α⌉₊
  have hsr_ge2 : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmin_le_2n : (G.minDegree : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hP.minDegree_le
  have hCn_nonneg : 0 ≤ C * (n : ℝ) ^ α :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_pos_of_pos hnr_pos _).le
  have hn_le_min : n ≤ G.minDegree := (Nat.cast_le (α := ℝ)).mp (by
    change (n : ℝ) + C * (n : ℝ) ^ α ≤ (G.minDegree : ℝ) at hdeg; linarith)
  have hdeg_nat : n + t ≤ G.minDegree := by
    have ht_le : t ≤ G.minDegree - n := Nat.ceil_le.mpr (by
      rw [Nat.cast_sub hn_le_min]
      change (n : ℝ) + C * (n : ℝ) ^ α ≤ (G.minDegree : ℝ) at hdeg; linarith)
    omega
  have ht_ge_2s : 2 * (s - 1) ≤ t := threshold_ge_two_mul_pred hn hs (by
    change (n : ℝ) + C * (n : ℝ) ^ α ≤ (G.minDegree : ℝ) at hdeg
    change C * (n : ℝ) ^ α ≤ (n : ℝ); linarith)
  have ht1 : 1 ≤ t := by omega
  have hs1 : 1 ≤ s := by omega
  have hsn : s ≤ n := by have := hP.minDegree_le; omega
  obtain ⟨i₀, T₁, T_in, hT₁_sub, hT₁_card, hT_in, hsum_tri⟩ :=
    hP.exists_shift_pow_three_le_sum_edgeTriangleCount ht1 hdeg_nat
  let P' : ZMod 3 → Finset V := shiftTripartition P i₀
  have hP' : IsBalancedTripartiteWith G P' n := hP.shift i₀
  have hP'_tri : IsTripartiteWith G P' := (isBalancedTripartiteWith_iff.mp hP').1
  have hP'_card : ∀ i : ZMod 3, #(P' i) = n := (isBalancedTripartiteWith_iff.mp hP').2
  have hT_sub2 : ∀ x ∈ T₁, T_in x ⊆ P' 2 := fun x hx y hy ↦
    zmod_three_zero_sub_one ▸
      ((mem_inNeighbors_of_mem hP'_tri (hT₁_sub hx)).mp ((hT_in x hx).1 hy)).2
  have hT_adj : ∀ x ∈ T₁, ∀ y ∈ T_in x, G.Adj x y := fun x hx y hy ↦
    ((mem_inNeighbors_of_mem hP'_tri (hT₁_sub hx)).mp ((hT_in x hx).1 hy)).1
  let I : Finset (Σ _ : V, V) := T₁.sigma T_in
  have hI_card : #I = t ^ 2 := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun x hx ↦ (hT_in x hx).2,
      Finset.sum_const, hT₁_card, smul_eq_mul, sq]
  have hchoose_sum : t ^ 2 * t.choose s ≤ ∑ p ∈ I, (edgeTriangleCount G p.1 p.2).choose s := by
    rw [← hI_card]
    refine card_mul_choose_le_sum_choose I (fun p ↦ edgeTriangleCount G p.1 p.2) hs1 ?_
    rw [hI_card, show t ^ 2 * t = t ^ 3 by ring, Finset.sum_sigma]; exact hsum_tri
  let E₀ : Finset (V × V) := (T₁ ×ˢ P' 2).filter fun p ↦ p.2 ∈ T_in p.1
  let E_of : Finset V → Finset (V × V) := fun Z ↦
    E₀.filter fun p ↦ ∀ z ∈ Z, G.Adj p.1 z ∧ G.Adj p.2 z
  have hdouble : ∑ Z ∈ (P' 1).powersetCard s, #(E_of Z) =
      ∑ p ∈ I, (edgeTriangleCount G p.1 p.2).choose s := by
    have hE₀_bij : ∀ (f : V × V → ℕ), ∑ p ∈ E₀, f p = ∑ p ∈ I, f (p.1, p.2) := fun f ↦ by
      symm; refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ⟨x, y⟩ hp; rw [Finset.mem_sigma] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1, hT_sub2 x hp.1 hp.2⟩, hp.2⟩
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
      · intro ⟨x, y⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hp.1.1, hp.2⟩, rfl⟩
    calc
      ∑ Z ∈ (P' 1).powersetCard s, #(E_of Z)
        = ∑ Z ∈ (P' 1).powersetCard s, ∑ p ∈ E₀,
            if ∀ z ∈ Z, G.Adj p.1 z ∧ G.Adj p.2 z then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ p ∈ E₀, #(((P' 1).powersetCard s).filter fun Z ↦
            ∀ z ∈ Z, G.Adj p.1 z ∧ G.Adj p.2 z) := by
          rw [Finset.sum_comm]; simp_rw [Finset.card_filter]
      _ = ∑ p ∈ I, #(((P' 1).powersetCard s).filter fun Z ↦
            ∀ z ∈ Z, G.Adj p.1 z ∧ G.Adj p.2 z) := hE₀_bij _
      _ = ∑ p ∈ I, (edgeTriangleCount G p.1 p.2).choose s := by
          refine Finset.sum_congr rfl fun ⟨x, y⟩ hp ↦ ?_
          rw [Finset.mem_sigma] at hp
          have hx0 : x ∈ P' 0 := hT₁_sub hp.1
          have hy2 : y ∈ P' 2 := hT_sub2 x hp.1 hp.2
          have hy0 : y ∈ P' ((0 : ZMod 3) - 1) := by rwa [zmod_three_zero_sub_one]
          have hxy : G.Adj x y := hT_adj x hp.1 y hp.2
          have hfilt : (((P' 1).powersetCard s).filter fun Z ↦
                ∀ z ∈ Z, G.Adj x z ∧ G.Adj y z) =
              ((P' 1).filter fun z ↦ G.Adj x z ∧ G.Adj y z).powersetCard s := by
            ext Z; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
            exact ⟨fun ⟨⟨hZsub, hZcard⟩, hadj⟩ ↦ ⟨fun z hz ↦ ⟨hZsub hz, hadj z hz⟩, hZcard⟩,
              fun ⟨hsub, hZcard⟩ ↦ ⟨⟨fun z hz ↦ (hsub hz).1, hZcard⟩, fun z hz ↦ (hsub hz).2⟩⟩
          rw [hfilt, Finset.card_powersetCard,
            filter_part_one_eq_outNeighbors_inter_inNeighbors hP'_tri hx0 hy2,
            ← hP'_tri.edgeTriangleCount_eq_card_outNeighbors_inter_inNeighbors hx0 hy0 hxy]
  have hpow_ne : ((P' 1).powersetCard s).Nonempty := by
    obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ :=
      Finset.exists_subset_card_eq (hsn.trans_eq (hP'_card 1).symm)
    exact ⟨Z₀, Finset.mem_powersetCard.mpr ⟨hZ₀_sub, hZ₀_card⟩⟩
  obtain ⟨Z, hZ_mem, hZ_max⟩ := Finset.exists_max_image _ (fun Z ↦ #(E_of Z)) hpow_ne
  have havg : t ^ 2 * t.choose s ≤ n.choose s * #(E_of Z) :=
    (hchoose_sum.trans_eq hdouble.symm).trans ((Finset.sum_le_sum hZ_max).trans_eq
      (by rw [Finset.sum_const, Finset.card_powersetCard, hP'_card 1, smul_eq_mul]))
  have hnat_prod : t ^ (s + 2) ≤ 2 ^ s * n ^ s * #(E_of Z) := by
    have ha := pow_le_two_pow_mul_factorial_mul_choose ht_ge_2s
    have hb : s.factorial * n.choose s ≤ n ^ s :=
      Nat.descFactorial_eq_factorial_mul_choose n s ▸ Nat.descFactorial_le_pow n s
    have hpos : 0 < s.factorial * n.choose s :=
      Nat.mul_pos (Nat.factorial_pos s) (Nat.choose_pos hsn)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      (s.factorial * n.choose s) * t ^ (s + 2)
        = t ^ 2 * t ^ s * (s.factorial * n.choose s) := by ring
      _ ≤ t ^ 2 * (2 ^ s * s.factorial * t.choose s) * n ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (t ^ 2) ha) hb
      _ = s.factorial * (2 ^ s * (t ^ 2 * t.choose s) * n ^ s) := by ring
      _ ≤ s.factorial * (2 ^ s * (n.choose s * #(E_of Z)) * n ^ s) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ havg))
      _ = (s.factorial * n.choose s) * (2 ^ s * n ^ s * #(E_of Z)) := by ring
  have hEZ_sub : E_of Z ⊆ T₁ ×ˢ P' 2 :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hnot_free : ¬ (completeBipartiteGraph (Fin s) (Fin s)).Free
      ((E_of Z).bipartiteGraph T₁ (P' 2)) := fun hfree ↦ by
    have hkst := card_edgeFinset_le_of_free_completeBipartiteGraph_symm hs1
      (bipartiteGraph_le_completeBipartiteGraph (E_of Z) T₁ (P' 2)) hfree
    rw [card_edgeFinset_bipartiteGraph hEZ_sub, Fintype.card_coe, Fintype.card_coe,
      hT₁_card, hP'_card 2] at hkst
    exact (hkst.trans_lt (kst_upper_lt_of_pow_le hn hs (Nat.le_ceil _) hnat_prod)).false
  rw [SimpleGraph.Free, not_not] at hnot_free
  obtain ⟨A, hA_sub, C', -, hA_card, hC'_card, hAC_mem⟩ :=
    exists_subsets_of_completeBipartiteGraph_isContained hs1 hnot_free
  obtain ⟨-, hZ_card⟩ := Finset.mem_powersetCard.mp hZ_mem
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < #C')
  refine completeEquipartiteGraph_three_isContained_of_parts hA_card hZ_card hC'_card ?_ ?_ ?_
  · intro a ha z hz
    have hmem := hAC_mem a ha c₀ hc₀; simp only [E_of, Finset.mem_filter] at hmem
    exact (hmem.2 z hz).1
  · intro z hz c hc
    have hmem := hAC_mem a₀ ha₀ c hc; simp only [E_of, Finset.mem_filter] at hmem
    exact (hmem.2 z hz).2.symm
  · intro a ha c hc
    have hmem := hAC_mem a ha c hc; simp only [E_of, E₀, Finset.mem_filter] at hmem
    exact hT_adj a (hA_sub ha) c hmem.1.2

/-- Asymptotic minimum-degree threshold for $K_3(s)$ in balanced tripartite graphs: for every
`2 ≤ s`, there exists `n₀ : ℕ` such that for all `n₀ ≤ n`, every `n`-balanced tripartite graph `G`
with `(n : ℝ) + 2 * (s - 1) ^ (1 / (s + 1)) * n ^ (1 - 1 / (s * (s + 1))) ≤ G.minDegree` contains
a copy of `completeEquipartiteGraph 3 s`. -/
theorem eventually_completeEquipartiteGraph_three_isContained_of_minDegree.{u}
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsBalancedTripartite G n →
        (n : ℝ) + 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
          (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤ (G.minDegree : ℝ) →
        completeEquipartiteGraph 3 s ⊑ G :=
  ⟨1, fun _ hn _ _ _ G _ hG hdeg ↦
    completeEquipartiteGraph_three_isContained_of_minDegree G hn hs hG hdeg⟩

/-- Sharp all-`1 ≤ n` octahedral specialization: every `n`-balanced tripartite graph `G` with
`1 ≤ n` and `(n : ℝ) + 2 * (n : ℝ) ^ (5 / 6) ≤ G.minDegree` contains a copy of the octahedron
`completeEquipartiteGraph 3 2`. -/
theorem completeEquipartiteGraph_three_two_isContained_of_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 1 ≤ n) (hG : IsBalancedTripartite G n)
    (hdeg : (n : ℝ) + 2 * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ (G.minDegree : ℝ)) :
    completeEquipartiteGraph 3 2 ⊑ G := by
  refine completeEquipartiteGraph_three_isContained_of_minDegree G hn (le_refl 2) hG ?_
  norm_num
  exact hdeg

/-- Asymptotic octahedral specialization: there exists `n₀ : ℕ` such that for all `n₀ ≤ n`, every
`n`-balanced tripartite graph `G` with `(n : ℝ) + 2 * (n : ℝ) ^ (5 / 6) ≤ G.minDegree` contains a
copy of `completeEquipartiteGraph 3 2`. -/
theorem eventually_completeEquipartiteGraph_three_two_isContained_of_minDegree.{u} :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsBalancedTripartite G n →
        (n : ℝ) + 2 * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ (G.minDegree : ℝ) →
        completeEquipartiteGraph 3 2 ⊑ G :=
  ⟨1, fun _ hn _ _ _ G _ hG hdeg ↦
    completeEquipartiteGraph_three_two_isContained_of_minDegree G hn hG hdeg⟩

end MinDegreeThreshold

/-! ### 4. Bhalkikar–Zhao Asymptotic Threshold Corollary -/

section BhalkikarZhao

/-- Bhalkikar–Zhao minimum-degree threshold for $K_3(s)$: for every `2 ≤ s` and `0 < ε`, there
exists `n₀ : ℕ` such that for all `n₀ ≤ n`, every `n`-balanced tripartite graph `G` with
`(n : ℝ) + (1 + ε) * (s - 1) ^ (1 / (3 * s ^ 2)) * n ^ (1 - 1 / (3 * s ^ 2)) ≤ G.minDegree`
contains a copy of `completeEquipartiteGraph 3 s`. -/
theorem eventually_completeEquipartiteGraph_three_isContained_bhalkikar_zhao.{u}
    {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsBalancedTripartite G n →
        (n : ℝ) + (1 + ε) * ((s : ℝ) - 1) ^ ((1 : ℝ) / (3 * (s : ℝ) ^ 2)) *
          (n : ℝ) ^ (1 - (1 : ℝ) / (3 * (s : ℝ) ^ 2)) ≤ (G.minDegree : ℝ) →
        completeEquipartiteGraph 3 s ⊑ G := by
  let K : ℕ := 3 * s ^ 2 * (s + 1)
  refine ⟨(2 * s) ^ K, fun n hn V _ _ G _ hG hdeg ↦ ?_⟩
  have hK_pos : 1 ≤ K := by
    dsimp [K]
    have : 1 ≤ s ^ 2 := by nlinarith
    nlinarith
  have hn1 : 1 ≤ n := by
    have hbase : 1 ≤ (2 * s) ^ K := Nat.one_le_pow K (2 * s) (by omega)
    omega
  refine completeEquipartiteGraph_three_isContained_of_minDegree G hn1 hs hG ?_
  set sr : ℝ := (s : ℝ)
  set nr : ℝ := (n : ℝ)
  have hsr_ge2 : (2 : ℝ) ≤ sr := Nat.ofNat_le_cast.mpr hs
  have hnr_ge1 : (1 : ℝ) ≤ nr := Nat.one_le_cast.mpr hn1
  have hnr_pos : (0 : ℝ) < nr := by linarith
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKr_eq : (K : ℝ) = 3 * sr ^ 2 * (sr + 1) := by dsimp [K, sr]; push_cast; ring
  have hpow_le : (2 * sr) ^ K ≤ nr := by
    have hcast : (((2 * s) ^ K : ℕ) : ℝ) ≤ nr := Nat.cast_le.mpr hn
    simpa [sr] using hcast
  have h2s_le : 2 * sr ≤ nr ^ ((1 : ℝ) / (K : ℝ)) := by
    have hr := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : 0 ≤ (1 : ℝ) / (K : ℝ))
    rw [← Real.rpow_natCast (2 * sr) K, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hKr_pos.ne', Real.rpow_one] at hr
    exact hr
  set δ : ℝ := (1 - (1 : ℝ) / (3 * sr ^ 2)) - (1 - (1 : ℝ) / (sr * (sr + 1)))
  have h1K_le_δ : (1 : ℝ) / (K : ℝ) ≤ δ := by
    dsimp [δ]
    rw [hKr_eq]
    have hdiff : (1 - (1 : ℝ) / (3 * sr ^ 2)) - (1 - (1 : ℝ) / (sr * (sr + 1))) =
        (2 * sr - 1) / (3 * sr ^ 2 * (sr + 1)) := by
      field_simp [show sr ≠ 0 by linarith, show sr + 1 ≠ 0 by linarith]
      ring
    rw [hdiff]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hC_le_2s : 2 * (sr - 1) ^ ((1 : ℝ) / (sr + 1)) ≤ 2 * sr := by
    have h1 : (sr - 1) ^ ((1 : ℝ) / (sr + 1)) ≤ (sr - 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((div_le_one (by linarith : 0 < sr + 1)).mpr (by linarith))
    rw [Real.rpow_one] at h1
    linarith
  have hC_le_nδ : 2 * (sr - 1) ^ ((1 : ℝ) / (sr + 1)) ≤ nr ^ δ :=
    (hC_le_2s.trans h2s_le).trans (Real.rpow_le_rpow_of_exponent_le hnr_ge1 h1K_le_δ)
  have hterm_le_npow :
      2 * (sr - 1) ^ ((1 : ℝ) / (sr + 1)) * nr ^ (1 - (1 : ℝ) / (sr * (sr + 1))) ≤
        nr ^ (1 - (1 : ℝ) / (3 * sr ^ 2)) := by
    calc
      2 * (sr - 1) ^ ((1 : ℝ) / (sr + 1)) * nr ^ (1 - (1 : ℝ) / (sr * (sr + 1)))
        ≤ nr ^ δ * nr ^ (1 - (1 : ℝ) / (sr * (sr + 1))) :=
          mul_le_mul_of_nonneg_right hC_le_nδ (Real.rpow_pos_of_pos hnr_pos _).le
      _ = nr ^ (1 - (1 : ℝ) / (3 * sr ^ 2)) := by
          rw [← Real.rpow_add hnr_pos]
          congr 1; dsimp [δ]; ring
  have h1_le_coeff : (1 : ℝ) ≤ (1 + ε) * (sr - 1) ^ ((1 : ℝ) / (3 * sr ^ 2)) := by
    have h1ε : (1 : ℝ) ≤ 1 + ε := by linarith
    have h1s : (1 : ℝ) ≤ (sr - 1) ^ ((1 : ℝ) / (3 * sr ^ 2)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    nlinarith
  have hrhs_ge : nr ^ (1 - (1 : ℝ) / (3 * sr ^ 2)) ≤
      (1 + ε) * (sr - 1) ^ ((1 : ℝ) / (3 * sr ^ 2)) * nr ^ (1 - (1 : ℝ) / (3 * sr ^ 2)) := by
    simpa using mul_le_mul_of_nonneg_right h1_le_coeff (Real.rpow_pos_of_pos hnr_pos _).le
  linarith

/-- Bhalkikar–Zhao octahedral specialization: for every `0 < ε`, there exists `n₀ : ℕ` such that
for all `n₀ ≤ n`, every `n`-balanced tripartite graph `G` with
`(n : ℝ) + (1 + ε) * (n : ℝ) ^ (11 / 12) ≤ G.minDegree` contains a copy of
`completeEquipartiteGraph 3 2`. -/
theorem eventually_completeEquipartiteGraph_three_two_isContained_bhalkikar_zhao.{u}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsBalancedTripartite G n →
        (n : ℝ) + (1 + ε) * (n : ℝ) ^ ((11 : ℝ) / 12) ≤ (G.minDegree : ℝ) →
        completeEquipartiteGraph 3 2 ⊑ G := by
  obtain ⟨n₀, hn₀⟩ :=
    eventually_completeEquipartiteGraph_three_isContained_bhalkikar_zhao.{u} (le_refl 2) hε
  refine ⟨n₀, fun n hn V _ _ G _ hG hdeg ↦ hn₀ hn G hG ?_⟩
  norm_num
  exact hdeg

end BhalkikarZhao

/-! ### 5. Intended-Domain Non-Vacuity Witnesses and Boundary Sharpness -/

section NonVacuity

/-- Intended-domain non-vacuity witness for the general $K_3(s)$ minimum-degree threshold: for
every `2 ≤ s` and every `n ≥ (2 ^ (s + 1) * (s - 1)) ^ s`, `completeEquipartiteGraph 3 n` jointly
satisfies `IsBalancedTripartite n`, the minimum-degree bound
`(n : ℝ) + 2 * (s - 1) ^ (1 / (s + 1)) * n ^ (1 - 1 / (s * (s + 1))) ≤ minDegree`, and containment
`completeEquipartiteGraph 3 s ⊑ completeEquipartiteGraph 3 n`. -/
theorem isBalancedTripartite_and_minDegree_completeEquipartiteGraph_three
    {s n : ℕ} (hs : 2 ≤ s) (hn : (2 ^ (s + 1) * (s - 1)) ^ s ≤ n) :
    IsBalancedTripartite (completeEquipartiteGraph 3 n) n ∧
      (n : ℝ) + 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
        (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤
        ((completeEquipartiteGraph 3 n).minDegree : ℝ) ∧
      completeEquipartiteGraph 3 s ⊑ completeEquipartiteGraph 3 n := by
  have hbase_pos : 1 ≤ (2 ^ (s + 1) * (s - 1)) ^ s := by
    refine Nat.one_le_pow s _ ?_
    have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by decide)
    have : 1 ≤ s - 1 := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : 1 ≤ n := hbase_pos.trans hn
  have hB := isBalancedTripartiteWith_completeEquipartiteGraph_three n
  have hbal : IsBalancedTripartite (completeEquipartiteGraph 3 n) n := hB.isBalancedTripartite
  have _ : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn1⟩)⟩
  have hreg : (completeEquipartiteGraph 3 n).IsRegularOfDegree (2 * n) :=
    fun v ↦ by simpa using degree_completeEquipartiteGraph v
  have hminD : (completeEquipartiteGraph 3 n).minDegree = 2 * n := hreg.minDegree_eq
  have hsr_ge2 : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_le : ((2 : ℝ) ^ (s + 1) * ((s : ℝ) - 1)) ^ s ≤ (n : ℝ) := by
    have hcast : (((2 ^ (s + 1) * (s - 1)) ^ s : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hcast
    exact hcast
  have hbase_nonneg : 0 ≤ (2 : ℝ) ^ (s + 1) * ((s : ℝ) - 1) :=
    mul_nonneg (by positivity) (by linarith)
  have hroot :
      2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) ≤
        (n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) := by
    have hr := Real.rpow_le_rpow (pow_nonneg hbase_nonneg s) hM_le
      (by positivity : 0 ≤ (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)))
    have hlhs : ((((2 : ℝ) ^ (s + 1) * ((s : ℝ) - 1)) ^ s)) ^
        ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) =
        2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) := by
      rw [← Real.rpow_natCast _ s, ← Real.rpow_mul hbase_nonneg]
      have hexp : ((s : ℝ) * ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)))) =
          (1 : ℝ) / ((s : ℝ) + 1) := by
        field_simp [show (s : ℝ) ≠ 0 by linarith, show (s : ℝ) + 1 ≠ 0 by linarith]
      rw [hexp, Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast (2 : ℝ) (s + 1),
        ← Real.rpow_mul (by positivity)]
      have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
      rw [hcast, mul_one_div_cancel (by linarith : (s : ℝ) + 1 ≠ 0), Real.rpow_one]
    rwa [hlhs] at hr
  have hdeg : (n : ℝ) + 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
      (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤
      ((completeEquipartiteGraph 3 n).minDegree : ℝ) := by
    rw [hminD, Nat.cast_mul, Nat.cast_ofNat]
    have hprod : 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
        (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤ (n : ℝ) := by
      calc
        2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
            (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)))
          ≤ (n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) *
              (n : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hroot (Real.rpow_pos_of_pos hnr_pos _).le
        _ = (n : ℝ) := by rw [← Real.rpow_add hnr_pos, add_sub_cancel, Real.rpow_one]
    linarith
  exact ⟨hbal, hdeg, completeEquipartiteGraph_three_isContained_of_minDegree
    (completeEquipartiteGraph 3 n) hn1 hs hbal hdeg⟩

/-- Intended-domain non-vacuity witness for the $s = 2$ octahedral threshold: for every `n ≥ 64`,
`completeEquipartiteGraph 3 n` jointly satisfies `IsBalancedTripartite n`,
`(n : ℝ) + 2 * (n : ℝ) ^ (5 / 6) ≤ minDegree`, and
`completeEquipartiteGraph 3 2 ⊑ completeEquipartiteGraph 3 n`. -/
theorem isBalancedTripartite_and_minDegree_completeEquipartiteGraph_three_two
    {n : ℕ} (hn : 64 ≤ n) :
    IsBalancedTripartite (completeEquipartiteGraph 3 n) n ∧
      (n : ℝ) + 2 * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ ((completeEquipartiteGraph 3 n).minDegree : ℝ) ∧
      completeEquipartiteGraph 3 2 ⊑ completeEquipartiteGraph 3 n := by
  have h := isBalancedTripartite_and_minDegree_completeEquipartiteGraph_three (s := 2)
    (le_refl 2) (by norm_num; exact hn)
  refine ⟨h.1, ?_, h.2.2⟩
  have h2 := h.2.1
  norm_num at h2 ⊢
  exact h2

/-- Boundary sharpness of `1 ≤ n` in `completeEquipartiteGraph_three_isContained_of_minDegree`:
at `n = 0`, for every `2 ≤ s`, `completeEquipartiteGraph 3 0` satisfies `IsBalancedTripartite 0`
and the real minimum-degree inequality, yet does not contain `completeEquipartiteGraph 3 s`. -/
theorem not_completeEquipartiteGraph_three_isContained_zero {s : ℕ} (hs : 2 ≤ s) :
    IsBalancedTripartite (completeEquipartiteGraph 3 0) 0 ∧
      ((0 : ℕ) : ℝ) + 2 * ((s : ℝ) - 1) ^ ((1 : ℝ) / ((s : ℝ) + 1)) *
        ((0 : ℕ) : ℝ) ^ (1 - (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1))) ≤
        ((completeEquipartiteGraph 3 0).minDegree : ℝ) ∧
      ¬ (completeEquipartiteGraph 3 s ⊑ completeEquipartiteGraph 3 0) := by
  have hB := isBalancedTripartiteWith_completeEquipartiteGraph_three 0
  refine ⟨hB.isBalancedTripartite, ?_, ?_⟩
  · have hsr : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
    have hexp_ne : (1 : ℝ) - 1 / ((s : ℝ) * ((s : ℝ) + 1)) ≠ 0 := by
      have : (1 : ℝ) / ((s : ℝ) * ((s : ℝ) + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr (by nlinarith)
      linarith
    rw [Nat.cast_zero, zero_add, Real.zero_rpow hexp_ne, mul_zero]
    positivity
  · rintro ⟨f⟩
    exact Fin.elim0 (f (0, ⟨0, by omega⟩)).2

end NonVacuity

end Papers.arxiv_2411_19773
