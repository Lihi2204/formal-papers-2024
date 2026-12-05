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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_19773.Defs

/-!
# Octahedron-Free Balanced Tripartite Graph Constructions and Tripartite Gluing

Explicit extremal constructions of octahedron-free ($K_3(2)$-free, i.e.,
`(SimpleGraph.completeEquipartiteGraph 3 2).Free`) balanced tripartite graphs with large minimum
degree, together with a general cyclic gluing operation $G \odot G'$ on tripartite graphs, in Lean
with standard axioms:

1. **Explicit Bollobás–Erdős–Szemerédi-type $K_3(2)$-free construction**:
   `besOctahedronFreeGraph n t` on `Fin 3 × Fin n` is `n`-balanced tripartite and
   $K_3(2)$-free for all `n t : ℕ`, has exact minimum degree `n + t` when `1 ≤ t` and
   `max (t ^ 2 + t + 1) (5 * t) ≤ n`, and achieves minimum degree `≥ n + (1 - ε) * Real.sqrt n`
   at `t = Nat.sqrt n - 1` for large `n`.
2. **Cyclic tripartite gluing $G \odot G'$**:
   `tripartiteGlue G P G' P'` on `V ⊕ V'` adds all cross edges between `P i` and
   `P' (i + 1)` (`i : ZMod 3`) to `G ⊔ G'`, yielding a `(2 * n)`-balanced tripartite graph along
   `gluedTripartition P P'` with `minDegree = n + min G.minDegree G'.minDegree`, zero
   triangles on cross edges, `#cliqueFinset 3 = #(G.cliqueFinset 3) + #(G'.cliqueFinset 3)`, and
   preservation of $K_3(s)$-freeness for every `1 ≤ s`.
3. **Self-gluing specialization $G_1 \odot G_1$ and `(10, 2)` benchmark**:
   `gluedBesOctahedronFreeGraph n t` is `(2 * n)`-balanced tripartite, $K_3(2)$-free,
   and has minimum degree `2 * n + t` (asymptotically `≥ 2 * n + (1 - ε) * Real.sqrt n`), verified
   at `(n, t) = (10, 2)` with minimum degrees `12` and `22`.

## Main declarations

- **Explicit $K_3(2)$-free tripartite construction**: `besOctahedronFreeGraph`,
  `besOctahedronFreeGraph_adj`,
  `besOctahedronFreeGraph_le_completeEquipartiteGraph`,
  `isBalancedTripartiteWith_besOctahedronFreeGraph`,
  `isBalancedTripartite_besOctahedronFreeGraph`,
  `minDegree_besOctahedronFreeGraph`,
  `free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph`,
  `isBalancedTripartite_and_free_and_minDegree_besOctahedronFreeGraph`,
  `eventually_besOctahedronFreeGraph`,
  `eventually_exists_besOctahedronFreeGraph`.
- **Cyclic tripartite gluing $G \odot G'$**: `gluedTripartition`,
  `mem_gluedTripartition_iff`, `card_gluedTripartition`,
  `tripartiteGlue`, `tripartiteGlue_adj_inl_inl`,
  `tripartiteGlue_adj_inr_inr`, `tripartiteGlue_adj_inl_inr`,
  `tripartiteGlue_adj_inr_inl`, `IsTripartiteWith.tripartiteGlue`,
  `IsBalancedTripartiteWith.tripartiteGlue`, `degree_tripartiteGlue_inl`,
  `degree_tripartiteGlue_inr`, `minDegree_tripartiteGlue`,
  `edgeTriangleCount_tripartiteGlue_inl_inr_eq_zero`,
  `edgeTriangleCount_tripartiteGlue_inr_inl_eq_zero`,
  `card_cliqueFinset_three_tripartiteGlue`,
  `free_completeEquipartiteGraph_three_tripartiteGlue`,
  `free_completeEquipartiteGraph_three_two_tripartiteGlue`.
- **Self-gluing and `(10, 2)` benchmark**: `gluedBesOctahedronFreeGraph`,
  `isBalancedTripartiteWith_gluedBesOctahedronFreeGraph`,
  `isBalancedTripartite_gluedBesOctahedronFreeGraph`,
  `free_completeEquipartiteGraph_three_two_gluedBesOctahedronFreeGraph`,
  `minDegree_gluedBesOctahedronFreeGraph`,
  `card_cliqueFinset_three_gluedBesOctahedronFreeGraph`,
  `isBalancedTripartite_and_free_and_minDegree_gluedBesOctahedronFreeGraph`,
  `eventually_gluedBesOctahedronFreeGraph`,
  `besOctahedronFreeGraph_ten_two_benchmarks`.

## Source correspondence

Corresponds to `revised_mindegree_triangles.tex`:
- Section 3, `\label{construction 1}` and analysis (lines 253–312):
  `besOctahedronFreeGraph`, `minDegree_besOctahedronFreeGraph`,
  `free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph`,
  `eventually_besOctahedronFreeGraph`.
- Section 3, `\label{gluing}` and self-gluing example $G_1 \odot G_1$ (lines 315–323):
  `gluedTripartition`, `tripartiteGlue`,
  `IsBalancedTripartiteWith.tripartiteGlue`, `minDegree_tripartiteGlue`,
  `edgeTriangleCount_tripartiteGlue_inl_inr_eq_zero`,
  `free_completeEquipartiteGraph_three_two_tripartiteGlue`,
  `gluedBesOctahedronFreeGraph`, `eventually_gluedBesOctahedronFreeGraph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_19773

open SimpleGraph Finset

/-! ### 1. Explicit Bollobás–Erdős–Szemerédi-Type $K_3(2)$-Free Construction -/

section BesConstruction

/-- Explicit balanced tripartite graph on `Fin 3 × Fin n` with parameter `t : ℕ`:
- Part `0` is split into `{x < t}`, `{t ≤ x < 2 * t}`, and `{2 * t ≤ x}`; parts `1, 2` into
  `{y < 2 * t}` and `{2 * t ≤ y}`.
- `(0, {2 * t ≤ x})` is complete to `(1, {2 * t ≤ y})` and `(2, {2 * t ≤ y})`; `(0, {x < t})` is
  complete to part `1`; `(0, {t ≤ x < 2 * t})` is complete to part `2`; `(1, {x < 2 * t})` is
  complete to part `2`; and `(2, {y < 2 * t})` is complete to part `1`.
- Each `(0, x)` with `x < t` is joined in part `2` to `2 * t` and
  `[2 * t + 1 + x * (t - 1), 2 * t + 1 + (x + 1) * (t - 1))`; symmetrically, each `(0, x)` with
  `t ≤ x < 2 * t` is joined in part `1` to `2 * t` and
  `[2 * t + 1 + (x - t) * (t - 1), 2 * t + 1 + (x - t + 1) * (t - 1))`. -/
def besOctahedronFreeGraph (n t : ℕ) : SimpleGraph (Fin 3 × Fin n) :=
  SimpleGraph.fromRel fun u v ↦
    (u.1 = 0 ∧ v.1 = 1 ∧ (u.2.val < t ∨
      (t ≤ u.2.val ∧ u.2.val < 2 * t ∧ (v.2.val = 2 * t ∨
        (2 * t + 1 + (u.2.val - t) * (t - 1) ≤ v.2.val ∧
          v.2.val < 2 * t + 1 + (u.2.val - t + 1) * (t - 1)))) ∨
      (2 * t ≤ u.2.val ∧ 2 * t ≤ v.2.val))) ∨
    (u.1 = 0 ∧ v.1 = 2 ∧ ((u.2.val < t ∧ (v.2.val = 2 * t ∨
        (2 * t + 1 + u.2.val * (t - 1) ≤ v.2.val ∧
          v.2.val < 2 * t + 1 + (u.2.val + 1) * (t - 1)))) ∨
      (t ≤ u.2.val ∧ u.2.val < 2 * t) ∨ (2 * t ≤ u.2.val ∧ 2 * t ≤ v.2.val))) ∨
    (u.1 = 1 ∧ v.1 = 2 ∧ (u.2.val < 2 * t ∨ v.2.val < 2 * t))

theorem besOctahedronFreeGraph_def (n t : ℕ) :
    besOctahedronFreeGraph n t =
      SimpleGraph.fromRel fun u v ↦
        (u.1 = 0 ∧ v.1 = 1 ∧ (u.2.val < t ∨
          (t ≤ u.2.val ∧ u.2.val < 2 * t ∧ (v.2.val = 2 * t ∨
            (2 * t + 1 + (u.2.val - t) * (t - 1) ≤ v.2.val ∧
              v.2.val < 2 * t + 1 + (u.2.val - t + 1) * (t - 1)))) ∨
          (2 * t ≤ u.2.val ∧ 2 * t ≤ v.2.val))) ∨
        (u.1 = 0 ∧ v.1 = 2 ∧ ((u.2.val < t ∧ (v.2.val = 2 * t ∨
            (2 * t + 1 + u.2.val * (t - 1) ≤ v.2.val ∧
              v.2.val < 2 * t + 1 + (u.2.val + 1) * (t - 1)))) ∨
          (t ≤ u.2.val ∧ u.2.val < 2 * t) ∨ (2 * t ≤ u.2.val ∧ 2 * t ≤ v.2.val))) ∨
        (u.1 = 1 ∧ v.1 = 2 ∧ (u.2.val < 2 * t ∨ v.2.val < 2 * t)) := rfl

@[simp, grind =] theorem besOctahedronFreeGraph_adj {n t : ℕ} {u v : Fin 3 × Fin n} :
    (besOctahedronFreeGraph n t).Adj u v ↔
      ((u.1 = 0 ∧ v.1 = 1 ∧ (u.2.val < t ∨
          (t ≤ u.2.val ∧ u.2.val < 2 * t ∧ (v.2.val = 2 * t ∨
            (2 * t + 1 + (u.2.val - t) * (t - 1) ≤ v.2.val ∧
              v.2.val < 2 * t + 1 + (u.2.val - t + 1) * (t - 1)))) ∨
          (2 * t ≤ u.2.val ∧ 2 * t ≤ v.2.val))) ∨
        (u.1 = 0 ∧ v.1 = 2 ∧ ((u.2.val < t ∧ (v.2.val = 2 * t ∨
            (2 * t + 1 + u.2.val * (t - 1) ≤ v.2.val ∧
              v.2.val < 2 * t + 1 + (u.2.val + 1) * (t - 1)))) ∨
          (t ≤ u.2.val ∧ u.2.val < 2 * t) ∨ (2 * t ≤ u.2.val ∧ 2 * t ≤ v.2.val))) ∨
        (u.1 = 1 ∧ v.1 = 2 ∧ (u.2.val < 2 * t ∨ v.2.val < 2 * t))) ∨
      ((v.1 = 0 ∧ u.1 = 1 ∧ (v.2.val < t ∨
          (t ≤ v.2.val ∧ v.2.val < 2 * t ∧ (u.2.val = 2 * t ∨
            (2 * t + 1 + (v.2.val - t) * (t - 1) ≤ u.2.val ∧
              u.2.val < 2 * t + 1 + (v.2.val - t + 1) * (t - 1)))) ∨
          (2 * t ≤ v.2.val ∧ 2 * t ≤ u.2.val))) ∨
        (v.1 = 0 ∧ u.1 = 2 ∧ ((v.2.val < t ∧ (u.2.val = 2 * t ∨
            (2 * t + 1 + v.2.val * (t - 1) ≤ u.2.val ∧
              u.2.val < 2 * t + 1 + (v.2.val + 1) * (t - 1)))) ∨
          (t ≤ v.2.val ∧ v.2.val < 2 * t) ∨ (2 * t ≤ v.2.val ∧ 2 * t ≤ u.2.val))) ∨
        (v.1 = 1 ∧ u.1 = 2 ∧ (v.2.val < 2 * t ∨ u.2.val < 2 * t))) := by
  rw [besOctahedronFreeGraph_def, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with (⟨ha, hb, -⟩ | ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩) |
      (⟨ha, hb, -⟩ | ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩) <;>
    exact absurd (ha.symm.trans hb) (by decide)

/-- Decidability of adjacency in `besOctahedronFreeGraph`. -/
instance instDecidableRelBesOctahedronFreeGraphAdj (n t : ℕ) :
    DecidableRel (besOctahedronFreeGraph n t).Adj :=
  fun _ _ ↦ decidable_of_iff _ besOctahedronFreeGraph_adj.symm

/-- `besOctahedronFreeGraph n t` is a spanning subgraph of `completeEquipartiteGraph 3 n`. -/
theorem besOctahedronFreeGraph_le_completeEquipartiteGraph (n t : ℕ) :
    besOctahedronFreeGraph n t ≤ completeEquipartiteGraph 3 n := by
  intro u v hadj
  rw [besOctahedronFreeGraph_adj] at hadj
  rw [completeEquipartiteGraph_adj]
  intro hfst
  rcases hadj with (⟨ha, hb, -⟩ | ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩) |
      (⟨ha, hb, -⟩ | ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩)
  all_goals first
    | exact absurd (ha.symm.trans (hfst.trans hb)) (by decide)
    | exact absurd (hb.symm.trans (hfst.trans ha)) (by decide)

/-- `besOctahedronFreeGraph n t` is `n`-balanced tripartite with `equipartiteTripartition n`. -/
theorem isBalancedTripartiteWith_besOctahedronFreeGraph (n t : ℕ) :
    IsBalancedTripartiteWith (besOctahedronFreeGraph n t) (equipartiteTripartition n) n :=
  le_completeEquipartiteGraph_three_iff.mp
    (besOctahedronFreeGraph_le_completeEquipartiteGraph n t)

/-- `besOctahedronFreeGraph n t` is an `n`-balanced tripartite graph. -/
theorem isBalancedTripartite_besOctahedronFreeGraph (n t : ℕ) :
    IsBalancedTripartite (besOctahedronFreeGraph n t) n :=
  (isBalancedTripartiteWith_besOctahedronFreeGraph n t).isBalancedTripartite

private def besSparsePred (t b y : ℕ) : Prop :=
  y = 2 * t ∨ (2 * t + 1 + b * (t - 1) ≤ y ∧ y < 2 * t + 1 + (b + 1) * (t - 1))

private instance instDecidablePredBesSparsePred (t b : ℕ) : DecidablePred (besSparsePred t b) :=
  fun y ↦ inferInstanceAs <| Decidable
    (y = 2 * t ∨ (2 * t + 1 + b * (t - 1) ≤ y ∧ y < 2 * t + 1 + (b + 1) * (t - 1)))

private theorem bes_adj_zero_one {n t : ℕ} {x y : Fin n} :
    (besOctahedronFreeGraph n t).Adj (0, x) (1, y) ↔
      x.val < t ∨ (t ≤ x.val ∧ x.val < 2 * t ∧ besSparsePred t (x.val - t) y.val) ∨
        (2 * t ≤ x.val ∧ 2 * t ≤ y.val) := by
  rw [besOctahedronFreeGraph_adj, besSparsePred]; simp

private theorem bes_adj_zero_two {n t : ℕ} {x z : Fin n} :
    (besOctahedronFreeGraph n t).Adj (0, x) (2, z) ↔
      (x.val < t ∧ besSparsePred t x.val z.val) ∨ (t ≤ x.val ∧ x.val < 2 * t) ∨
        (2 * t ≤ x.val ∧ 2 * t ≤ z.val) := by
  rw [besOctahedronFreeGraph_adj, besSparsePred]; simp

private theorem bes_adj_one_two {n t : ℕ} {y z : Fin n} :
    (besOctahedronFreeGraph n t).Adj (1, y) (2, z) ↔ y.val < 2 * t ∨ z.val < 2 * t := by
  rw [besOctahedronFreeGraph_adj]; simp

private theorem besSparsePred_unique_common {t b₁ b₂ y : ℕ}
    (h₁ : besSparsePred t b₁ y) (h₂ : besSparsePred t b₂ y) (hne : b₁ ≠ b₂) :
    y = 2 * t := by
  rcases h₁ with rfl | ⟨h1lo, h1hi⟩
  · rfl
  · rcases h₂ with rfl | ⟨h2lo, h2hi⟩
    · rfl
    · exfalso
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul := Nat.mul_le_mul_right (t - 1) (Nat.add_one_le_of_lt hlt); omega
      · have hmul := Nat.mul_le_mul_right (t - 1) (Nat.add_one_le_of_lt hgt); omega

private theorem card_filter_val_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun y : Fin n ↦ a ≤ y.val ∧ y.val < b) = b - a := by
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (b - a))))
    (fun r _ ↦ (⟨a + r.val, by have := r.isLt; omega⟩ : Fin n)) ?_ ?_ ?_).symm.trans (by simp)
  · intro r _; rw [Finset.mem_filter_univ]; dsimp; have := r.isLt; omega
  · intro r₁ _ r₂ _ h
    have hv : a + r₁.val = a + r₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro y hy
    rw [Finset.mem_filter_univ] at hy
    exact ⟨⟨y.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private theorem card_filter_besSparsePred {n t b : ℕ} (ht : 1 ≤ t) (hb : b < t)
    (hn : t ^ 2 + t + 1 ≤ n) :
    #(Finset.univ.filter fun y : Fin n ↦ besSparsePred t b y.val) = t := by
  have hmul : (b + 1) * (t - 1) ≤ t * (t - 1) :=
    Nat.mul_le_mul_right (t - 1) (Nat.add_one_le_of_lt hb)
  have htop : 2 * t + 1 + t * (t - 1) = t ^ 2 + t + 1 := by zify [ht]; ring
  have hstep : (b + 1) * (t - 1) = b * (t - 1) + (t - 1) := Nat.succ_mul b (t - 1)
  let a := 2 * t + 1 + b * (t - 1)
  let b_hi := 2 * t + 1 + (b + 1) * (t - 1)
  have hab : a ≤ b_hi := by dsimp [a, b_hi]; rw [hstep]; omega
  have hb_n : b_hi ≤ n := by dsimp [b_hi]; omega
  let y₀ : Fin n := ⟨2 * t, by dsimp [b_hi] at hb_n; omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ a ≤ y.val ∧ y.val < b_hi
  have heq : (Finset.univ.filter fun y : Fin n ↦ besSparsePred t b y.val) = insert y₀ S := by
    ext y
    rw [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_filter_univ]
    exact ⟨fun h ↦ h.imp (fun h0 ↦ Fin.ext h0) id,
      fun h ↦ h.imp (fun h0 ↦ congrArg Fin.val h0) id⟩
  have hnotMem : y₀ ∉ S := fun hm ↦ by
    have := (Finset.mem_filter_univ y₀).mp hm; dsimp [y₀, a] at this; omega
  rw [heq, Finset.card_insert_of_notMem hnotMem, card_filter_val_Ico hab hb_n]
  dsimp [a, b_hi]; rw [hstep]; omega

private def embedFinPart {n : ℕ} (j : Fin 3) : Fin n ↪ Fin 3 × Fin n :=
  ⟨fun y ↦ (j, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private theorem disjoint_map_embedFinPart {n : ℕ} {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂)
    (s₁ s₂ : Finset (Fin n)) :
    Disjoint (s₁.map (embedFinPart j₁)) (s₂.map (embedFinPart j₂)) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hp₁
  obtain ⟨_, -, heq⟩ := Finset.mem_map.mp hp₂
  exact hne (Prod.mk.inj heq).1.symm

private theorem add_card_le_degree_of_adj {n : ℕ} {G : SimpleGraph (Fin 3 × Fin n)}
    [DecidableRel G.Adj] {i j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) {x : Fin n}
    {S₁ S₂ : Finset (Fin n)} (h₁ : ∀ y ∈ S₁, G.Adj (i, x) (j₁, y))
    (h₂ : ∀ z ∈ S₂, G.Adj (i, x) (j₂, z)) :
    #S₁ + #S₂ ≤ G.degree (i, x) := by
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_map (embedFinPart j₁),
    ← Finset.card_map (embedFinPart j₂),
    ← Finset.card_union_of_disjoint (disjoint_map_embedFinPart hj S₁ S₂)]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_neighborFinset]
  rcases Finset.mem_union.mp hp with hp₁ | hp₂
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hp₁; exact h₁ y hy
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hp₂; exact h₂ z hz

/-- For `1 ≤ t` and `max (t ^ 2 + t + 1) (5 * t) ≤ n`, the minimum degree of
`besOctahedronFreeGraph n t` is `n + t`. -/
theorem minDegree_besOctahedronFreeGraph {n t : ℕ} (ht : 1 ≤ t)
    (hn : max (t ^ 2 + t + 1) (5 * t) ≤ n) :
    (besOctahedronFreeGraph n t).minDegree = n + t := by
  have hn_sq : t ^ 2 + t + 1 ≤ n := (le_max_left _ _).trans hn
  have hn_5t : 5 * t ≤ n := (le_max_right _ _).trans hn
  have hn_pos : 0 < n := by omega
  let G := besOctahedronFreeGraph n t
  have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn_pos⟩)⟩
  apply le_antisymm
  · let x₀ : Fin n := ⟨0, hn_pos⟩
    have hle : G.degree (0, x₀) ≤ n + t := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset (0, x₀) ⊆
          (Finset.univ : Finset (Fin n)).map (embedFinPart 1) ∪
            (Finset.univ.filter fun z : Fin n ↦ besSparsePred t 0 z.val).map
              (embedFinPart 2) := by
        intro ⟨j, y⟩ hjy
        rw [mem_neighborFinset] at hjy; rw [Finset.mem_union]
        fin_cases j
        · exact False.elim ((besOctahedronFreeGraph_le_completeEquipartiteGraph n t hjy) rfl)
        · exact Or.inl (Finset.mem_map.mpr ⟨y, Finset.mem_univ y, rfl⟩)
        · refine Or.inr (Finset.mem_map.mpr ⟨y, (Finset.mem_filter_univ y).mpr ?_, rfl⟩)
          rcases bes_adj_zero_two.mp hjy with ⟨_, hsp⟩ | ⟨hge, _⟩ | ⟨hge, _⟩
          · exact hsp
          · change t ≤ 0 at hge; omega
          · change 2 * t ≤ 0 at hge; omega
      exact (Finset.card_le_card hsub).trans_eq <| by
        rw [Finset.card_union_of_disjoint (disjoint_map_embedFinPart (by decide) _ _),
          Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_map,
          card_filter_besSparsePred ht ht hn_sq]
    exact (G.minDegree_le_degree (0, x₀)).trans hle
  · refine G.le_minDegree_of_forall_le_degree (n + t) fun ⟨i, x⟩ ↦ ?_
    let ivl (a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b
    have hc_lt_t : #(ivl 0 t) = t :=
      (card_filter_val_Ico (Nat.zero_le t) (by omega)).trans (Nat.sub_zero t)
    have hc_mid : #(ivl t (2 * t)) = t :=
      (card_filter_val_Ico (a := t) (b := 2 * t) (by omega) (by omega)).trans (by omega)
    have hc_lt_2t : #(ivl 0 (2 * t)) = 2 * t :=
      (card_filter_val_Ico (Nat.zero_le (2 * t)) (by omega)).trans (Nat.sub_zero (2 * t))
    have hc_ge_t : #(ivl t n) = n - t := card_filter_val_Ico (by omega) le_rfl
    have hc_ge_2t : #(ivl (2 * t) n) = n - 2 * t := card_filter_val_Ico (by omega) le_rfl
    fin_cases i
    · change n + t ≤ G.degree (0, x)
      by_cases hx1 : x.val < t
      · have h := add_card_le_degree_of_adj (G := G) (i := 0) (j₁ := 1) (j₂ := 2) (by decide)
          (x := x) (S₁ := Finset.univ)
          (S₂ := Finset.univ.filter fun z : Fin n ↦ besSparsePred t x.val z.val)
          (fun _ _ ↦ bes_adj_zero_one.mpr (Or.inl hx1))
          (fun z hz ↦ bes_adj_zero_two.mpr (Or.inl ⟨hx1, (Finset.mem_filter_univ z).mp hz⟩))
        rw [Finset.card_univ, Fintype.card_fin, card_filter_besSparsePred ht hx1 hn_sq] at h
        exact h
      · by_cases hx2 : x.val < 2 * t
        · have h := add_card_le_degree_of_adj (G := G) (i := 0) (j₁ := 1) (j₂ := 2) (by decide)
            (x := x) (S₁ := Finset.univ.filter fun y : Fin n ↦ besSparsePred t (x.val - t) y.val)
            (S₂ := Finset.univ)
            (fun y hy ↦ bes_adj_zero_one.mpr
              (Or.inr (Or.inl ⟨by omega, hx2, (Finset.mem_filter_univ y).mp hy⟩)))
            (fun _ _ ↦ bes_adj_zero_two.mpr (Or.inr (Or.inl ⟨by omega, hx2⟩)))
          rw [card_filter_besSparsePred ht (by omega) hn_sq, Finset.card_univ,
            Fintype.card_fin] at h; omega
        · have h := add_card_le_degree_of_adj (G := G) (i := 0) (j₁ := 1) (j₂ := 2) (by decide)
            (x := x) (S₁ := ivl (2 * t) n) (S₂ := ivl (2 * t) n)
            (fun y hy ↦ bes_adj_zero_one.mpr
              (Or.inr (Or.inr ⟨by omega, ((Finset.mem_filter_univ y).mp hy).1⟩)))
            (fun z hz ↦ bes_adj_zero_two.mpr
              (Or.inr (Or.inr ⟨by omega, ((Finset.mem_filter_univ z).mp hz).1⟩)))
          rw [hc_ge_2t] at h; omega
    · change n + t ≤ G.degree (1, x)
      by_cases hx : x.val < 2 * t
      · have h := add_card_le_degree_of_adj (G := G) (i := 1) (j₁ := 0) (j₂ := 2) (by decide)
          (x := x) (S₁ := ivl 0 t) (S₂ := Finset.univ)
          (fun u hu ↦ (bes_adj_zero_one.mpr (Or.inl ((Finset.mem_filter_univ u).mp hu).2)).symm)
          (fun _ _ ↦ bes_adj_one_two.mpr (Or.inl hx))
        rw [hc_lt_t, Finset.card_univ, Fintype.card_fin] at h; omega
      · have hdisj : Disjoint (ivl 0 t) (ivl (2 * t) n) := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
          have := (Finset.mem_filter_univ u).mp h1; have := (Finset.mem_filter_univ u).mp h2; omega
        have h := add_card_le_degree_of_adj (G := G) (i := 1) (j₁ := 0) (j₂ := 2) (by decide)
          (x := x) (S₁ := ivl 0 t ∪ ivl (2 * t) n) (S₂ := ivl 0 (2 * t))
          (fun u hu ↦ by
            rcases Finset.mem_union.mp hu with h1 | h2
            · exact (bes_adj_zero_one.mpr (Or.inl ((Finset.mem_filter_univ u).mp h1).2)).symm
            · exact (bes_adj_zero_one.mpr
                (Or.inr (Or.inr ⟨((Finset.mem_filter_univ u).mp h2).1, by omega⟩))).symm)
          (fun z hz ↦ bes_adj_one_two.mpr (Or.inr ((Finset.mem_filter_univ z).mp hz).2))
        rw [Finset.card_union_of_disjoint hdisj, hc_lt_t, hc_ge_2t, hc_lt_2t] at h; omega
    · change n + t ≤ G.degree (2, x)
      by_cases hx : x.val < 2 * t
      · have h := add_card_le_degree_of_adj (G := G) (i := 2) (j₁ := 0) (j₂ := 1) (by decide)
          (x := x) (S₁ := ivl t (2 * t)) (S₂ := Finset.univ)
          (fun u hu ↦ (bes_adj_zero_two.mpr
            (Or.inr (Or.inl ((Finset.mem_filter_univ u).mp hu)))).symm)
          (fun _ _ ↦ (bes_adj_one_two.mpr (Or.inr hx)).symm)
        rw [hc_mid, Finset.card_univ, Fintype.card_fin] at h; omega
      · have h := add_card_le_degree_of_adj (G := G) (i := 2) (j₁ := 0) (j₂ := 1) (by decide)
          (x := x) (S₁ := ivl t n) (S₂ := ivl 0 (2 * t))
          (fun u hu ↦ by
            have htu := ((Finset.mem_filter_univ u).mp hu).1
            by_cases hu2 : u.val < 2 * t
            · exact (bes_adj_zero_two.mpr (Or.inr (Or.inl ⟨htu, hu2⟩))).symm
            · exact (bes_adj_zero_two.mpr (Or.inr (Or.inr ⟨by omega, by omega⟩))).symm)
          (fun y hy ↦ (bes_adj_one_two.mpr (Or.inl ((Finset.mem_filter_univ y).mp hy).2)).symm)
        rw [hc_ge_t, hc_lt_2t] at h; omega

private theorem fin_three_eq_of_zmod_eq {k : Fin 3} {m : ZMod 3}
    (hk : (k.val : ZMod 3) = m) :
    (m = 0 → k = 0) ∧ (m = 1 → k = 1) ∧ (m = 2 → k = 2) := by decide +revert

private theorem mem_pair_prod_of_mem {n : ℕ} {i : Fin 3} {a b x : Fin n}
    (hx : x ∈ ({a, b} : Finset (Fin n))) :
    ((i, x) : Fin 3 × Fin n) ∈ (({(i, a), (i, b)} : Finset (Fin 3 × Fin n)) :
      Set (Fin 3 × Fin n)) := by
  rw [Finset.mem_coe]; rcases Finset.mem_insert.mp hx with rfl | hb
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mp hb ▸ Finset.mem_singleton_self _))

/-- `besOctahedronFreeGraph n t` is $K_3(2)$-free (`(completeEquipartiteGraph 3 2).Free`) for all
`n t : ℕ`. -/
theorem free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph (n t : ℕ) :
    (completeEquipartiteGraph 3 2).Free (besOctahedronFreeGraph n t) := by
  intro hcont
  have hT := (isBalancedTripartiteWith_besOctahedronFreeGraph n t).1
  rw [completeEquipartiteGraph_three_isContained_iff_of_isTripartiteWith hT] at hcont
  obtain ⟨X, hXsub, Y, hYsub, Z, hZsub, hXcard, hYcard, hZcard, hXY, hYZ, hXZ⟩ := hcont
  obtain ⟨⟨i₁, x₁⟩, ⟨i₂, x₂⟩, hu_ne, rfl⟩ := Finset.card_eq_two.mp hXcard
  obtain ⟨⟨j₁, y₁⟩, ⟨j₂, y₂⟩, hv_ne, rfl⟩ := Finset.card_eq_two.mp hYcard
  obtain ⟨⟨k₁, z₁⟩, ⟨k₂, z₂⟩, hw_ne, rfl⟩ := Finset.card_eq_two.mp hZcard
  have hi₁ : i₁ = 0 := (fin_three_eq_of_zmod_eq
    (mem_equipartiteTripartition_iff.mp (hXsub (Finset.mem_insert_self _ _)))).1 rfl
  have hi₂ : i₂ = 0 := (fin_three_eq_of_zmod_eq (mem_equipartiteTripartition_iff.mp
    (hXsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))))).1 rfl
  have hj₁ : j₁ = 1 := (fin_three_eq_of_zmod_eq
    (mem_equipartiteTripartition_iff.mp (hYsub (Finset.mem_insert_self _ _)))).2.1 rfl
  have hj₂ : j₂ = 1 := (fin_three_eq_of_zmod_eq (mem_equipartiteTripartition_iff.mp
    (hYsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))))).2.1 rfl
  have hk₁ : k₁ = 2 := (fin_three_eq_of_zmod_eq
    (mem_equipartiteTripartition_iff.mp (hZsub (Finset.mem_insert_self _ _)))).2.2 rfl
  have hk₂ : k₂ = 2 := (fin_three_eq_of_zmod_eq (mem_equipartiteTripartition_iff.mp
    (hZsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))))).2.2 rfl
  subst hi₁ hi₂ hj₁ hj₂ hk₁ hk₂
  have hx_ne : x₁.val ≠ x₂.val := fun h ↦ hu_ne (Prod.ext rfl (Fin.ext h))
  have hy_ne : y₁.val ≠ y₂.val := fun h ↦ hv_ne (Prod.ext rfl (Fin.ext h))
  have hz_ne : z₁.val ≠ z₂.val := fun h ↦ hw_ne (Prod.ext rfl (Fin.ext h))
  have hadj01 : ∀ x ∈ ({x₁, x₂} : Finset (Fin n)), ∀ y ∈ ({y₁, y₂} : Finset (Fin n)),
      (besOctahedronFreeGraph n t).Adj (0, x) (1, y) :=
    fun _ hx _ hy ↦ hXY (mem_pair_prod_of_mem hx) (mem_pair_prod_of_mem hy)
  have hadj02 : ∀ x ∈ ({x₁, x₂} : Finset (Fin n)), ∀ z ∈ ({z₁, z₂} : Finset (Fin n)),
      (besOctahedronFreeGraph n t).Adj (0, x) (2, z) :=
    fun _ hx _ hz ↦ hXZ (mem_pair_prod_of_mem hx) (mem_pair_prod_of_mem hz)
  have hadj12 : ∀ y ∈ ({y₁, y₂} : Finset (Fin n)), ∀ z ∈ ({z₁, z₂} : Finset (Fin n)),
      y.val < 2 * t ∨ z.val < 2 * t :=
    fun _ hy _ hz ↦ bes_adj_one_two.mp (hYZ (mem_pair_prod_of_mem hy) (mem_pair_prod_of_mem hz))
  have hboth : (y₁.val < 2 * t ∧ y₂.val < 2 * t) ∨ (z₁.val < 2 * t ∧ z₂.val < 2 * t) := by
    by_cases hy : y₁.val < 2 * t ∧ y₂.val < 2 * t
    · exact Or.inl hy
    · by_cases hy1 : y₁.val < 2 * t
      · have hy2 : ¬ y₂.val < 2 * t := fun h ↦ hy ⟨hy1, h⟩
        exact Or.inr ⟨(hadj12 y₂ (by simp) z₁ (by simp)).resolve_left hy2,
          (hadj12 y₂ (by simp) z₂ (by simp)).resolve_left hy2⟩
      · exact Or.inr ⟨(hadj12 y₁ (by simp) z₁ (by simp)).resolve_left hy1,
          (hadj12 y₁ (by simp) z₂ (by simp)).resolve_left hy1⟩
  rcases hboth with ⟨hy1_lt, _⟩ | ⟨hz1_lt, _⟩
  · have hx_lt : ∀ x ∈ ({x₁, x₂} : Finset (Fin n)), x.val < t := fun x hx ↦ by
      rcases bes_adj_zero_one.mp (hadj01 x hx y₁ (by simp)) with hlt | ⟨_, _, hsp⟩ | ⟨_, _⟩
      · exact hlt
      · rcases hsp with _ | _ <;> omega
      · omega
    have hsp : ∀ x ∈ ({x₁, x₂} : Finset (Fin n)), ∀ z ∈ ({z₁, z₂} : Finset (Fin n)),
        besSparsePred t x.val z.val := fun x hx z hz ↦ by
      have := hx_lt x hx
      rcases bes_adj_zero_two.mp (hadj02 x hx z hz) with ⟨_, hs⟩ | ⟨_, _⟩ | ⟨_, _⟩
      exacts [hs, by omega, by omega]
    exact hz_ne ((besSparsePred_unique_common (hsp x₁ (by simp) z₁ (by simp))
      (hsp x₂ (by simp) z₁ (by simp)) hx_ne).trans
      (besSparsePred_unique_common (hsp x₁ (by simp) z₂ (by simp))
        (hsp x₂ (by simp) z₂ (by simp)) hx_ne).symm)
  · have hx_mid : ∀ x ∈ ({x₁, x₂} : Finset (Fin n)), t ≤ x.val ∧ x.val < 2 * t := fun x hx ↦ by
      rcases bes_adj_zero_two.mp (hadj02 x hx z₁ (by simp)) with ⟨_, hsp⟩ | hmid | ⟨_, _⟩
      · rcases hsp with _ | _ <;> omega
      · exact hmid
      · omega
    have hsp : ∀ x ∈ ({x₁, x₂} : Finset (Fin n)), ∀ y ∈ ({y₁, y₂} : Finset (Fin n)),
        besSparsePred t (x.val - t) y.val := fun x hx y hy ↦ by
      have := hx_mid x hx
      rcases bes_adj_zero_one.mp (hadj01 x hx y hy) with _ | ⟨_, _, hs⟩ | ⟨_, _⟩
      exacts [by omega, hs, by omega]
    have hsub_ne : x₁.val - t ≠ x₂.val - t := by
      have := hx_mid x₁ (by simp); have := hx_mid x₂ (by simp); omega
    exact hy_ne ((besSparsePred_unique_common (hsp x₁ (by simp) y₁ (by simp))
      (hsp x₂ (by simp) y₁ (by simp)) hsub_ne).trans
      (besSparsePred_unique_common (hsp x₁ (by simp) y₂ (by simp))
        (hsp x₂ (by simp) y₂ (by simp)) hsub_ne).symm)

/-- Combined extremal properties of `besOctahedronFreeGraph n t`: for `1 ≤ t` and
`max (t ^ 2 + t + 1) (5 * t) ≤ n`, `besOctahedronFreeGraph n t` is `n`-balanced tripartite,
$K_3(2)$-free, and has exact minimum degree `n + t`. -/
theorem isBalancedTripartite_and_free_and_minDegree_besOctahedronFreeGraph {n t : ℕ}
    (ht : 1 ≤ t) (hn : max (t ^ 2 + t + 1) (5 * t) ≤ n) :
    IsBalancedTripartite (besOctahedronFreeGraph n t) n ∧
      (completeEquipartiteGraph 3 2).Free (besOctahedronFreeGraph n t) ∧
      (besOctahedronFreeGraph n t).minDegree = n + t :=
  ⟨isBalancedTripartite_besOctahedronFreeGraph n t,
    free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph n t,
    minDegree_besOctahedronFreeGraph ht hn⟩

private theorem bes_params_of_ge_twenty_five {n : ℕ} (hn25 : 25 ≤ n) :
    1 ≤ Nat.sqrt n - 1 ∧
      max ((Nat.sqrt n - 1) ^ 2 + (Nat.sqrt n - 1) + 1) (5 * (Nat.sqrt n - 1)) ≤ n := by
  have hs5 : 5 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  set t := Nat.sqrt n - 1
  have ht_eq : Nat.sqrt n = t + 1 := by omega
  rw [ht_eq] at hs5 hsq
  refine ⟨by omega, max_le ?_ ?_⟩ <;> nlinarith

/-- Asymptotic $n + (1 - o(1))\sqrt{n}$ lower-bound construction: for every `0 < ε`, there exists
`n₀ : ℕ` such that for all `n₀ ≤ n`, `besOctahedronFreeGraph n (Nat.sqrt n - 1)` is `n`-balanced
tripartite, $K_3(2)$-free, and has minimum degree at least `n + (1 - ε) * Real.sqrt n`. -/
theorem eventually_besOctahedronFreeGraph {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsBalancedTripartite (besOctahedronFreeGraph n (Nat.sqrt n - 1)) n ∧
      (completeEquipartiteGraph 3 2).Free (besOctahedronFreeGraph n (Nat.sqrt n - 1)) ∧
      (n : ℝ) + (1 - ε) * Real.sqrt (n : ℝ) ≤
        ((besOctahedronFreeGraph n (Nat.sqrt n - 1)).minDegree : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 / ε) ^ 2)
  refine ⟨max 25 m, fun n hn ↦ ?_⟩
  obtain ⟨ht1, hmax⟩ := bes_params_of_ge_twenty_five ((le_max_left _ _).trans hn)
  refine ⟨isBalancedTripartite_besOctahedronFreeGraph n _,
    free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph n _, ?_⟩
  rw [minDegree_besOctahedronFreeGraph ht1 hmax]
  have hs_ge1 : 1 ≤ Nat.sqrt n := by omega
  have hlt_succ : (n : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have hnat : n ≤ (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := (Nat.lt_succ_sqrt n).le
    rw [sq]; exact_mod_cast hnat
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 :=
    (Real.sqrt_le_sqrt hlt_succ).trans_eq (Real.sqrt_sq (by positivity))
  have hdiv_sq : (2 / ε) ^ 2 ≤ (n : ℝ) :=
    hm.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hdiv_le_sqrt : 2 / ε ≤ Real.sqrt (n : ℝ) :=
    (Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)).symm.trans_le (Real.sqrt_le_sqrt hdiv_sq)
  have h2_le_eps : 2 ≤ ε * Real.sqrt (n : ℝ) := by
    have := (div_le_iff₀ hε).mp hdiv_le_sqrt; linarith
  push_cast [Nat.cast_sub hs_ge1]; linarith

/-- Existential asymptotic lower-bound corollary: for every `0 < ε`, there exists `n₀ : ℕ` such
that for all `n₀ ≤ n`, there exists a spanning subgraph `G ≤ completeEquipartiteGraph 3 n` with
decidable adjacency that is `n`-balanced tripartite, $K_3(2)$-free, and satisfies
`n + (1 - ε) * Real.sqrt n ≤ G.minDegree`. -/
theorem eventually_exists_besOctahedronFreeGraph {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (G : SimpleGraph (Fin 3 × Fin n)) (_ : DecidableRel G.Adj),
        G ≤ completeEquipartiteGraph 3 n ∧ IsBalancedTripartite G n ∧
        (completeEquipartiteGraph 3 2).Free G ∧
        (n : ℝ) + (1 - ε) * Real.sqrt (n : ℝ) ≤ (G.minDegree : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := eventually_besOctahedronFreeGraph hε
  exact ⟨n₀, fun n hn ↦ ⟨besOctahedronFreeGraph n (Nat.sqrt n - 1), inferInstance,
    besOctahedronFreeGraph_le_completeEquipartiteGraph n _,
    (hn₀ n hn).1, (hn₀ n hn).2.1, (hn₀ n hn).2.2⟩⟩

end BesConstruction

/-! ### 2. Cyclic Tripartite Gluing Operation $G \odot G'$ -/

section TripartiteGlue

section
variable {V V' : Type*}

/-- Glued `ZMod 3`-indexed vertex family on `V ⊕ V'` sending each `i : ZMod 3` to the disjoint sum
`(P i).disjSum (P' i)`. -/
def gluedTripartition (P : ZMod 3 → Finset V) (P' : ZMod 3 → Finset V') :
    ZMod 3 → Finset (V ⊕ V') := fun i ↦ (P i).disjSum (P' i)
theorem gluedTripartition_def (P : ZMod 3 → Finset V) (P' : ZMod 3 → Finset V') :
    gluedTripartition P P' = fun i ↦ (P i).disjSum (P' i) := rfl
@[simp, grind =] theorem mem_gluedTripartition_iff {P : ZMod 3 → Finset V}
    {P' : ZMod 3 → Finset V'} {i : ZMod 3} {w : V ⊕ V'} :
    w ∈ gluedTripartition P P' i ↔
      (∃ u ∈ P i, Sum.inl u = w) ∨ (∃ u' ∈ P' i, Sum.inr u' = w) := Finset.mem_disjSum
@[grind =] theorem inl_mem_gluedTripartition_iff {P : ZMod 3 → Finset V}
    {P' : ZMod 3 → Finset V'} {i : ZMod 3} {u : V} :
    Sum.inl u ∈ gluedTripartition P P' i ↔ u ∈ P i := Finset.inl_mem_disjSum
@[grind =] theorem inr_mem_gluedTripartition_iff {P : ZMod 3 → Finset V}
    {P' : ZMod 3 → Finset V'} {i : ZMod 3} {u' : V'} :
    Sum.inr u' ∈ gluedTripartition P P' i ↔ u' ∈ P' i := Finset.inr_mem_disjSum
@[simp, grind =] theorem card_gluedTripartition (P : ZMod 3 → Finset V)
    (P' : ZMod 3 → Finset V') (i : ZMod 3) :
    #(gluedTripartition P P' i) = #(P i) + #(P' i) := Finset.card_disjSum (P i) (P' i)

/-- Cyclic gluing $G \odot G'$ of two tripartite graphs `(G, P)` and `(G', P')` on `V ⊕ V'`,
formed from the disjoint union of `G` and `G'` by adding all cross edges between `P i` and
`P' (i + 1)` for every `i : ZMod 3`. -/
def tripartiteGlue (G : SimpleGraph V) (P : ZMod 3 → Finset V)
    (G' : SimpleGraph V') (P' : ZMod 3 → Finset V') : SimpleGraph (V ⊕ V') where
  Adj w₁ w₂ :=
    match w₁, w₂ with
    | Sum.inl u₁, Sum.inl u₂ => G.Adj u₁ u₂
    | Sum.inr u₁', Sum.inr u₂' => G'.Adj u₁' u₂'
    | Sum.inl u, Sum.inr u' => ∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1)
    | Sum.inr u', Sum.inl u => ∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1)
  symm := ⟨fun w₁ w₂ h ↦ by cases w₁ <;> cases w₂; exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨fun w h ↦ by cases w; exacts [G.loopless.irrefl _ h, G'.loopless.irrefl _ h]⟩
theorem tripartiteGlue_def (G : SimpleGraph V) (P : ZMod 3 → Finset V)
    (G' : SimpleGraph V') (P' : ZMod 3 → Finset V') :
    (tripartiteGlue G P G' P').Adj = fun w₁ w₂ ↦
      match w₁, w₂ with
      | Sum.inl u₁, Sum.inl u₂ => G.Adj u₁ u₂
      | Sum.inr u₁', Sum.inr u₂' => G'.Adj u₁' u₂'
      | Sum.inl u, Sum.inr u' => ∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1)
      | Sum.inr u', Sum.inl u => ∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1) := rfl

/-- Decidability of adjacency in `tripartiteGlue`. -/
instance instDecidableRelTripartiteGlueAdj [DecidableEq V] [DecidableEq V']
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod 3 → Finset V)
    (G' : SimpleGraph V') [DecidableRel G'.Adj] (P' : ZMod 3 → Finset V') :
    DecidableRel (tripartiteGlue G P G' P').Adj
  | Sum.inl u₁, Sum.inl u₂ => inferInstanceAs (Decidable (G.Adj u₁ u₂))
  | Sum.inr u₁', Sum.inr u₂' => inferInstanceAs (Decidable (G'.Adj u₁' u₂'))
  | Sum.inl u, Sum.inr u' => inferInstanceAs (Decidable (∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1)))
  | Sum.inr u', Sum.inl u => inferInstanceAs (Decidable (∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1)))

@[simp, grind =] theorem tripartiteGlue_adj_inl_inl {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'} {u₁ u₂ : V} :
    (tripartiteGlue G P G' P').Adj (Sum.inl u₁) (Sum.inl u₂) ↔ G.Adj u₁ u₂ := Iff.rfl
@[simp, grind =] theorem tripartiteGlue_adj_inr_inr {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'} {u₁' u₂' : V'} :
    (tripartiteGlue G P G' P').Adj (Sum.inr u₁') (Sum.inr u₂') ↔ G'.Adj u₁' u₂' := Iff.rfl
@[simp, grind =] theorem tripartiteGlue_adj_inl_inr {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'} {u : V} {u' : V'} :
    (tripartiteGlue G P G' P').Adj (Sum.inl u) (Sum.inr u') ↔
      ∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1) := Iff.rfl
@[simp, grind =] theorem tripartiteGlue_adj_inr_inl {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'} {u' : V'} {u : V} :
    (tripartiteGlue G P G' P').Adj (Sum.inr u') (Sum.inl u) ↔
      ∃ i : ZMod 3, u ∈ P i ∧ u' ∈ P' (i + 1) := Iff.rfl
end

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem zmod_three_ne_add_one (i : ZMod 3) : i ≠ i + 1 := by decide +revert

/-- Gluing two tripartite graphs `(G, P)` and `(G', P')` produces a tripartite graph with
tripartition `gluedTripartition P P'`. -/
theorem IsTripartiteWith.tripartiteGlue {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'}
    (hP : IsTripartiteWith G P) (hP' : IsTripartiteWith G' P') :
    IsTripartiteWith (tripartiteGlue G P G' P') (gluedTripartition P P') := by
  rw [isTripartiteWith_iff]
  refine ⟨fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ ?_, ?_,
    fun i w₁ hw₁ w₂ hw₂ _ hadj ↦ ?_⟩
  · cases w with
    | inl u =>
      exact Finset.disjoint_left.mp (hP.disjoint hij)
        (inl_mem_gluedTripartition_iff.mp hwi) (inl_mem_gluedTripartition_iff.mp hwj)
    | inr u' =>
      exact Finset.disjoint_left.mp (hP'.disjoint hij)
        (inr_mem_gluedTripartition_iff.mp hwi) (inr_mem_gluedTripartition_iff.mp hwj)
  · ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases w with
    | inl u => exact let ⟨i, hi⟩ := hP.exists_mem u; ⟨i, inl_mem_gluedTripartition_iff.mpr hi⟩
    | inr u' => exact let ⟨i, hi⟩ := hP'.exists_mem u'; ⟨i, inr_mem_gluedTripartition_iff.mpr hi⟩
  · rw [Finset.mem_coe] at hw₁ hw₂
    cases w₁ <;> cases w₂
    · exact hP.not_adj_of_mem (inl_mem_gluedTripartition_iff.mp hw₁)
        (inl_mem_gluedTripartition_iff.mp hw₂) hadj
    · obtain ⟨j, hj₁, hj₂⟩ := tripartiteGlue_adj_inl_inr.mp hadj
      exact zmod_three_ne_add_one j ((hP.eq_of_mem_of_mem (inl_mem_gluedTripartition_iff.mp hw₁)
        hj₁).symm.trans (hP'.eq_of_mem_of_mem (inr_mem_gluedTripartition_iff.mp hw₂) hj₂))
    · obtain ⟨j, hj₂, hj₁⟩ := tripartiteGlue_adj_inr_inl.mp hadj
      exact zmod_three_ne_add_one j ((hP.eq_of_mem_of_mem (inl_mem_gluedTripartition_iff.mp hw₂)
        hj₂).symm.trans (hP'.eq_of_mem_of_mem (inr_mem_gluedTripartition_iff.mp hw₁) hj₁))
    · exact hP'.not_adj_of_mem (inr_mem_gluedTripartition_iff.mp hw₁)
        (inr_mem_gluedTripartition_iff.mp hw₂) hadj

/-- Gluing two `n`-balanced tripartite graphs produces a `(2 * n)`-balanced tripartite graph with
tripartition `gluedTripartition P P'`. -/
theorem IsBalancedTripartiteWith.tripartiteGlue {G : SimpleGraph V} {P : ZMod 3 → Finset V}
    {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'} {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hP' : IsBalancedTripartiteWith G' P' n) :
    IsBalancedTripartiteWith (tripartiteGlue G P G' P')
      (gluedTripartition P P') (2 * n) := by
  rw [isBalancedTripartiteWith_iff]
  exact ⟨hP.1.tripartiteGlue hP'.1, fun i ↦ by rw [card_gluedTripartition, hP.2, hP'.2, two_mul]⟩

section DecidableGlue

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P : ZMod 3 → Finset V}
  {G' : SimpleGraph V'} [DecidableRel G'.Adj] {P' : ZMod 3 → Finset V'}

/-- Every left vertex `Sum.inl u` in `tripartiteGlue G P G' P'` has degree `G.degree u + n` when
`G` is tripartite with `P` and `G'` is `n`-balanced tripartite with `P'`. -/
theorem degree_tripartiteGlue_inl {n : ℕ}
    (hP : IsTripartiteWith G P) (hP' : IsBalancedTripartiteWith G' P' n) (u : V) :
    (tripartiteGlue G P G' P').degree (Sum.inl u) = G.degree u + n := by
  obtain ⟨i, hi⟩ := hP.exists_mem u
  rw [← (tripartiteGlue G P G' P').card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    ← hP'.2 (i + 1), ← Finset.card_disjSum]
  congr 1; ext w; rw [mem_neighborFinset, Finset.mem_disjSum]
  cases w with
  | inl v => simp [G.mem_neighborFinset]
  | inr v' =>
    simp only [tripartiteGlue_adj_inl_inr, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
      exists_eq_right, false_or]
    exact ⟨fun ⟨j, hj, hv'⟩ ↦ hP.eq_of_mem_of_mem hj hi ▸ hv', fun hv' ↦ ⟨i, hi, hv'⟩⟩

/-- Every right vertex `Sum.inr u'` in `tripartiteGlue G P G' P'` has degree `G'.degree u' + n`
when `G` is `n`-balanced tripartite with `P` and `G'` is tripartite with `P'`. -/
theorem degree_tripartiteGlue_inr {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hP' : IsTripartiteWith G' P') (u' : V') :
    (tripartiteGlue G P G' P').degree (Sum.inr u') = G'.degree u' + n := by
  obtain ⟨k, hk⟩ := hP'.exists_mem u'
  rw [← (tripartiteGlue G P G' P').card_neighborFinset_eq_degree,
    ← G'.card_neighborFinset_eq_degree, ← hP.2 (k - 1), add_comm, ← Finset.card_disjSum]
  congr 1; ext w; rw [mem_neighborFinset, Finset.mem_disjSum]
  cases w with
  | inl v =>
    simp only [tripartiteGlue_adj_inr_inl, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false]
    exact ⟨fun ⟨j, hv, hj⟩ ↦ eq_sub_of_add_eq (hP'.eq_of_mem_of_mem hj hk) ▸ hv,
      fun hv ↦ ⟨k - 1, hv, by simpa [sub_add_cancel] using hk⟩⟩
  | inr v' => simp [G'.mem_neighborFinset]

/-- Minimum degree formula for `tripartiteGlue`: when `(G, P)` and `(G', P')` are both `n`-balanced
tripartite, `(tripartiteGlue G P G' P').minDegree = n + min G.minDegree G'.minDegree`. -/
theorem minDegree_tripartiteGlue {n : ℕ}
    (hP : IsBalancedTripartiteWith G P n) (hP' : IsBalancedTripartiteWith G' P' n) :
    (tripartiteGlue G P G' P').minDegree = n + min G.minDegree G'.minDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp (hP.card_verts.trans (by ring))
    have hV' : IsEmpty V' := Fintype.card_eq_zero_iff.mp (hP'.card_verts.trans (by ring))
    simp
  · have hneV : Nonempty V := hP.nonempty_verts hn
    have hneV' : Nonempty V' := hP'.nonempty_verts hn
    have hneSum : Nonempty (V ⊕ V') := ⟨Sum.inl hneV.some⟩
    apply le_antisymm
    · obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
      obtain ⟨u', hu'⟩ := G'.exists_minimal_degree_vertex
      have h1 := ((tripartiteGlue G P G' P').minDegree_le_degree (Sum.inl u)).trans_eq
        ((degree_tripartiteGlue_inl hP.1 hP' u).trans (by rw [← hu, add_comm]))
      have h2 := ((tripartiteGlue G P G' P').minDegree_le_degree (Sum.inr u')).trans_eq
        ((degree_tripartiteGlue_inr hP hP'.1 u').trans (by rw [← hu', add_comm]))
      omega
    · refine (tripartiteGlue G P G' P').le_minDegree_of_forall_le_degree _ fun w ↦ ?_
      cases w with
      | inl u => rw [degree_tripartiteGlue_inl hP.1 hP' u]; have := G.minDegree_le_degree u; omega
      | inr u' =>
        rw [degree_tripartiteGlue_inr hP hP'.1 u']; have := G'.minDegree_le_degree u'; omega

/-- No cross pair `(Sum.inl u, Sum.inr v')` lies in any triangle of `tripartiteGlue G P G' P'`. -/
theorem edgeTriangleCount_tripartiteGlue_inl_inr_eq_zero
    (hP : IsTripartiteWith G P) (hP' : IsTripartiteWith G' P') (u : V) (v' : V') :
    edgeTriangleCount (tripartiteGlue G P G' P') (Sum.inl u) (Sum.inr v') = 0 := by
  by_cases hadj : (tripartiteGlue G P G' P').Adj (Sum.inl u) (Sum.inr v')
  · rw [edgeTriangleCount_of_adj hadj, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    obtain ⟨i, hu_mem, hv'_mem⟩ := tripartiteGlue_adj_inl_inr.mp hadj
    intro w hw; rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    cases w with
    | inl x =>
      obtain ⟨j, hx_mem, hv'_mem'⟩ := tripartiteGlue_adj_inr_inl.mp hw.2
      exact hP.not_adj_of_mem hu_mem (add_right_cancel (hP'.eq_of_mem_of_mem hv'_mem' hv'_mem) ▸
        hx_mem) (tripartiteGlue_adj_inl_inl.mp hw.1)
    | inr y' =>
      obtain ⟨j, hu_mem', hy'_mem⟩ := tripartiteGlue_adj_inl_inr.mp hw.1
      exact hP'.not_adj_of_mem hv'_mem (hP.eq_of_mem_of_mem hu_mem' hu_mem ▸ hy'_mem)
        (tripartiteGlue_adj_inr_inr.mp hw.2)
  · exact edgeTriangleCount_of_not_adj hadj

/-- Symmetric form: `edgeTriangleCount (Sum.inr v') (Sum.inl u)` vanishes in
`tripartiteGlue G P G' P'`. -/
theorem edgeTriangleCount_tripartiteGlue_inr_inl_eq_zero
    (hP : IsTripartiteWith G P) (hP' : IsTripartiteWith G' P') (v' : V') (u : V) :
    edgeTriangleCount (tripartiteGlue G P G' P') (Sum.inr v') (Sum.inl u) = 0 := by
  rw [edgeTriangleCount_comm (tripartiteGlue G P G' P'),
    edgeTriangleCount_tripartiteGlue_inl_inr_eq_zero hP hP' u v']

private theorem not_inl_and_inr_mem_cliqueFinset_three
    (hP : IsTripartiteWith G P) (hP' : IsTripartiteWith G' P')
    {S : Finset (V ⊕ V')} (hS : S ∈ (tripartiteGlue G P G' P').cliqueFinset 3)
    {u : V} {v' : V'} (hu : Sum.inl u ∈ S) (hv' : Sum.inr v' ∈ S) : False := by
  have hzero := edgeTriangleCount_tripartiteGlue_inl_inr_eq_zero hP hP' u v'
  rw [edgeTriangleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
  exact hzero S (Finset.mem_filter.mpr ⟨hS, hu, hv', Sum.inl_ne_inr⟩)

end DecidableGlue

private theorem preimage_mem_cliqueFinset_of_forall {U X : Type*} [Fintype U] [DecidableEq U]
    {A : SimpleGraph U} [DecidableRel A.Adj] {B : SimpleGraph X} (emb : U ↪ X)
    (hadj : ∀ {u₁ u₂ : U}, B.Adj (emb u₁) (emb u₂) ↔ A.Adj u₁ u₂)
    {S : Finset X} (hS : B.IsNClique 3 S) (hall : ∀ w ∈ S, ∃ u : U, emb u = w) :
    S.preimage emb emb.injective.injOn ∈ A.cliqueFinset 3 ∧
      (S.preimage emb emb.injective.injOn).map emb = S := by
  have hmap : (S.preimage emb emb.injective.injOn).map emb = S := by
    ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw; exact Finset.mem_preimage.mp ha
    · obtain ⟨a, rfl⟩ := hall w hw; exact Finset.mem_map_of_mem emb (Finset.mem_preimage.mpr hw)
  refine ⟨mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hne ↦ ?_,
    by rw [← Finset.card_map emb, hmap, hS.2]⟩, hmap⟩
  rw [Finset.mem_coe, Finset.mem_preimage] at ha hb
  exact hadj.mp (hS.1 ha hb (emb.injective.ne hne))

/-- The number of triangles in `tripartiteGlue G P G' P'` equals the sum of the numbers of
triangles in `G` and `G'`. -/
theorem card_cliqueFinset_three_tripartiteGlue {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : ZMod 3 → Finset V} {G' : SimpleGraph V'} [DecidableRel G'.Adj]
    {P' : ZMod 3 → Finset V'} (hP : IsTripartiteWith G P) (hP' : IsTripartiteWith G' P') :
    #((tripartiteGlue G P G' P').cliqueFinset 3) =
      #(G.cliqueFinset 3) + #(G'.cliqueFinset 3) := by
  let inlMap : Finset V ↪ Finset (V ⊕ V') :=
    ⟨fun t ↦ t.map Function.Embedding.inl, Finset.map_injective _⟩
  let inrMap : Finset V' ↪ Finset (V ⊕ V') :=
    ⟨fun t' ↦ t'.map Function.Embedding.inr, Finset.map_injective _⟩
  have hdisj : Disjoint ((G.cliqueFinset 3).map inlMap) ((G'.cliqueFinset 3).map inrMap) := by
    refine Finset.disjoint_left.mpr fun S hL hR ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hL; obtain ⟨t', _, heq⟩ := Finset.mem_map.mp hR
    have ht_card : #t = 3 := (mem_cliqueFinset_iff.mp ht).2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #t)
    change t'.map Function.Embedding.inr = t.map Function.Embedding.inl at heq
    obtain ⟨_, _, hv'⟩ := Finset.mem_map.mp (heq.symm ▸ Finset.mem_map_of_mem _ hu)
    exact Sum.inl_ne_inr hv'.symm
  have hunion : (tripartiteGlue G P G' P').cliqueFinset 3 =
      (G.cliqueFinset 3).map inlMap ∪ (G'.cliqueFinset 3).map inrMap := by
    ext S; rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
    · have hS_clq := mem_cliqueFinset_iff.mp hS
      by_cases hex : ∃ v' : V', Sum.inr v' ∈ S
      · obtain ⟨v₀', hv₀'⟩ := hex
        obtain ⟨hm, he⟩ := preimage_mem_cliqueFinset_of_forall Function.Embedding.inr
          tripartiteGlue_adj_inr_inr hS_clq fun w hw ↦ by
            cases w with
            | inl u => exact False.elim (not_inl_and_inr_mem_cliqueFinset_three hP hP' hS hw hv₀')
            | inr a => exact ⟨a, rfl⟩
        exact Or.inr ⟨_, hm, he⟩
      · obtain ⟨hm, he⟩ := preimage_mem_cliqueFinset_of_forall Function.Embedding.inl
          tripartiteGlue_adj_inl_inl hS_clq fun w hw ↦ by
            cases w with
            | inl a => exact ⟨a, rfl⟩
            | inr v' => exact False.elim (hex ⟨v', hw⟩)
        exact Or.inl ⟨_, hm, he⟩
    · rcases h with ⟨t, ht, rfl⟩ | ⟨t', ht', rfl⟩
      · rw [mem_cliqueFinset_iff] at ht ⊢; refine ⟨fun x hx y hy hne ↦ ?_, by simp [inlMap, ht.2]⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        exact ht.1 ha hb fun h ↦ hne (congrArg Sum.inl h)
      · rw [mem_cliqueFinset_iff] at ht' ⊢
        refine ⟨fun x hx y hy hne ↦ ?_, by simp [inrMap, ht'.2]⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        exact ht'.1 ha hb fun h ↦ hne (congrArg Sum.inr h)
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private theorem fst_ne {α : Type*} {i k : Fin 3} (hik : i ≠ k) (a b : α) :
    (i, a).1 ≠ (k, b).1 := hik

private theorem not_isContained_of_forall_eq_map {W U X : Type*} {K : SimpleGraph W}
    {A : SimpleGraph U} {B : SimpleGraph X} (hFree : K.Free A) (f : Copy K B)
    (emb : U → X) (hadj_iff : ∀ {u₁ u₂ : U}, B.Adj (emb u₁) (emb u₂) ↔ A.Adj u₁ u₂)
    (hall : ∀ w : W, ∃ u : U, f w = emb u) : False := by
  let gFun : W → U := fun w ↦ Classical.choose (hall w)
  have hg : ∀ w : W, emb (gFun w) = f w := fun w ↦ (Classical.choose_spec (hall w)).symm
  refine hFree ⟨⟨⟨gFun, fun {p q} hadj ↦ ?_⟩, fun p q heq ↦ ?_⟩⟩
  · have h : B.Adj (f p) (f q) := f.toHom.map_adj hadj
    rw [← hg p, ← hg q] at h; exact hadj_iff.mp h
  · change gFun p = gFun q at heq
    exact f.injective ((hg p).symm.trans ((congrArg emb heq).trans (hg q)))

/-- Cyclic gluing preserves $K_3(s)$-freeness for every `1 ≤ s`: if `(G, P)` and `(G', P')` are
tripartite and both `G` and `G'` are `(completeEquipartiteGraph 3 s)`-free, then
`tripartiteGlue G P G' P'` is `(completeEquipartiteGraph 3 s)`-free. -/
theorem free_completeEquipartiteGraph_three_tripartiteGlue {G : SimpleGraph V}
    {P : ZMod 3 → Finset V} {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'} {s : ℕ}
    (hs : 1 ≤ s) (hP : IsTripartiteWith G P) (hP' : IsTripartiteWith G' P')
    (hG : (completeEquipartiteGraph 3 s).Free G)
    (hG' : (completeEquipartiteGraph 3 s).Free G') :
    (completeEquipartiteGraph 3 s).Free (tripartiteGlue G P G' P') := by
  classical
  intro ⟨f⟩
  let H := tripartiteGlue G P G' P'
  have hno_cross : ∀ {p q r : Fin 3 × Fin s}, p.1 ≠ q.1 → q.1 ≠ r.1 → p.1 ≠ r.1 →
      ∀ {u : V} {v' : V'}, ¬ (f p = Sum.inl u ∧ f q = Sum.inr v') := by
    intro p q r hpq hqr hpr u v' ⟨hfp, hfq⟩
    have htri : ({f p, f q, f r} : Finset (V ⊕ V')) ∈ H.cliqueFinset 3 :=
      mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
        ⟨f.toHom.map_adj hpq, f.toHom.map_adj hpr, f.toHom.map_adj hqr⟩)
    have hinl : Sum.inl u ∈ ({f p, f q, f r} : Finset (V ⊕ V')) :=
      hfp ▸ Finset.mem_insert_self (f p) _
    have hinr : Sum.inr v' ∈ ({f p, f q, f r} : Finset (V ⊕ V')) :=
      hfq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self (f q) _))
    exact not_inl_and_inr_mem_cliqueFinset_three hP hP' htri hinl hinr
  let j₀ : Fin s := ⟨0, hs⟩
  cases hf0 : f (0, j₀) with
  | inl u₀ =>
    obtain ⟨u₁, hf1⟩ : ∃ u₁ : V, f (1, j₀) = Sum.inl u₁ := by
      cases h : f (1, j₀) with
      | inl u₁ => exact ⟨u₁, rfl⟩
      | inr v' => exact False.elim (hno_cross (r := (2, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨hf0, h⟩)
    refine not_isContained_of_forall_eq_map hG f Sum.inl tripartiteGlue_adj_inl_inl fun ⟨i, j⟩ ↦ ?_
    cases h : f (i, j) with
    | inl u => exact ⟨u, rfl⟩
    | inr v' =>
      exfalso; fin_cases i
      · exact hno_cross (r := (2, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨hf1, h⟩
      · exact hno_cross (r := (2, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨hf0, h⟩
      · exact hno_cross (r := (1, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨hf0, h⟩
  | inr u₀' =>
    obtain ⟨u₁', hf1⟩ : ∃ u₁' : V', f (1, j₀) = Sum.inr u₁' := by
      cases h : f (1, j₀) with
      | inl u => exact False.elim (hno_cross (r := (2, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨h, hf0⟩)
      | inr u₁' => exact ⟨u₁', rfl⟩
    refine not_isContained_of_forall_eq_map hG' f Sum.inr tripartiteGlue_adj_inr_inr
      fun ⟨i, j⟩ ↦ ?_
    cases h : f (i, j) with
    | inr u' => exact ⟨u', rfl⟩
    | inl u =>
      exfalso; fin_cases i
      · exact hno_cross (r := (2, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨h, hf1⟩
      · exact hno_cross (r := (2, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨h, hf0⟩
      · exact hno_cross (r := (1, j₀)) (fst_ne (by decide) _ _)
          (fst_ne (by decide) _ _) (fst_ne (by decide) _ _) ⟨h, hf0⟩

/-- Octahedral ($s = 2$) specialization: gluing two $K_3(2)$-free tripartite graphs yields a
$K_3(2)$-free tripartite graph. -/
theorem free_completeEquipartiteGraph_three_two_tripartiteGlue {G : SimpleGraph V}
    {P : ZMod 3 → Finset V} {G' : SimpleGraph V'} {P' : ZMod 3 → Finset V'}
    (hP : IsTripartiteWith G P) (hP' : IsTripartiteWith G' P')
    (hG : (completeEquipartiteGraph 3 2).Free G)
    (hG' : (completeEquipartiteGraph 3 2).Free G') :
    (completeEquipartiteGraph 3 2).Free (tripartiteGlue G P G' P') :=
  free_completeEquipartiteGraph_three_tripartiteGlue (by decide) hP hP' hG hG'

end TripartiteGlue

/-! ### 3. Self-Gluing Specialization $G_1 \odot G_1$ and Concrete `(10, 2)` Benchmark -/

section SelfGluingAndBenchmarks

/-- Self-glued balanced tripartite graph $G_1 \odot G_1$ on
`(Fin 3 × Fin n) ⊕ (Fin 3 × Fin n)` obtained by gluing `besOctahedronFreeGraph n t` with itself
along `equipartiteTripartition n`. -/
def gluedBesOctahedronFreeGraph (n t : ℕ) :
    SimpleGraph ((Fin 3 × Fin n) ⊕ (Fin 3 × Fin n)) :=
  tripartiteGlue (besOctahedronFreeGraph n t) (equipartiteTripartition n)
    (besOctahedronFreeGraph n t) (equipartiteTripartition n)

theorem gluedBesOctahedronFreeGraph_def (n t : ℕ) :
    gluedBesOctahedronFreeGraph n t =
      tripartiteGlue (besOctahedronFreeGraph n t) (equipartiteTripartition n)
        (besOctahedronFreeGraph n t) (equipartiteTripartition n) := rfl

/-- Decidability of adjacency in `gluedBesOctahedronFreeGraph`. -/
instance instDecidableRelGluedBesOctahedronFreeGraphAdj (n t : ℕ) :
    DecidableRel (gluedBesOctahedronFreeGraph n t).Adj :=
  inferInstanceAs <| DecidableRel (tripartiteGlue (besOctahedronFreeGraph n t)
    (equipartiteTripartition n) (besOctahedronFreeGraph n t) (equipartiteTripartition n)).Adj

/-- `gluedBesOctahedronFreeGraph n t` is `(2 * n)`-balanced tripartite with
`gluedTripartition (equipartiteTripartition n) (equipartiteTripartition n)`. -/
theorem isBalancedTripartiteWith_gluedBesOctahedronFreeGraph (n t : ℕ) :
    IsBalancedTripartiteWith (gluedBesOctahedronFreeGraph n t)
      (gluedTripartition (equipartiteTripartition n) (equipartiteTripartition n)) (2 * n) :=
  (isBalancedTripartiteWith_besOctahedronFreeGraph n t).tripartiteGlue
    (isBalancedTripartiteWith_besOctahedronFreeGraph n t)

/-- `gluedBesOctahedronFreeGraph n t` is a `(2 * n)`-balanced tripartite graph. -/
theorem isBalancedTripartite_gluedBesOctahedronFreeGraph (n t : ℕ) :
    IsBalancedTripartite (gluedBesOctahedronFreeGraph n t) (2 * n) :=
  (isBalancedTripartiteWith_gluedBesOctahedronFreeGraph n t).isBalancedTripartite

/-- `gluedBesOctahedronFreeGraph n t` is $K_3(2)$-free for all `n t : ℕ`. -/
theorem free_completeEquipartiteGraph_three_two_gluedBesOctahedronFreeGraph (n t : ℕ) :
    (completeEquipartiteGraph 3 2).Free (gluedBesOctahedronFreeGraph n t) :=
  free_completeEquipartiteGraph_three_two_tripartiteGlue
    (isBalancedTripartiteWith_besOctahedronFreeGraph n t).1
    (isBalancedTripartiteWith_besOctahedronFreeGraph n t).1
    (free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph n t)
    (free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph n t)

/-- For `1 ≤ t` and `max (t ^ 2 + t + 1) (5 * t) ≤ n`, the self-glued graph
`gluedBesOctahedronFreeGraph n t` has exact minimum degree `2 * n + t`. -/
theorem minDegree_gluedBesOctahedronFreeGraph {n t : ℕ} (ht : 1 ≤ t)
    (hn : max (t ^ 2 + t + 1) (5 * t) ≤ n) :
    (gluedBesOctahedronFreeGraph n t).minDegree = 2 * n + t := by
  have hB := isBalancedTripartiteWith_besOctahedronFreeGraph n t
  have hEq : (gluedBesOctahedronFreeGraph n t).minDegree =
      (tripartiteGlue (besOctahedronFreeGraph n t) (equipartiteTripartition n)
        (besOctahedronFreeGraph n t) (equipartiteTripartition n)).minDegree := rfl
  rw [hEq, minDegree_tripartiteGlue hB hB, min_self, minDegree_besOctahedronFreeGraph ht hn]
  omega

/-- `gluedBesOctahedronFreeGraph n t` has exactly twice as many triangles as
`besOctahedronFreeGraph n t`. -/
theorem card_cliqueFinset_three_gluedBesOctahedronFreeGraph (n t : ℕ) :
    #((gluedBesOctahedronFreeGraph n t).cliqueFinset 3) =
      2 * #((besOctahedronFreeGraph n t).cliqueFinset 3) := by
  have hT := (isBalancedTripartiteWith_besOctahedronFreeGraph n t).1
  have hEq : #((gluedBesOctahedronFreeGraph n t).cliqueFinset 3) =
      #((tripartiteGlue (besOctahedronFreeGraph n t) (equipartiteTripartition n)
        (besOctahedronFreeGraph n t) (equipartiteTripartition n)).cliqueFinset 3) := rfl
  rw [hEq, card_cliqueFinset_three_tripartiteGlue hT hT, two_mul]

/-- Combined extremal properties of `gluedBesOctahedronFreeGraph n t`: for `1 ≤ t` and
`max (t ^ 2 + t + 1) (5 * t) ≤ n`, `gluedBesOctahedronFreeGraph n t` is `(2 * n)`-balanced
tripartite, $K_3(2)$-free, and has exact minimum degree `2 * n + t`. -/
theorem isBalancedTripartite_and_free_and_minDegree_gluedBesOctahedronFreeGraph {n t : ℕ}
    (ht : 1 ≤ t) (hn : max (t ^ 2 + t + 1) (5 * t) ≤ n) :
    IsBalancedTripartite (gluedBesOctahedronFreeGraph n t) (2 * n) ∧
      (completeEquipartiteGraph 3 2).Free (gluedBesOctahedronFreeGraph n t) ∧
      (gluedBesOctahedronFreeGraph n t).minDegree = 2 * n + t :=
  ⟨isBalancedTripartite_gluedBesOctahedronFreeGraph n t,
    free_completeEquipartiteGraph_three_two_gluedBesOctahedronFreeGraph n t,
    minDegree_gluedBesOctahedronFreeGraph ht hn⟩

/-- Asymptotic $2n + (1 - o(1))\sqrt{n}$ self-gluing theorem: for every `0 < ε`, there exists
`n₀ : ℕ` such that for all `n₀ ≤ n`, `gluedBesOctahedronFreeGraph n (Nat.sqrt n - 1)` is
`(2 * n)`-balanced tripartite, $K_3(2)$-free, and has minimum degree at least
`2 * n + (1 - ε) * Real.sqrt n`. -/
theorem eventually_gluedBesOctahedronFreeGraph {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsBalancedTripartite (gluedBesOctahedronFreeGraph n (Nat.sqrt n - 1)) (2 * n) ∧
      (completeEquipartiteGraph 3 2).Free (gluedBesOctahedronFreeGraph n (Nat.sqrt n - 1)) ∧
      2 * (n : ℝ) + (1 - ε) * Real.sqrt (n : ℝ) ≤
        ((gluedBesOctahedronFreeGraph n (Nat.sqrt n - 1)).minDegree : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := eventually_besOctahedronFreeGraph hε
  refine ⟨max 25 n₀, fun n hn ↦ ?_⟩
  obtain ⟨ht1, hmax⟩ := bes_params_of_ge_twenty_five ((le_max_left _ _).trans hn)
  have hbase := (hn₀ n ((le_max_right _ _).trans hn)).2.2
  rw [minDegree_besOctahedronFreeGraph ht1 hmax] at hbase
  refine ⟨isBalancedTripartite_gluedBesOctahedronFreeGraph n _,
    free_completeEquipartiteGraph_three_two_gluedBesOctahedronFreeGraph n _, ?_⟩
  rw [minDegree_gluedBesOctahedronFreeGraph ht1 hmax]
  push_cast at hbase ⊢; linarith

/-- Concrete non-vacuity benchmark at `(n, t) = (10, 2)` (`max (2 ^ 2 + 2 + 1) (5 * 2) = 10 ≤ 10`):
`besOctahedronFreeGraph 10 2` is `10`-balanced tripartite, $K_3(2)$-free, and has exact minimum
degree `12`, while its self-gluing `gluedBesOctahedronFreeGraph 10 2` is `20`-balanced tripartite,
$K_3(2)$-free, and has exact minimum degree `22`. -/
theorem besOctahedronFreeGraph_ten_two_benchmarks :
    IsBalancedTripartite (besOctahedronFreeGraph 10 2) 10 ∧
      (completeEquipartiteGraph 3 2).Free (besOctahedronFreeGraph 10 2) ∧
      (besOctahedronFreeGraph 10 2).minDegree = 12 ∧
      IsBalancedTripartite (gluedBesOctahedronFreeGraph 10 2) 20 ∧
      (completeEquipartiteGraph 3 2).Free (gluedBesOctahedronFreeGraph 10 2) ∧
      (gluedBesOctahedronFreeGraph 10 2).minDegree = 22 := by
  have ht : 1 ≤ (2 : ℕ) := by decide
  have hn : max ((2 : ℕ) ^ 2 + 2 + 1) (5 * 2) ≤ 10 := by decide
  exact ⟨isBalancedTripartite_besOctahedronFreeGraph 10 2,
    free_completeEquipartiteGraph_three_two_besOctahedronFreeGraph 10 2,
    minDegree_besOctahedronFreeGraph ht hn,
    isBalancedTripartite_gluedBesOctahedronFreeGraph 10 2,
    free_completeEquipartiteGraph_three_two_gluedBesOctahedronFreeGraph 10 2,
    minDegree_gluedBesOctahedronFreeGraph ht hn⟩

end SelfGluingAndBenchmarks

end Papers.arxiv_2411_19773
