module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import PaperLib.Combinatorics.Sandpile.Abelian
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sandpile Configurations and Statistics on Complete Bipartite Graphs

Graph-theoretic and combinatorial foundations for the Abelian and stochastic sandpile models on
the sinked complete bipartite graph $K_{m, n}^0$ (`m, n : ℕ`, including `m = 0`), with vertex set
$\{v^t_0, v^t_1, \dots, v^t_m\} \sqcup \{v^b_1, \dots, v^b_n\}$ and absorbing sink $v^t_0$.

## Main declarations

- `BipartiteVertex`, `completeBipartiteSinkGraph`, `degree_none`, `degree_top`, `degree_bot`,
  `connected_completeBipartiteSinkGraph`: sinked complete bipartite graph $K_{m, n}^0$ on
  `Option (Fin m ⊕ Fin n)`, computable adjacency decidability, vertex degrees, and connectedness.
- `topSubset`, `botSubset`, `bipartiteSubset`, `card_filter_product_adj`,
  `card_edgeFinset_induce_some`, `card_edgeFinset_comap_induce`: decomposition of non-sink subsets
  $U \subseteq [m] \sqcup [n]$ into $(A, B)$ and induced edge count $|A| \cdot |B|$.
- `BipartiteConfig`, `bipartiteConfigEquivFun`, `IsBipartiteStable`,
  `isBipartiteStable_iff_isSandpileStable`, `StableBipartiteConfig`, `stableBipartiteEquiv`,
  `maxStableBipartiteConfig`: configurations $\mathrm{Config}_{m, n}$, pointwise operations, stable
  configurations $\mathrm{Stable}_{m, n}$ of size $n^m (m + 1)^n$, equivalence with
  `(completeBipartiteSinkGraph m n).StableSandpile`, and maximal stable configuration $c^{\max}$.
- `inc`, `sum_prefix_inc_le_sum`, `IsSorted`, `BipartiteConfig.sort`, `thresholdCount`,
  `apply_lt_succ_iff_lt_thresholdCount`, `sum_prefix_add_sum_thresholdCount_of_monotone`,
  `sum_add_sum_thresholdCount_of_lt`: non-decreasing rearrangement $\mathrm{inc}(a)$, sorted
  configurations, threshold count sequence $k_j = |\{i \in [m] : c^t_i < j\}|$, and partial/full
  top-sum identities.
- `level`, `level_sort`, `level_eq_sum_bot_sub_sum_thresholdCount`,
  `level_le_mul_sub_one_of_stable`, `level_maxStableBipartiteConfig`: `ℤ`-valued level statistic
  $\mathrm{level}(c) = \sum_i c^t_i + \sum_j c^b_j - m n$, stable formula, and sharp bound
  $m(n - 1)$.
- `fig1InitConfig`, `fig1FinalConfig`, `fig1_reflTransGen_detToppleStep`, `detStab_fig1InitConfig`:
  explicit 3-step deterministic stabilisation of $(2, 1; 0, 2)$ to $(1, 0; 2, 1)$ on $K_{2, 2}^0$.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  - `\label{sec:intro}` ($K_{m, n}^0$, $\mathrm{Config}_{m, n}$, $\mathrm{Stable}_{m, n}$,
    $c^{\max}$, $\mathrm{inc}$, sorted configurations): `BipartiteVertex`,
    `completeBipartiteSinkGraph`, `degree_none`, `degree_top`, `degree_bot`,
    `connected_completeBipartiteSinkGraph`, `BipartiteConfig`, `IsBipartiteStable`,
    `StableBipartiteConfig`, `stableBipartiteEquiv`, `maxStableBipartiteConfig`, `inc`,
    `IsSorted`, `BipartiteConfig.sort`.
  - `\label{fig:Detstab}` (deterministic stabilisation trace on $K_{2, 2}^0$): `fig1InitConfig`,
    `fig1Step1Config`, `fig1Step2Config`, `fig1FinalConfig`, `fig1_detToppleStep_one`,
    `fig1_detToppleStep_two`, `fig1_detToppleStep_three`, `fig1_reflTransGen_detToppleStep`,
    `detStab_fig1InitConfig`.
  - `\label{eq:def_level}` (level statistic and upper bound): `level`, `level_sort`,
    `level_le_mul_sub_one_of_stable`, `level_maxStableBipartiteConfig`.
  - `\label{subsec:charac}`, `\label{eq:top-sum}` (subset decomposition,
    threshold vector $k_j$, top-sum identity, and stable level formula): `topSubset`, `botSubset`,
    `bipartiteSubset`, `card_filter_product_adj`, `card_edgeFinset_induce_some`, `thresholdCount`,
    `apply_lt_succ_iff_lt_thresholdCount`, `sum_prefix_add_sum_thresholdCount_of_monotone`,
    `sum_add_sum_thresholdCount_of_lt`, `level_eq_sum_bot_sub_sum_thresholdCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. The sinked complete bipartite graph `K_{m, n}^0` -/

section Graph

/-- Non-sink vertices of $K_{m, n}^0$: `Sum.inl i` is top vertex $v^t_{i+1}$ and `Sum.inr j` is
bottom vertex $v^b_{j+1}$, while `none : Option (Fin m ⊕ Fin n)` is the sink vertex $v^t_0$. -/
abbrev BipartiteVertex (m n : ℕ) : Type := Fin m ⊕ Fin n

/-- The sinked complete bipartite graph $K_{m, n}^0$ on `Option (Fin m ⊕ Fin n)`, joining
`{none} ∪ {some (.inl i) | i : Fin m}` to `{some (.inr j) | j : Fin n}`. -/
def completeBipartiteSinkGraph (m n : ℕ) : SimpleGraph (Option (Fin m ⊕ Fin n)) where
  Adj x y := x.elim false Sum.isRight ≠ y.elim false Sum.isRight
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Computable decidability of adjacency in `completeBipartiteSinkGraph m n`. -/
instance instDecidableRelCompleteBipartiteSinkGraphAdj (m n : ℕ) :
    DecidableRel (completeBipartiteSinkGraph m n).Adj :=
  fun x y ↦ decidable_of_iff (x.elim false Sum.isRight ≠ y.elim false Sum.isRight) Iff.rfl

/-- Restricting `completeBipartiteSinkGraph m n` to the non-sink vertices `Fin m ⊕ Fin n` via
`Option.some` recovers Mathlib's `completeBipartiteGraph (Fin m) (Fin n)`. -/
@[simp] theorem comap_some_completeBipartiteSinkGraph (m n : ℕ) :
    (completeBipartiteSinkGraph m n).comap Option.some =
      completeBipartiteGraph (Fin m) (Fin n) := by
  ext u v
  rcases u with i | j
  · rcases v with i' | j' <;> simp [completeBipartiteSinkGraph]
  · rcases v with i' | j' <;> simp [completeBipartiteSinkGraph]

/-- Equivalence `Option (Fin m ⊕ Fin n) ≃ Option (Fin m) ⊕ Fin n` grouping the sink `none` with
the top part `Fin m`. -/
def bipartiteSinkVertEquiv (m n : ℕ) :
    Option (Fin m ⊕ Fin n) ≃ Option (Fin m) ⊕ Fin n where
  toFun
    | none => .inl none
    | some (.inl i) => .inl (some i)
    | some (.inr j) => .inr j
  invFun
    | .inl none => none
    | .inl (some i) => some (.inl i)
    | .inr j => some (.inr j)
  left_inv x := by rcases x with _ | (_ | _) <;> rfl
  right_inv y := by rcases y with (_ | _) | _ <;> rfl

/-- Graph isomorphism between `completeBipartiteSinkGraph m n` and Mathlib's
`completeBipartiteGraph (Option (Fin m)) (Fin n)` ($K_{m + 1, n}$ with distinguished top sink
`none`). -/
def completeBipartiteSinkGraphIso (m n : ℕ) :
    completeBipartiteSinkGraph m n ≃g completeBipartiteGraph (Option (Fin m)) (Fin n) where
  toEquiv := bipartiteSinkVertEquiv m n
  map_rel_iff' {x y} := by
    rcases x with _ | (i | j)
    · rcases y with _ | (i' | j') <;> simp [bipartiteSinkVertEquiv, completeBipartiteSinkGraph]
    · rcases y with _ | (i' | j') <;> simp [bipartiteSinkVertEquiv, completeBipartiteSinkGraph]
    · rcases y with _ | (i' | j') <;> simp [bipartiteSinkVertEquiv, completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraphIso_apply_none (m n : ℕ) :
    completeBipartiteSinkGraphIso m n none = .inl none := rfl

@[simp] theorem completeBipartiteSinkGraphIso_apply_inl (m n : ℕ) (i : Fin m) :
    completeBipartiteSinkGraphIso m n (some (.inl i)) = .inl (some i) := rfl

@[simp] theorem completeBipartiteSinkGraphIso_apply_inr (m n : ℕ) (j : Fin n) :
    completeBipartiteSinkGraphIso m n (some (.inr j)) = .inr j := rfl

@[simp] theorem completeBipartiteSinkGraph_adj_none_inl {m n : ℕ} (i : Fin m) :
    ¬ (completeBipartiteSinkGraph m n).Adj none (some (.inl i)) := by
  simp [completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraph_adj_inl_none {m n : ℕ} (i : Fin m) :
    ¬ (completeBipartiteSinkGraph m n).Adj (some (.inl i)) none := by
  simp [completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraph_adj_none_inr {m n : ℕ} (j : Fin n) :
    (completeBipartiteSinkGraph m n).Adj none (some (.inr j)) := by
  simp [completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraph_adj_inr_none {m n : ℕ} (j : Fin n) :
    (completeBipartiteSinkGraph m n).Adj (some (.inr j)) none := by
  simp [completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraph_adj_inl_inl {m n : ℕ} (i i' : Fin m) :
    ¬ (completeBipartiteSinkGraph m n).Adj (some (.inl i)) (some (.inl i')) := by
  simp [completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraph_adj_inl_inr {m n : ℕ} (i : Fin m) (j : Fin n) :
    (completeBipartiteSinkGraph m n).Adj (some (.inl i)) (some (.inr j)) := by
  simp [completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraph_adj_inr_inl {m n : ℕ} (j : Fin n) (i : Fin m) :
    (completeBipartiteSinkGraph m n).Adj (some (.inr j)) (some (.inl i)) := by
  simp [completeBipartiteSinkGraph]

@[simp] theorem completeBipartiteSinkGraph_adj_inr_inr {m n : ℕ} (j j' : Fin n) :
    ¬ (completeBipartiteSinkGraph m n).Adj (some (.inr j)) (some (.inr j')) := by
  simp [completeBipartiteSinkGraph]

/-- Neighbours of the sink `none` in `completeBipartiteSinkGraph m n`. -/
theorem completeBipartiteSinkGraph_adj_none_iff {m n : ℕ} {x : Option (Fin m ⊕ Fin n)} :
    (completeBipartiteSinkGraph m n).Adj none x ↔ ∃ j : Fin n, x = some (.inr j) := by
  cases x with
  | none => simp
  | some v => cases v <;> simp

/-- Neighbours of `some (.inl i)` in `completeBipartiteSinkGraph m n`. -/
theorem completeBipartiteSinkGraph_adj_some_inl_iff {m n : ℕ} {i : Fin m}
    {x : Option (Fin m ⊕ Fin n)} :
    (completeBipartiteSinkGraph m n).Adj (some (.inl i)) x ↔ ∃ j : Fin n, x = some (.inr j) := by
  cases x with
  | none => simp
  | some v => cases v <;> simp

/-- Neighbours of `some (.inr j)` in `completeBipartiteSinkGraph m n`. -/
theorem completeBipartiteSinkGraph_adj_some_inr_iff {m n : ℕ} {j : Fin n}
    {x : Option (Fin m ⊕ Fin n)} :
    (completeBipartiteSinkGraph m n).Adj (some (.inr j)) x ↔
      x = none ∨ ∃ i : Fin m, x = some (.inl i) := by
  cases x with
  | none => simp
  | some v => cases v <;> simp

/-- Explicit neighbourhood of `none` in `completeBipartiteSinkGraph m n`. -/
theorem neighborFinset_none (m n : ℕ) :
    (completeBipartiteSinkGraph m n).neighborFinset none =
      Finset.univ.map ⟨fun j : Fin n ↦ some (.inr j),
        fun _ _ h ↦ Sum.inr_injective (Option.some_injective _ h)⟩ := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, completeBipartiteSinkGraph_adj_none_iff,
    Finset.mem_map, Finset.mem_univ, true_and, eq_comm]
  rfl

/-- Explicit neighbourhood of `some (.inl i)` in `completeBipartiteSinkGraph m n`. -/
theorem neighborFinset_top (m n : ℕ) (i : Fin m) :
    (completeBipartiteSinkGraph m n).neighborFinset (some (.inl i)) =
      Finset.univ.map ⟨fun j : Fin n ↦ some (.inr j),
        fun _ _ h ↦ Sum.inr_injective (Option.some_injective _ h)⟩ := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, completeBipartiteSinkGraph_adj_some_inl_iff,
    Finset.mem_map, Finset.mem_univ, true_and, eq_comm]
  rfl

/-- Explicit neighbourhood of `some (.inr j)` in `completeBipartiteSinkGraph m n`. -/
theorem neighborFinset_bot (m n : ℕ) (j : Fin n) :
    (completeBipartiteSinkGraph m n).neighborFinset (some (.inr j)) =
      insert none (Finset.univ.map ⟨fun i : Fin m ↦ some (.inl i),
        fun _ _ h ↦ Sum.inl_injective (Option.some_injective _ h)⟩) := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, completeBipartiteSinkGraph_adj_some_inr_iff,
    Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, eq_comm]
  rfl

/-- The sink vertex $v^t_0$ has degree $n$ in $K_{m, n}^0$. -/
@[simp, grind =] theorem degree_none (m n : ℕ) :
    (completeBipartiteSinkGraph m n).degree none = n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_none, Finset.card_map,
    Finset.card_fin]

/-- Every top vertex $v^t_i$ has degree $n$ in $K_{m, n}^0$. -/
@[simp, grind =] theorem degree_top (m n : ℕ) (i : Fin m) :
    (completeBipartiteSinkGraph m n).degree (some (.inl i)) = n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_map,
    Finset.card_fin]

/-- Every bottom vertex $v^b_j$ has degree $m + 1$ in $K_{m, n}^0$. -/
@[simp, grind =] theorem degree_bot (m n : ℕ) (j : Fin n) :
    (completeBipartiteSinkGraph m n).degree (some (.inr j)) = m + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_bot,
    Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_fin, add_comm]

/-- Top vertices $v^t_i$ are not adjacent to the sink $v^t_0$ in $K_{m, n}^0$. -/
@[grind =] theorem sinkNeighbors_inl (m n : ℕ) (i : Fin m) :
    (completeBipartiteSinkGraph m n).sinkNeighbors (.inl i) = 0 := by
  simp

/-- Bottom vertices $v^b_j$ are adjacent to the sink $v^t_0$ in $K_{m, n}^0$. -/
@[grind =] theorem sinkNeighbors_inr (m n : ℕ) (j : Fin n) :
    (completeBipartiteSinkGraph m n).sinkNeighbors (.inr j) = 1 := by
  simp

/-- Whenever `n ≥ 1` (`[NeZero n]`), $K_{m, n}^0$ is connected (for all `m : ℕ`, including `0`). -/
theorem connected_completeBipartiteSinkGraph (m n : ℕ) [NeZero n] :
    (completeBipartiteSinkGraph m n).Connected := by
  let j₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hreach : ∀ x : Option (Fin m ⊕ Fin n),
      (completeBipartiteSinkGraph m n).Reachable none x := fun x ↦
    match x with
    | none => .refl none
    | some (.inr j) => (completeBipartiteSinkGraph_adj_none_inr j).reachable
    | some (.inl i) => (completeBipartiteSinkGraph_adj_none_inr j₀).reachable.trans
        (completeBipartiteSinkGraph_adj_inr_inl j₀ i).reachable
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-! ### Top/bottom subset decomposition and induced non-sink edge counts -/

/-- Top index subset `{i : Fin m | .inl i ∈ U}` extracted from `U : Finset (Fin m ⊕ Fin n)`. -/
def topSubset {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) : Finset (Fin m) := U.toLeft

theorem topSubset_def {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) : topSubset U = U.toLeft := rfl

@[simp, grind =] theorem mem_topSubset {m n : ℕ} {U : Finset (Fin m ⊕ Fin n)} {i : Fin m} :
    i ∈ topSubset U ↔ Sum.inl i ∈ U := Finset.mem_toLeft

/-- Bottom index subset `{j : Fin n | .inr j ∈ U}` extracted from `U : Finset (Fin m ⊕ Fin n)`. -/
def botSubset {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) : Finset (Fin n) := U.toRight

theorem botSubset_def {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) : botSubset U = U.toRight := rfl

@[simp, grind =] theorem mem_botSubset {m n : ℕ} {U : Finset (Fin m ⊕ Fin n)} {j : Fin n} :
    j ∈ botSubset U ↔ Sum.inr j ∈ U := Finset.mem_toRight

/-- Non-sink vertex subset `A ⊔ B : Finset (Fin m ⊕ Fin n)` formed from `A` and `B`. -/
def bipartiteSubset {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Finset (Fin m ⊕ Fin n) := A.disjSum B

theorem bipartiteSubset_def {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    bipartiteSubset A B = A.disjSum B := rfl

@[simp, grind =]
theorem inl_mem_bipartiteSubset {m n : ℕ} {A : Finset (Fin m)} {B : Finset (Fin n)} {i : Fin m} :
    Sum.inl i ∈ bipartiteSubset A B ↔ i ∈ A := Finset.inl_mem_disjSum

@[simp, grind =]
theorem inr_mem_bipartiteSubset {m n : ℕ} {A : Finset (Fin m)} {B : Finset (Fin n)} {j : Fin n} :
    Sum.inr j ∈ bipartiteSubset A B ↔ j ∈ B := Finset.inr_mem_disjSum

@[simp, grind =] theorem topSubset_bipartiteSubset {m n : ℕ} (A : Finset (Fin m))
    (B : Finset (Fin n)) : topSubset (bipartiteSubset A B) = A := Finset.toLeft_disjSum

@[simp, grind =] theorem botSubset_bipartiteSubset {m n : ℕ} (A : Finset (Fin m))
    (B : Finset (Fin n)) : botSubset (bipartiteSubset A B) = B := Finset.toRight_disjSum

@[simp, grind =] theorem bipartiteSubset_topSubset_botSubset {m n : ℕ}
    (U : Finset (Fin m ⊕ Fin n)) : bipartiteSubset (topSubset U) (botSubset U) = U :=
  Finset.toLeft_disjSum_toRight

@[simp, grind =] theorem card_bipartiteSubset {m n : ℕ} (A : Finset (Fin m))
    (B : Finset (Fin n)) : (bipartiteSubset A B).card = A.card + B.card := Finset.card_disjSum A B

/-- Every non-sink subset `U` decomposes in size as `(topSubset U).card + (botSubset U).card`. -/
theorem card_topSubset_add_card_botSubset {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) :
    (topSubset U).card + (botSubset U).card = U.card := Finset.card_toLeft_add_card_toRight

@[simp, grind =] theorem topSubset_empty (m n : ℕ) :
    topSubset (∅ : Finset (Fin m ⊕ Fin n)) = ∅ := by
  ext
  simp

@[simp, grind =] theorem botSubset_empty (m n : ℕ) :
    botSubset (∅ : Finset (Fin m ⊕ Fin n)) = ∅ := by
  ext
  simp

@[simp, grind =] theorem bipartiteSubset_empty (m n : ℕ) :
    bipartiteSubset (∅ : Finset (Fin m)) (∅ : Finset (Fin n)) = ∅ := by
  ext x
  cases x <;> simp

/-- Inside a non-sink subset `U`, any top vertex `.inl i` has `(botSubset U).card` neighbours. -/
@[simp] theorem card_filter_adj_inl {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) (i : Fin m) :
    (U.filter fun w ↦ (completeBipartiteSinkGraph m n).Adj (some (.inl i)) (some w)).card =
      (botSubset U).card := by
  have hmap : (U.filter fun w ↦ (completeBipartiteSinkGraph m n).Adj (some (.inl i)) (some w)) =
      (botSubset U).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w
    cases w <;> simp
  rw [hmap, Finset.card_map]

/-- Inside a non-sink subset `U`, any bottom vertex `.inr j` has `(topSubset U).card` neighbours. -/
@[simp] theorem card_filter_adj_inr {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) (j : Fin n) :
    (U.filter fun w ↦ (completeBipartiteSinkGraph m n).Adj (some (.inr j)) (some w)).card =
      (topSubset U).card := by
  have hmap : (U.filter fun w ↦ (completeBipartiteSinkGraph m n).Adj (some (.inr j)) (some w)) =
      (topSubset U).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w
    cases w <;> simp
  rw [hmap, Finset.card_map]

/-- The number of ordered adjacent non-sink vertex pairs `(u, w) ∈ U ×ˢ U` in
`completeBipartiteSinkGraph m n` equals `2 * (topSubset U).card * (botSubset U).card`. -/
theorem card_filter_product_adj {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) :
    ((U ×ˢ U).filter fun p ↦
      (completeBipartiteSinkGraph m n).Adj (some p.1) (some p.2)).card =
      2 * (topSubset U).card * (botSubset U).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  have hrow : ∀ u ∈ U,
      (∑ w ∈ U, if (completeBipartiteSinkGraph m n).Adj (some u) (some w) then 1 else 0) =
        (U.filter fun w ↦ (completeBipartiteSinkGraph m n).Adj (some u) (some w)).card :=
    fun _ _ ↦ (Finset.card_filter _ _).symm
  rw [Finset.sum_congr rfl hrow]
  have hU : U = (topSubset U).disjSum (botSubset U) := (bipartiteSubset_topSubset_botSubset U).symm
  rw [Finset.sum_congr hU (fun _ _ ↦ rfl), Finset.sum_disjSum]
  simp only [card_filter_adj_inl, card_filter_adj_inr, Finset.sum_const, smul_eq_mul]
  ring

/-- Induced edge-count formula for the pulled-back non-sink subgraph
`((completeBipartiteSinkGraph m n).comap Option.some).induce (U : Set (Fin m ⊕ Fin n))`. -/
theorem card_edgeFinset_comap_induce {m n : ℕ} (U : Finset (Fin m ⊕ Fin n)) :
    (((completeBipartiteSinkGraph m n).comap Option.some).induce
      (U : Set (Fin m ⊕ Fin n))).edgeFinset.card =
      (topSubset U).card * (botSubset U).card := by
  let H := ((completeBipartiteSinkGraph m n).comap Option.some).induce (U : Set (Fin m ⊕ Fin n))
  have hdart : Fintype.card H.Dart = 2 * H.edgeFinset.card := H.dart_card_eq_twice_card_edges
  let P := (U ×ˢ U).filter fun p ↦ (completeBipartiteSinkGraph m n).Adj (some p.1) (some p.2)
  let e : H.Dart ≃ {p // p ∈ P} :=
    { toFun := fun d ↦ ⟨(d.fst.1, d.snd.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨d.fst.2, d.snd.2⟩, d.adj⟩⟩
      invFun := fun p ↦
        ⟨(⟨p.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1⟩,
          ⟨p.1.2, (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2⟩),
          (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card H.Dart = P.card := by rw [Fintype.card_congr e, Fintype.card_coe]
  have hP : P.card = 2 * (topSubset U).card * (botSubset U).card := card_filter_product_adj U
  rw [hcard, hP, mul_assoc] at hdart
  exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two hdart.symm

/-- The induced subgraph of `completeBipartiteSinkGraph m n` on the non-sink vertex image
`Option.some '' (U : Set (Fin m ⊕ Fin n))` has `(topSubset U).card * (botSubset U).card` edges. -/
theorem card_edgeFinset_induce_some {m n : ℕ} (U : Finset (Fin m ⊕ Fin n))
    [Fintype ((completeBipartiteSinkGraph m n).induce
      (Option.some '' (U : Set (Fin m ⊕ Fin n)))).edgeSet] :
    ((completeBipartiteSinkGraph m n).induce
      (Option.some '' (U : Set (Fin m ⊕ Fin n)))).edgeFinset.card =
      (topSubset U).card * (botSubset U).card := by
  let φ :
      (((completeBipartiteSinkGraph m n).comap Option.some).induce (U : Set (Fin m ⊕ Fin n))) ≃g
        (completeBipartiteSinkGraph m n).induce (Option.some '' (U : Set (Fin m ⊕ Fin n))) :=
    { toFun := fun u ↦ ⟨some u.1, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext (Option.some_injective _
        (Exists.choose_spec (p := fun a ↦ a ∈ (U : Set _) ∧ some a = some u.1) _).2)
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec.2, map_rel_iff' := Iff.rfl }
  rw [← φ.card_edgeFinset_eq, card_edgeFinset_comap_induce]

end Graph

/-! ### 2. Configurations `Config_{m, n}` and stable configurations `Stable_{m, n}` -/

section Config

/-- A sandpile configuration $c = (c^t; c^b) \in \mathrm{Config}_{m, n}$ on $K_{m, n}^0$. -/
@[ext] structure BipartiteConfig (m n : ℕ) : Type where
  /-- Grain counts $(c^t_1, \dots, c^t_m)$ on the non-sink top vertices. -/
  top : Fin m → ℕ
  /-- Grain counts $(c^b_1, \dots, c^b_n)$ on the bottom vertices. -/
  bot : Fin n → ℕ
  deriving DecidableEq

/-- View a `BipartiteConfig m n` as a function `Fin m ⊕ Fin n → ℕ` on non-sink vertices. -/
def BipartiteConfig.toVertexFun {m n : ℕ} (c : BipartiteConfig m n) : Fin m ⊕ Fin n → ℕ :=
  Sum.elim c.top c.bot

theorem BipartiteConfig.toVertexFun_def {m n : ℕ} (c : BipartiteConfig m n) :
    c.toVertexFun = Sum.elim c.top c.bot := rfl

@[simp, grind =] theorem BipartiteConfig.toVertexFun_inl {m n : ℕ} (c : BipartiteConfig m n)
    (i : Fin m) : c.toVertexFun (.inl i) = c.top i := rfl

@[simp, grind =] theorem BipartiteConfig.toVertexFun_inr {m n : ℕ} (c : BipartiteConfig m n)
    (j : Fin n) : c.toVertexFun (.inr j) = c.bot j := rfl

/-- Reconstruct a `BipartiteConfig m n` from a grain-count function `Fin m ⊕ Fin n → ℕ`. -/
def BipartiteConfig.ofVertexFun {m n : ℕ} (f : Fin m ⊕ Fin n → ℕ) : BipartiteConfig m n :=
  ⟨fun i ↦ f (.inl i), fun j ↦ f (.inr j)⟩

theorem BipartiteConfig.ofVertexFun_def {m n : ℕ} (f : Fin m ⊕ Fin n → ℕ) :
    BipartiteConfig.ofVertexFun f = ⟨fun i ↦ f (.inl i), fun j ↦ f (.inr j)⟩ := rfl

@[simp, grind =] theorem BipartiteConfig.ofVertexFun_top {m n : ℕ} (f : Fin m ⊕ Fin n → ℕ)
    (i : Fin m) : (BipartiteConfig.ofVertexFun f).top i = f (.inl i) := rfl

@[simp, grind =] theorem BipartiteConfig.ofVertexFun_bot {m n : ℕ} (f : Fin m ⊕ Fin n → ℕ)
    (j : Fin n) : (BipartiteConfig.ofVertexFun f).bot j = f (.inr j) := rfl

@[simp, grind =] theorem BipartiteConfig.ofVertexFun_toVertexFun {m n : ℕ}
    (c : BipartiteConfig m n) : BipartiteConfig.ofVertexFun c.toVertexFun = c := rfl

@[simp, grind =] theorem BipartiteConfig.toVertexFun_ofVertexFun {m n : ℕ}
    (f : Fin m ⊕ Fin n → ℕ) : (BipartiteConfig.ofVertexFun f).toVertexFun = f := by
  funext u
  cases u <;> rfl

/-- Bundled equivalence between `BipartiteConfig m n` and `Fin m ⊕ Fin n → ℕ`. -/
def bipartiteConfigEquivFun (m n : ℕ) : BipartiteConfig m n ≃ (Fin m ⊕ Fin n → ℕ) where
  toFun := BipartiteConfig.toVertexFun
  invFun := BipartiteConfig.ofVertexFun
  left_inv := BipartiteConfig.ofVertexFun_toVertexFun
  right_inv := BipartiteConfig.toVertexFun_ofVertexFun

@[simp, grind =] theorem bipartiteConfigEquivFun_apply {m n : ℕ} (c : BipartiteConfig m n) :
    bipartiteConfigEquivFun m n c = c.toVertexFun := rfl

@[simp, grind =] theorem bipartiteConfigEquivFun_symm_apply {m n : ℕ} (f : Fin m ⊕ Fin n → ℕ) :
    (bipartiteConfigEquivFun m n).symm f = BipartiteConfig.ofVertexFun f := rfl

/-- Splitting a grain sum over any non-sink subset `U` into top and bottom sums. -/
theorem BipartiteConfig.sum_subset_toVertexFun {m n : ℕ} (c : BipartiteConfig m n)
    (U : Finset (Fin m ⊕ Fin n)) :
    ∑ u ∈ U, c.toVertexFun u =
      (∑ i ∈ topSubset U, c.top i) + (∑ j ∈ botSubset U, c.bot j) := by
  conv_lhs => rw [← bipartiteSubset_topSubset_botSubset U, bipartiteSubset_def, Finset.sum_disjSum]
  rfl

/-- Splitting a grain sum over `bipartiteSubset A B` into top and bottom sums. -/
@[simp, grind =] theorem BipartiteConfig.sum_bipartiteSubset_toVertexFun {m n : ℕ}
    (c : BipartiteConfig m n) (A : Finset (Fin m)) (B : Finset (Fin n)) :
    ∑ u ∈ bipartiteSubset A B, c.toVertexFun u = (∑ i ∈ A, c.top i) + (∑ j ∈ B, c.bot j) := by
  rw [bipartiteSubset_def, Finset.sum_disjSum]
  rfl

/-- Zero configuration on $K_{m, n}^0$ with `0` grains at every top and bottom vertex. -/
instance instZeroBipartiteConfig (m n : ℕ) : Zero (BipartiteConfig m n) := ⟨⟨0, 0⟩⟩

/-- Pointwise addition of configurations on $K_{m, n}^0$. -/
instance instAddBipartiteConfig (m n : ℕ) : Add (BipartiteConfig m n) :=
  ⟨fun c₁ c₂ ↦ ⟨c₁.top + c₂.top, c₁.bot + c₂.bot⟩⟩

/-- Pointwise scalar multiplication of configurations on $K_{m, n}^0$ by `ℕ`. -/
instance instSMulNatBipartiteConfig (m n : ℕ) : SMul ℕ (BipartiteConfig m n) :=
  ⟨fun k c ↦ ⟨k • c.top, k • c.bot⟩⟩

/-- Pointwise commutative additive monoid structure on `BipartiteConfig m n`. -/
instance instAddCommMonoidBipartiteConfig (m n : ℕ) : AddCommMonoid (BipartiteConfig m n) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul k c := k • c
  nsmul_zero c := by ext <;> exact zero_nsmul _
  nsmul_succ k c := by ext <;> exact succ_nsmul _ _
  add_comm a b := by ext <;> exact add_comm _ _

/-- Pointwise dominance order `c₁ ≤ c₂` on `BipartiteConfig m n`. -/
instance instLEBipartiteConfig (m n : ℕ) : LE (BipartiteConfig m n) :=
  ⟨fun c₁ c₂ ↦ c₁.top ≤ c₂.top ∧ c₁.bot ≤ c₂.bot⟩

/-- Pointwise partial order on `BipartiteConfig m n`. -/
instance instPartialOrderBipartiteConfig (m n : ℕ) : PartialOrder (BipartiteConfig m n) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := BipartiteConfig.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

@[simp, grind =] theorem BipartiteConfig.zero_top (m n : ℕ) :
    (0 : BipartiteConfig m n).top = 0 := rfl

@[simp, grind =] theorem BipartiteConfig.zero_bot (m n : ℕ) :
    (0 : BipartiteConfig m n).bot = 0 := rfl

@[simp, grind =] theorem BipartiteConfig.add_top {m n : ℕ} (c₁ c₂ : BipartiteConfig m n) :
    (c₁ + c₂).top = c₁.top + c₂.top := rfl

@[simp, grind =] theorem BipartiteConfig.add_bot {m n : ℕ} (c₁ c₂ : BipartiteConfig m n) :
    (c₁ + c₂).bot = c₁.bot + c₂.bot := rfl

@[simp, grind =] theorem BipartiteConfig.nsmul_top {m n : ℕ} (k : ℕ) (c : BipartiteConfig m n) :
    (k • c).top = k • c.top := rfl

@[simp, grind =] theorem BipartiteConfig.nsmul_bot {m n : ℕ} (k : ℕ) (c : BipartiteConfig m n) :
    (k • c).bot = k • c.bot := rfl

theorem BipartiteConfig.le_def {m n : ℕ} {c₁ c₂ : BipartiteConfig m n} :
    c₁ ≤ c₂ ↔ c₁.top ≤ c₂.top ∧ c₁.bot ≤ c₂.bot := Iff.rfl

@[grind =] theorem BipartiteConfig.le_iff {m n : ℕ} {c₁ c₂ : BipartiteConfig m n} :
    c₁ ≤ c₂ ↔ (∀ i : Fin m, c₁.top i ≤ c₂.top i) ∧ (∀ j : Fin n, c₁.bot j ≤ c₂.bot j) := Iff.rfl

@[simp, grind =] theorem BipartiteConfig.toVertexFun_zero (m n : ℕ) :
    (0 : BipartiteConfig m n).toVertexFun = 0 := by
  funext u
  cases u <;> rfl

@[simp, grind =] theorem BipartiteConfig.toVertexFun_add {m n : ℕ} (c₁ c₂ : BipartiteConfig m n) :
    (c₁ + c₂).toVertexFun = c₁.toVertexFun + c₂.toVertexFun := by
  funext u
  cases u <;> rfl

@[simp, grind =] theorem BipartiteConfig.toVertexFun_nsmul {m n : ℕ} (k : ℕ)
    (c : BipartiteConfig m n) : (k • c).toVertexFun = k • c.toVertexFun := by
  funext u
  cases u <;> rfl

@[simp, grind =] theorem BipartiteConfig.toVertexFun_le_iff {m n : ℕ}
    {c₁ c₂ : BipartiteConfig m n} : c₁.toVertexFun ≤ c₂.toVertexFun ↔ c₁ ≤ c₂ := by
  rw [BipartiteConfig.le_iff]
  exact Sum.forall

/-- Stability predicate $c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$: every top vertex satisfies
$c^t_i < n$ and every bottom vertex satisfies $c^b_j < m + 1$. -/
def IsBipartiteStable {m n : ℕ} (c : BipartiteConfig m n) : Prop :=
  (∀ i : Fin m, c.top i < n) ∧ (∀ j : Fin n, c.bot j < m + 1)

theorem isBipartiteStable_def {m n : ℕ} (c : BipartiteConfig m n) :
    IsBipartiteStable c = ((∀ i : Fin m, c.top i < n) ∧ (∀ j : Fin n, c.bot j < m + 1)) := rfl

@[grind =] theorem isBipartiteStable_iff {m n : ℕ} {c : BipartiteConfig m n} :
    IsBipartiteStable c ↔ (∀ i : Fin m, c.top i < n) ∧ (∀ j : Fin n, c.bot j < m + 1) := Iff.rfl

/-- Computable decidability of `IsBipartiteStable`. -/
instance instDecidablePredIsBipartiteStable (m n : ℕ) :
    DecidablePred (IsBipartiteStable (m := m) (n := n)) :=
  fun c ↦ decidable_of_iff ((∀ i : Fin m, c.top i < n) ∧ (∀ j : Fin n, c.bot j < m + 1))
    isBipartiteStable_iff.symm

/-- `IsBipartiteStable c` agrees with `IsSandpileStable c.toVertexFun` on $K_{m, n}^0$. -/
@[grind =] theorem isBipartiteStable_iff_isSandpileStable {m n : ℕ} {c : BipartiteConfig m n} :
    IsBipartiteStable c ↔ (completeBipartiteSinkGraph m n).IsSandpileStable c.toVertexFun := by
  rw [isBipartiteStable_iff, SimpleGraph.isSandpileStable_iff, Sum.forall]
  simp

/-- The finite type $\mathrm{Stable}_{m, n}$ of stable sandpile configurations on $K_{m, n}^0$. -/
def StableBipartiteConfig (m n : ℕ) : Type :=
  {c : BipartiteConfig m n // IsBipartiteStable c}
  deriving DecidableEq

@[ext] theorem StableBipartiteConfig.ext {m n : ℕ} {c₁ c₂ : StableBipartiteConfig m n}
    (h : c₁.1 = c₂.1) : c₁ = c₂ := Subtype.ext h

/-- Top-part degree bound `c.1.top i < n` for `c : StableBipartiteConfig m n`. -/
theorem StableBipartiteConfig.top_lt {m n : ℕ} (c : StableBipartiteConfig m n) (i : Fin m) :
    c.1.top i < n := c.2.1 i

/-- Bottom-part degree bound `c.1.bot j < m + 1` for `c : StableBipartiteConfig m n`. -/
theorem StableBipartiteConfig.bot_lt {m n : ℕ} (c : StableBipartiteConfig m n) (j : Fin n) :
    c.1.bot j < m + 1 := c.2.2 j

/-- Equivalence between `StableBipartiteConfig m n` and
`(Fin m → Fin n) × (Fin n → Fin (m + 1))`. -/
def stableBipartiteConfigEquivProd (m n : ℕ) :
    StableBipartiteConfig m n ≃ (Fin m → Fin n) × (Fin n → Fin (m + 1)) where
  toFun c := (fun i ↦ ⟨c.1.top i, c.2.1 i⟩, fun j ↦ ⟨c.1.bot j, c.2.2 j⟩)
  invFun p := ⟨⟨fun i ↦ (p.1 i).1, fun j ↦ (p.2 j).1⟩, ⟨fun i ↦ (p.1 i).2, fun j ↦ (p.2 j).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `StableBipartiteConfig m n`. -/
instance instFintypeStableBipartiteConfig (m n : ℕ) : Fintype (StableBipartiteConfig m n) :=
  Fintype.ofEquiv ((Fin m → Fin n) × (Fin n → Fin (m + 1)))
    (stableBipartiteConfigEquivProd m n).symm

/-- The cardinality of $\mathrm{Stable}_{m, n}$ is $n^m (m + 1)^n$. -/
@[simp] theorem card_stableBipartiteConfig (m n : ℕ) :
    Fintype.card (StableBipartiteConfig m n) = n ^ m * (m + 1) ^ n := by
  rw [Fintype.card_congr (stableBipartiteConfigEquivProd m n), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- Bundled equivalence between `StableBipartiteConfig m n` and
`(completeBipartiteSinkGraph m n).StableSandpile`. -/
def stableBipartiteEquiv (m n : ℕ) :
    StableBipartiteConfig m n ≃ (completeBipartiteSinkGraph m n).StableSandpile where
  toFun c := ⟨c.1.toVertexFun, isBipartiteStable_iff_isSandpileStable.mp c.2⟩
  invFun s := ⟨BipartiteConfig.ofVertexFun s.1,
    isBipartiteStable_iff_isSandpileStable.mpr (by simpa using s.2)⟩
  left_inv c := Subtype.ext (BipartiteConfig.ofVertexFun_toVertexFun c.1)
  right_inv s := Subtype.ext (BipartiteConfig.toVertexFun_ofVertexFun s.1)

@[simp, grind =] theorem stableBipartiteEquiv_apply_coe {m n : ℕ} (c : StableBipartiteConfig m n) :
    ((stableBipartiteEquiv m n c : (completeBipartiteSinkGraph m n).StableSandpile) :
      Fin m ⊕ Fin n → ℕ) = c.1.toVertexFun := rfl

@[simp, grind =] theorem stableBipartiteEquiv_symm_apply_val {m n : ℕ}
    (s : (completeBipartiteSinkGraph m n).StableSandpile) :
    ((stableBipartiteEquiv m n).symm s).1 = BipartiteConfig.ofVertexFun s.1 := rfl

/-- Maximal stable configuration $c^{\max} = (n - 1, \dots, n - 1; m, \dots, m)$ on $K_{m, n}^0$. -/
def maxStableBipartiteConfig (m n : ℕ) [NeZero n] : StableBipartiteConfig m n :=
  ⟨⟨fun _ ↦ n - 1, fun _ ↦ m⟩,
    ⟨fun _ ↦ Nat.sub_lt (NeZero.pos n) Nat.one_pos, fun _ ↦ Nat.lt_succ_self m⟩⟩

theorem maxStableBipartiteConfig_def (m n : ℕ) [NeZero n] :
    (maxStableBipartiteConfig m n).1 = ⟨fun _ ↦ n - 1, fun _ ↦ m⟩ := rfl

@[simp, grind =] theorem maxStableBipartiteConfig_top (m n : ℕ) [NeZero n] (i : Fin m) :
    (maxStableBipartiteConfig m n).1.top i = n - 1 := rfl

@[simp, grind =] theorem maxStableBipartiteConfig_bot (m n : ℕ) [NeZero n] (j : Fin n) :
    (maxStableBipartiteConfig m n).1.bot j = m := rfl

/-- Under `stableBipartiteEquiv`, `maxStableBipartiteConfig m n` matches `maxStableSandpile`. -/
@[simp, grind =] theorem stableBipartiteEquiv_maxStableBipartiteConfig (m n : ℕ) [NeZero n] :
    stableBipartiteEquiv m n (maxStableBipartiteConfig m n) =
      (completeBipartiteSinkGraph m n).maxStableSandpile
        (connected_completeBipartiteSinkGraph m n) := by
  ext u
  cases u <;> simp

/-- Every stable configuration on $K_{m, n}^0$ is pointwise bounded above by $c^{\max}$. -/
theorem le_maxStableBipartiteConfig (m n : ℕ) [NeZero n] (c : StableBipartiteConfig m n) :
    c.1 ≤ (maxStableBipartiteConfig m n).1 :=
  ⟨fun i ↦ by
      have := c.2.1 i
      simp only [maxStableBipartiteConfig_top]
      omega,
    fun j ↦ by
      have := c.2.2 j
      simp only [maxStableBipartiteConfig_bot]
      omega⟩

/-- Deterministic toppling of a top vertex `.inl i` in $K_{m, n}^0$. -/
theorem detToppleAt_toVertexFun_inl {m n : ℕ} (c : BipartiteConfig m n) (i : Fin m) :
    (completeBipartiteSinkGraph m n).detToppleAt c.toVertexFun (.inl i) =
      (BipartiteConfig.mk (Function.update c.top i (c.top i - n))
        (fun j ↦ c.bot j + 1)).toVertexFun := by
  funext u
  cases u with
  | inl i' =>
    by_cases h : i' = i
    · subst h
      simp [SimpleGraph.detToppleAt_self]
    · rw [SimpleGraph.detToppleAt_of_ne _ _ (fun heq ↦ h (Sum.inl_injective heq))]
      simp [Function.update_of_ne h]
  | inr j =>
    rw [SimpleGraph.detToppleAt_of_ne _ _ Sum.inr_ne_inl]
    simp

/-- Deterministic toppling of a bottom vertex `.inr j` in $K_{m, n}^0$. -/
theorem detToppleAt_toVertexFun_inr {m n : ℕ} (c : BipartiteConfig m n) (j : Fin n) :
    (completeBipartiteSinkGraph m n).detToppleAt c.toVertexFun (.inr j) =
      (BipartiteConfig.mk (fun i ↦ c.top i + 1)
        (Function.update c.bot j (c.bot j - (m + 1)))).toVertexFun := by
  funext u
  cases u with
  | inl i =>
    rw [SimpleGraph.detToppleAt_of_ne _ _ Sum.inl_ne_inr]
    simp
  | inr j' =>
    by_cases h : j' = j
    · subst h
      simp [SimpleGraph.detToppleAt_self]
    · rw [SimpleGraph.detToppleAt_of_ne _ _ (fun heq ↦ h (Sum.inr_injective heq))]
      simp [Function.update_of_ne h]

end Config

/-! ### 3. Non-decreasing rearrangement `inc`, sorted configurations, and `thresholdCount` -/

section Rearrangement

/-- Non-decreasing rearrangement $\mathrm{inc}(a) = a \circ \mathrm{sort}(a)$ of `a : Fin k → ℕ`. -/
def inc {k : ℕ} (a : Fin k → ℕ) : Fin k → ℕ := a ∘ Tuple.sort a

theorem inc_def {k : ℕ} (a : Fin k → ℕ) : inc a = a ∘ Tuple.sort a := rfl

theorem inc_apply {k : ℕ} (a : Fin k → ℕ) (i : Fin k) : inc a i = a (Tuple.sort a i) := rfl

/-- The rearrangement `inc a` is weakly increasing (`Monotone`). -/
theorem monotone_inc {k : ℕ} (a : Fin k → ℕ) : Monotone (inc a) := Tuple.monotone_sort a

/-- Permuting the coordinates of `a` by `σ : Equiv.Perm (Fin k)` leaves `inc` invariant. -/
@[simp, grind =] theorem inc_comp_perm {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    inc (a ∘ σ) = inc a := Tuple.comp_perm_comp_sort_eq_comp_sort

/-- If `a` is already monotone, `inc a = a`. -/
theorem inc_eq_self_of_monotone {k : ℕ} {a : Fin k → ℕ} (ha : Monotone a) : inc a = a := by
  rw [inc_def, Tuple.sort_eq_refl_iff_monotone.mpr ha]
  rfl

/-- `inc a = a` holds if and only if `a` is monotone. -/
theorem inc_eq_self_iff_monotone {k : ℕ} {a : Fin k → ℕ} : inc a = a ↔ Monotone a :=
  ⟨fun h ↦ h ▸ monotone_inc a, inc_eq_self_of_monotone⟩

@[simp, grind =] theorem inc_inc {k : ℕ} (a : Fin k → ℕ) : inc (inc a) = inc a :=
  inc_eq_self_of_monotone (monotone_inc a)

/-- Non-decreasing rearrangement preserves the total sum of coordinates. -/
@[simp, grind =] theorem sum_inc {k : ℕ} (a : Fin k → ℕ) :
    ∑ i : Fin k, inc a i = ∑ i : Fin k, a i :=
  Fintype.sum_equiv (Tuple.sort a) (inc a) a (fun _ ↦ rfl)

/-- Non-decreasing rearrangement preserves coordinate filter cardinalities. -/
theorem card_filter_inc {k : ℕ} (a : Fin k → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin k ↦ P (inc a i)).card =
      (Finset.univ.filter fun i : Fin k ↦ P (a i)).card := by
  refine Finset.card_bij (fun i _ ↦ Tuple.sort a i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ (Tuple.sort a).injective h)
    (fun j hj ↦ ⟨(Tuple.sort a).symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (Tuple.sort a).apply_symm_apply j⟩)
  simpa only [inc_apply, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hj).2

/-- Universal quantification over `inc a` is equivalent to universal quantification over `a`. -/
@[simp] theorem forall_inc_iff {k : ℕ} {a : Fin k → ℕ} {P : ℕ → Prop} :
    (∀ i : Fin k, P (inc a i)) ↔ ∀ i : Fin k, P (a i) :=
  ⟨fun h j ↦ by simpa only [inc_apply, Equiv.apply_symm_apply] using h ((Tuple.sort a).symm j),
    fun h i ↦ h (Tuple.sort a i)⟩

private theorem val_le_orderEmb {m k : ℕ} (f : Fin m ↪o Fin k) (x : Fin m) :
    x.1 ≤ (f x).1 := by
  suffices ∀ v (hv : v < m), v ≤ (f ⟨v, hv⟩).1 from this x.1 x.2
  intro v
  induction v with
  | zero => exact fun _ ↦ Nat.zero_le _
  | succ v ih =>
    intro hv
    have ih' := ih (Nat.lt_of_succ_lt hv)
    have hlt : (f ⟨v, Nat.lt_of_succ_lt hv⟩).1 < (f ⟨v + 1, hv⟩).1 :=
      f.strictMono (show (⟨v, Nat.lt_of_succ_lt hv⟩ : Fin m) < ⟨v + 1, hv⟩ from Nat.lt_succ_self v)
    omega

/-- The prefix sum of the `|S|` smallest entries of `a` is at most `∑ i ∈ S, a i`. -/
theorem sum_prefix_inc_le_sum {k : ℕ} (a : Fin k → ℕ) (S : Finset (Fin k)) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < S.card), inc a r) ≤ ∑ i ∈ S, a i := by
  let T : Finset (Fin k) := S.map (Tuple.sort a).symm.toEmbedding
  have hT_card : T.card = S.card := Finset.card_map _
  have hT_sum : ∑ r ∈ T, inc a r = ∑ i ∈ S, a i := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [inc_apply]
  rw [← hT_card, ← hT_sum]
  have hT_le_k : T.card ≤ k := by simpa only [Fintype.card_fin] using T.card_le_univ
  let prefEmb : Fin T.card ↪ Fin k :=
    ⟨fun x ↦ ⟨x.1, x.2.trans_le hT_le_k⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hpref_map : Finset.univ.map prefEmb = Finset.univ.filter (fun r : Fin k ↦ r.1 < T.card) := by
    ext r
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, prefEmb]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
  let ordEmb : Fin T.card ↪o Fin k := T.orderEmbOfFin rfl
  have hord_sum : ∑ r ∈ T, inc a r = ∑ x : Fin T.card, inc a (ordEmb x) := by
    have hord_map : Finset.univ.map ordEmb.toEmbedding = T := by
      ext r
      simp [ordEmb]
    conv_lhs => rw [← hord_map]
    rw [Finset.sum_map]
    rfl
  rw [← hpref_map, Finset.sum_map, hord_sum]
  exact Finset.sum_le_sum fun x _ ↦ monotone_inc a (Fin.mk_le_of_le_val (val_le_orderEmb ordEmb x))

/-- A configuration $c = (c^t; c^b)$ is **sorted** if both $c^t$ and $c^b$ are weakly increasing. -/
def IsSorted {m n : ℕ} (c : BipartiteConfig m n) : Prop := Monotone c.top ∧ Monotone c.bot

theorem isSorted_def {m n : ℕ} (c : BipartiteConfig m n) :
    IsSorted c = (Monotone c.top ∧ Monotone c.bot) := rfl

@[grind =] theorem isSorted_iff {m n : ℕ} {c : BipartiteConfig m n} :
    IsSorted c ↔ Monotone c.top ∧ Monotone c.bot := Iff.rfl

/-- Componentwise non-decreasing rearrangement `(inc c.top, inc c.bot)` of `c`. -/
def BipartiteConfig.sort {m n : ℕ} (c : BipartiteConfig m n) : BipartiteConfig m n :=
  ⟨inc c.top, inc c.bot⟩

theorem BipartiteConfig.sort_def {m n : ℕ} (c : BipartiteConfig m n) :
    c.sort = ⟨inc c.top, inc c.bot⟩ := rfl

@[simp, grind =] theorem BipartiteConfig.sort_top {m n : ℕ} (c : BipartiteConfig m n) :
    c.sort.top = inc c.top := rfl

@[simp, grind =] theorem BipartiteConfig.sort_bot {m n : ℕ} (c : BipartiteConfig m n) :
    c.sort.bot = inc c.bot := rfl

/-- For every configuration `c`, `c.sort` is sorted. -/
theorem isSorted_sort {m n : ℕ} (c : BipartiteConfig m n) : IsSorted c.sort :=
  ⟨monotone_inc c.top, monotone_inc c.bot⟩

/-- Sorting an already-sorted configuration leaves it unchanged. -/
theorem BipartiteConfig.sort_eq_self_of_isSorted {m n : ℕ} {c : BipartiteConfig m n}
    (hc : IsSorted c) : c.sort = c :=
  BipartiteConfig.ext (inc_eq_self_of_monotone hc.1) (inc_eq_self_of_monotone hc.2)

@[simp, grind =] theorem BipartiteConfig.sort_sort {m n : ℕ} (c : BipartiteConfig m n) :
    c.sort.sort = c.sort := BipartiteConfig.sort_eq_self_of_isSorted (isSorted_sort c)

/-- Componentwise sorting preserves bipartite sandpile stability. -/
@[simp, grind =] theorem isBipartiteStable_sort_iff {m n : ℕ} {c : BipartiteConfig m n} :
    IsBipartiteStable c.sort ↔ IsBipartiteStable c :=
  and_congr (forall_inc_iff (P := (· < n))) (forall_inc_iff (P := (· < m + 1)))

/-! ### Threshold count vector $k_j$ and top-sum identities -/

/-- Threshold count $k_{j+1} = |\{i \in [m] : c^t_i < j + 1\}|$ (0-indexed by `j : Fin n`). -/
def thresholdCount {m : ℕ} (ct : Fin m → ℕ) (n : ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ ct i < j.1 + 1).card

theorem thresholdCount_def {m : ℕ} (ct : Fin m → ℕ) (n : ℕ) :
    thresholdCount ct n = fun j : Fin n ↦
      (Finset.univ.filter fun i : Fin m ↦ ct i < j.1 + 1).card := rfl

theorem thresholdCount_apply {m : ℕ} (ct : Fin m → ℕ) (n : ℕ) (j : Fin n) :
    thresholdCount ct n j = (Finset.univ.filter fun i : Fin m ↦ ct i < j.1 + 1).card := rfl

/-- The threshold count function `j ↦ thresholdCount ct n j` is weakly increasing (`Monotone`). -/
theorem monotone_thresholdCount {m : ℕ} (ct : Fin m → ℕ) (n : ℕ) :
    Monotone (thresholdCount ct n) := fun j₁ j₂ hj ↦
  Finset.card_le_card fun i hi ↦ by
    have hj_val : j₁.1 ≤ j₂.1 := hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

/-- Every threshold count `thresholdCount ct n j` is bounded above by `m`. -/
theorem thresholdCount_le {m : ℕ} (ct : Fin m → ℕ) (n : ℕ) (j : Fin n) :
    thresholdCount ct n j ≤ m := by
  simpa only [thresholdCount_apply, Fintype.card_fin] using
    (Finset.univ.filter fun i : Fin m ↦ ct i < j.1 + 1).card_le_univ

/-- Non-decreasing rearrangement of `ct` leaves `thresholdCount` unchanged. -/
@[simp, grind =] theorem thresholdCount_inc {m : ℕ} (ct : Fin m → ℕ) (n : ℕ) :
    thresholdCount (inc ct) n = thresholdCount ct n :=
  funext fun j ↦ card_filter_inc ct (fun v ↦ v < j.1 + 1)

/-- When `n ≥ 1` and `∀ i, ct i < n`, the final threshold count $k_n$ (at `n - 1`) equals `m`. -/
theorem thresholdCount_last_of_lt {m n : ℕ} [NeZero n] {ct : Fin m → ℕ}
    (h : ∀ i : Fin m, ct i < n) :
    thresholdCount ct n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = m := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ ct i < n - 1 + 1) = Finset.univ := by
    ext i
    simp [hn, h i]
  rw [thresholdCount_apply]
  dsimp only
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- **Sorted cutoff characterization**: if `Monotone ct`, then
`ct i < j.1 + 1 ↔ i.1 < thresholdCount ct n j`. -/
theorem apply_lt_succ_iff_lt_thresholdCount {m n : ℕ} {ct : Fin m → ℕ} (hct : Monotone ct)
    (i : Fin m) (j : Fin n) : ct i < j.1 + 1 ↔ i.1 < thresholdCount ct n j :=
  (Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := i) (a := j.1 + 1) hct).symm

/-- Non-strict form of `apply_lt_succ_iff_lt_thresholdCount`: if `Monotone ct`, then
`ct i ≤ j.1 ↔ i.1 < thresholdCount ct n j`. -/
theorem apply_le_iff_lt_thresholdCount {m n : ℕ} {ct : Fin m → ℕ} (hct : Monotone ct)
    (i : Fin m) (j : Fin n) : ct i ≤ j.1 ↔ i.1 < thresholdCount ct n j := by
  rw [← Nat.lt_succ_iff, apply_lt_succ_iff_lt_thresholdCount hct]

/-- Double-counting top-sum identity for arbitrary `ct : Fin m → ℕ`: summing `ct i` over
`{i | ct i < j.1 + 1}` plus `∑ r ≤ j, thresholdCount ct n r` equals
`(j.1 + 1) * thresholdCount ct n j`. -/
theorem sum_filter_lt_add_sum_thresholdCount {m n : ℕ} (ct : Fin m → ℕ) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ct i < j.1 + 1), ct i) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ j), thresholdCount ct n r) =
      (j.1 + 1) * thresholdCount ct n j := by
  set S := Finset.univ.filter (fun i : Fin m ↦ ct i < j.1 + 1)
  set R := Finset.univ.filter (fun r : Fin n ↦ r ≤ j)
  have hswap : ∑ r ∈ R, thresholdCount ct n r =
      ∑ i : Fin m, (R.filter fun r : Fin n ↦ ct i < r.1 + 1).card := by
    simp only [thresholdCount_apply, Finset.card_filter]
    exact Finset.sum_comm
  have hsplit : ∑ i : Fin m, (R.filter fun r : Fin n ↦ ct i < r.1 + 1).card =
      ∑ i ∈ S, ((j.1 + 1) - ct i) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : ct i < j.1 + 1 := (Finset.mem_filter.mp hi).2
      have hmap : (R.filter fun r : Fin n ↦ ct i < r.1 + 1).map Fin.valEmbedding =
          Finset.Ico (ct i) (j.1 + 1) := by
        ext k
        simp only [R, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_Ico]
        refine ⟨fun ⟨r, ⟨hrj, hir⟩, hkr⟩ ↦ ?_, fun ⟨hk_lo, hk_hi⟩ ↦ ?_⟩
        · have : r.1 ≤ j.1 := hrj
          omega
        · refine ⟨⟨k, by omega⟩, ⟨Fin.mk_le_of_le_val (by omega), ?_⟩, rfl⟩
          dsimp
          omega
      rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
    · intro i _ hiS
      have hge : j.1 + 1 ≤ ct i := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
        exact hiS
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r hr
      have hrj : r.1 ≤ j.1 := (Finset.mem_filter.mp hr).2
      omega
  rw [hswap, hsplit, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ S, ct i + (j.1 + 1 - ct i) = j.1 + 1 := fun i hi ↦ by
    have := (Finset.mem_filter.mp hi).2
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- **Sorted partial top-sum identity**: if `Monotone ct`, then for every `j : Fin n`, the sum of
the first `thresholdCount ct n j` entries of `ct` plus `∑ r ≤ j, thresholdCount ct n r` equals
`(j.1 + 1) * thresholdCount ct n j`. -/
theorem sum_prefix_add_sum_thresholdCount_of_monotone {m n : ℕ} {ct : Fin m → ℕ}
    (hct : Monotone ct) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < thresholdCount ct n j), ct i) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ≤ j), thresholdCount ct n r) =
      (j.1 + 1) * thresholdCount ct n j := by
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < thresholdCount ct n j) =
      Finset.univ.filter (fun i : Fin m ↦ ct i < j.1 + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      apply_lt_succ_iff_lt_thresholdCount hct i j]
  rw [hfilt]
  exact sum_filter_lt_add_sum_thresholdCount ct j

/-- **Full top-sum identity**: for any `ct : Fin m → ℕ` satisfying `∀ i, ct i < n` with `n ≥ 1`,
`(∑ i, ct i) + (∑ r, thresholdCount ct n r) = m * n`. -/
theorem sum_add_sum_thresholdCount_of_lt {m n : ℕ} [NeZero n] {ct : Fin m → ℕ}
    (h : ∀ i : Fin m, ct i < n) :
    (∑ i : Fin m, ct i) + (∑ r : Fin n, thresholdCount ct n r) = m * n := by
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast := sum_filter_lt_add_sum_thresholdCount ct j_last
  have hn : j_last.1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  have hS : Finset.univ.filter (fun i : Fin m ↦ ct i < j_last.1 + 1) = Finset.univ := by
    ext i
    simp [hn, h i]
  have hR : Finset.univ.filter (fun r : Fin n ↦ r ≤ j_last) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact show r.1 ≤ j_last.1 from Nat.le_sub_one_of_lt r.2
  rw [hS, hR, thresholdCount_last_of_lt h, hn, mul_comm] at hlast
  exact hlast

end Rearrangement

/-! ### 4. The level statistic `level` -/

section Level

/-- The **level statistic** $\mathrm{level}(c) = \sum_{i=1}^m c^t_i + \sum_{j=1}^n c^b_j - m n$ of
$c \in \mathrm{Config}_{m, n}$, valued in `ℤ` so negative values are never truncated. -/
def level {m n : ℕ} (c : BipartiteConfig m n) : ℤ :=
  (∑ i : Fin m, (c.top i : ℤ)) + (∑ j : Fin n, (c.bot j : ℤ)) - (m : ℤ) * (n : ℤ)

theorem level_def {m n : ℕ} (c : BipartiteConfig m n) :
    level c =
      (∑ i : Fin m, (c.top i : ℤ)) + (∑ j : Fin n, (c.bot j : ℤ)) - (m : ℤ) * (n : ℤ) := rfl

/-- Componentwise sorting preserves `level`. -/
@[simp, grind =] theorem level_sort {m n : ℕ} (c : BipartiteConfig m n) :
    level c.sort = level c := by
  simp only [level_def, BipartiteConfig.sort_top, BipartiteConfig.sort_bot, ← Nat.cast_sum, sum_inc]

/-- For every stable configuration $c \in \mathrm{Stable}_{m, n}$ (`n ≥ 1`),
$\mathrm{level}(c) = \sum_{j=1}^n c^b_j - \sum_{j=1}^n k_j$. -/
theorem level_eq_sum_bot_sub_sum_thresholdCount {m n : ℕ} [NeZero n] {c : BipartiteConfig m n}
    (hc : IsBipartiteStable c) :
    level c = (∑ j : Fin n, (c.bot j : ℤ)) - (∑ j : Fin n, (thresholdCount c.top n j : ℤ)) := by
  have htop : ((∑ i : Fin m, c.top i) + (∑ j : Fin n, thresholdCount c.top n j) : ℤ) =
      ((m * n : ℕ) : ℤ) := congrArg Nat.cast (sum_add_sum_thresholdCount_of_lt hc.1)
  push_cast at htop
  rw [level_def]
  omega

/-- Every stable configuration $c \in \mathrm{Stable}_{m, n}$ satisfies
$\mathrm{level}(c) \le m(n - 1)$. -/
theorem level_le_mul_sub_one_of_stable {m n : ℕ} {c : BipartiteConfig m n}
    (hc : IsBipartiteStable c) : level c ≤ (m : ℤ) * ((n : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hbot : ∀ j : Fin n, (c.bot j : ℤ) = 0 := fun j ↦ by
      have := hc.2 j
      omega
    simp [level_def, hbot]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (Nat.not_lt_zero _ (hc.1 ⟨0, hm⟩))
    · have htop_le : ∑ i : Fin m, (c.top i : ℤ) ≤ (m : ℤ) * ((n : ℤ) - 1) := by
        simpa only [Finset.card_fin, nsmul_eq_mul] using
          Finset.sum_le_card_nsmul Finset.univ (fun i : Fin m ↦ (c.top i : ℤ)) ((n : ℤ) - 1)
            (fun i _ ↦ by
              have := hc.1 i
              omega)
      have hbot_le : ∑ j : Fin n, (c.bot j : ℤ) ≤ (n : ℤ) * (m : ℤ) := by
        simpa only [Finset.card_fin, nsmul_eq_mul] using
          Finset.sum_le_card_nsmul Finset.univ (fun j : Fin n ↦ (c.bot j : ℤ)) (m : ℤ)
            (fun j _ ↦ by
              have := hc.2 j
              omega)
      rw [level_def]
      linarith

/-- The maximal stable configuration $c^{\max}$ attains $\mathrm{level}(c^{\max}) = m(n - 1)$. -/
@[simp, grind =] theorem level_maxStableBipartiteConfig (m n : ℕ) [NeZero n] :
    level (maxStableBipartiteConfig m n).1 = (m : ℤ) * ((n : ℤ) - 1) := by
  have hn : 1 ≤ n := NeZero.pos n
  simp [level_def, Nat.cast_sub hn]
  ring

end Level

/-! ### 5. Explicit deterministic stabilisation trace on `K_{2, 2}^0` -/

section ConcreteTrace

/-- Concrete initial configuration $c = (2, 1; 0, 2) \in \mathrm{Config}_{2, 2}$ on $K_{2, 2}^0$. -/
def fig1InitConfig : BipartiteConfig 2 2 := ⟨![2, 1], ![0, 2]⟩

/-- Configuration $(0, 1; 1, 3) \in \mathrm{Config}_{2, 2}$ after toppling `.inl 0`. -/
def fig1Step1Config : BipartiteConfig 2 2 := ⟨![0, 1], ![1, 3]⟩

/-- Configuration $(1, 2; 1, 0) \in \mathrm{Config}_{2, 2}$ after toppling `.inr 1`. -/
def fig1Step2Config : BipartiteConfig 2 2 := ⟨![1, 2], ![1, 0]⟩

/-- Terminal stable configuration $(1, 0; 2, 1) \in \mathrm{Stable}_{2, 2}$ on $K_{2, 2}^0$. -/
def fig1FinalConfig : StableBipartiteConfig 2 2 :=
  ⟨⟨![1, 0], ![2, 1]⟩, ⟨by decide, by decide⟩⟩

/-- Step 1 on $K_{2, 2}^0$: `(2, 1; 0, 2) → (0, 1; 1, 3)` by toppling `.inl 0`. -/
theorem fig1_detToppleStep_one :
    (completeBipartiteSinkGraph 2 2).DetToppleStep
      fig1InitConfig.toVertexFun fig1Step1Config.toVertexFun := by
  rw [SimpleGraph.detToppleStep_iff]
  refine ⟨.inl 0, by simp [fig1InitConfig], ?_⟩
  rw [detToppleAt_toVertexFun_inl]
  funext u
  rcases u with i | j
  · fin_cases i <;> simp [fig1InitConfig, fig1Step1Config]
  · fin_cases j <;> simp [fig1InitConfig, fig1Step1Config]

/-- Step 2 on $K_{2, 2}^0$: `(0, 1; 1, 3) → (1, 2; 1, 0)` by toppling `.inr 1`. -/
theorem fig1_detToppleStep_two :
    (completeBipartiteSinkGraph 2 2).DetToppleStep
      fig1Step1Config.toVertexFun fig1Step2Config.toVertexFun := by
  rw [SimpleGraph.detToppleStep_iff]
  refine ⟨.inr 1, by simp [fig1Step1Config], ?_⟩
  rw [detToppleAt_toVertexFun_inr]
  funext u
  rcases u with i | j
  · fin_cases i <;> simp [fig1Step1Config, fig1Step2Config]
  · fin_cases j <;> simp [fig1Step1Config, fig1Step2Config]

/-- Step 3 on $K_{2, 2}^0$: `(1, 2; 1, 0) → (1, 0; 2, 1)` by toppling `.inl 1`. -/
theorem fig1_detToppleStep_three :
    (completeBipartiteSinkGraph 2 2).DetToppleStep
      fig1Step2Config.toVertexFun fig1FinalConfig.1.toVertexFun := by
  rw [SimpleGraph.detToppleStep_iff]
  refine ⟨.inl 1, by simp [fig1Step2Config], ?_⟩
  rw [detToppleAt_toVertexFun_inl]
  funext u
  rcases u with i | j
  · fin_cases i <;> simp [fig1Step2Config, fig1FinalConfig]
  · fin_cases j <;> simp [fig1Step2Config, fig1FinalConfig]

/-- Three-step deterministic toppling reduction from `fig1InitConfig` to `fig1FinalConfig`
via `.inl 0`, `.inr 1`, and `.inl 1`. -/
theorem fig1_reflTransGen_detToppleStep :
    Relation.ReflTransGen (completeBipartiteSinkGraph 2 2).DetToppleStep
      fig1InitConfig.toVertexFun fig1FinalConfig.1.toVertexFun :=
  .head fig1_detToppleStep_one (.head fig1_detToppleStep_two (.single fig1_detToppleStep_three))

/-- Deterministic stabilisation of `fig1InitConfig` on $K_{2, 2}^0$ produces `fig1FinalConfig`. -/
@[simp, grind =] theorem detStab_fig1InitConfig :
    (completeBipartiteSinkGraph 2 2).detStab (connected_completeBipartiteSinkGraph 2 2)
      fig1InitConfig.toVertexFun = stableBipartiteEquiv 2 2 fig1FinalConfig :=
  (((completeBipartiteSinkGraph 2 2).reflTransGen_detToppleStep_iff_eq_detStab
    (connected_completeBipartiteSinkGraph 2 2) fig1InitConfig.toVertexFun
    (stableBipartiteEquiv 2 2 fig1FinalConfig)).mp fig1_reflTransGen_detToppleStep).symm

end ConcreteTrace

end Papers.arxiv_2409_11811
