module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Chen, Johannes Schmidt-Hieber,
   Claire Donnat, Olga Klopp, "Understanding the Effect of GCN Convolutions in Regression
   Tasks", arXiv:2410.20068 (v1), https://arxiv.org/abs/2410.20068v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Papers.arxiv_2410_20068.MainTheorems

/-!
# Weighted Walk Analysis and Variance Comparison for Graph Convolutions

This module formalizes the weighted local walk representations of the GraphSAGE ($S^L$) and GCN
($T^L$) propagation operators via the self-loop augmented graph `G.withLoops Set.univ`, their
correspondence with `SimpleGraph.Walk`, node-wise and total Frobenius variance expansions, the
Cauchy-Schwarz variance lower bound comparing GraphSAGE with the $L$-hop uniform local average
estimator (with equality at $L = 1$), and the slow variance decay lower bounds along bounded-degree
paths (Proposition 2 and Proposition 2') from Section 4.1 and Appendices B, C.2, and D of Chen,
Schmidt-Hieber, Donnat, and Klopp (`arXiv:2410.20068v1`).

## Main declarations

- `Papers.arxiv_2410_20068.IsAugWalk`, `augWalkFinset`, `augWalkIndicator`: length-$L$ paths
  $\mathcal{P}_L(i \to j)$ in the self-loop augmented graph $\mathcal{G}'$ (`G.withLoops Set.univ`).
- `Papers.arxiv_2410_20068.IsAugWalk.of_walk_eq_length`, `IsAugWalk.of_walk_le`,
  `exists_walk_length_le_of_isAugWalk`: correspondence between length-$L$ augmented walks in
  $\mathcal{G}'$ and walks of length at most $L$ in $G$.
- `Papers.arxiv_2410_20068.walkWeightS`, `walkWeightT`: path weights
  $\omega_i(\ell_1, \ldots, \ell_{L-1})$ and $\widetilde{\omega}_{ij}(\ell_1, \ldots, \ell_{L-1})$
  under $S$ and $T$.
- `Papers.arxiv_2410_20068.graphSageOp_pow_eq_sum_augWalkFinset`,
  `graphSageOp_pow_eq_sum_indicator`, `gcnOp_pow_eq_sum_augWalkFinset`: matrix entry formulas for
  $S^L$ and $T^L$ as sums of path weights.
- `Papers.arxiv_2410_20068.graphSageOp_pow_mulVec_eq_sum_walks`,
  `gcnOp_pow_mulVec_eq_sum_walks`: vector action formulas for $S^L \mathbf{v}$ and $T^L \mathbf{v}$.
- `Papers.arxiv_2410_20068.expected_graphSageOp_pow_noise_sq_eq_sum_walks`,
  `expected_gcnOp_pow_noise_sq_eq_sum_walks`, `graphSageOp_pow_variance_decomp`,
  `gcnOp_pow_variance_decomp`: node variance representations and total Frobenius variance
  identities $\|P^L\|_F^2 = \mathbb{E}[\|P^L \bm{\varepsilon}\|_2^2] =
  \sum_i \mathbb{E}[(P^L \bm{\varepsilon})_i^2]$.
- `Papers.arxiv_2410_20068.sum_walkWeightS_eq_one`,
  `sum_walkWeightS_closedBallFinset_eq_one`: Markov path-weight conservation for $S^L$.
- `Papers.arxiv_2410_20068.var_localAvg_le_graphSage_node_var`,
  `var_localAvgCoord_le_graphSage_node_var`, `graphSage_node_var_one_eq_var_localAvg`,
  `graphSage_node_var_one_eq_var_localAvgCoord`: variance comparison
  $\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \ge |\mathcal{N}^L(i)|^{-1} =
  \mathrm{Var}(\overline{f}_{L, i})$ with equality at $L = 1$.
- `Papers.arxiv_2410_20068.walkWeightS_ge_of_intermediate_deg_le_three`,
  `prop_tree_structure_slow`, `prop_tree_structure_slow_gcn`,
  `prop_tree_structure_slow_of_walk`, `prop_tree_structure_slow_gcn_of_walk`: slow variance decay
  lower bounds along paths with intermediate node degrees at most $3$ for $S^L$ and $T^L$.

## Source correspondence

- `\label{various-exa}` (`camera-ready.tex:214-249`) -> `walkWeightS`, `walkWeightT`,
  `IsAugWalk.of_walk_le`, `exists_walk_length_le_of_isAugWalk`,
  `graphSageOp_pow_mulVec_eq_sum_walks`, `gcnOp_pow_mulVec_eq_sum_walks`,
  `expected_graphSageOp_pow_noise_sq_eq_sum_walks`, `expected_gcnOp_pow_noise_sq_eq_sum_walks`,
  `graphSageOp_pow_variance_decomp`, `gcnOp_pow_variance_decomp`, `sum_walkWeightS_eq_one`,
  `sum_walkWeightS_closedBallFinset_eq_one`
- `\label{lower-bound-var}` (`camera-ready.tex:246-249`) ->
  `var_localAvg_le_graphSage_node_var`, `var_localAvgCoord_le_graphSage_node_var`,
  `graphSage_node_var_one_eq_var_localAvg`, `graphSage_node_var_one_eq_var_localAvgCoord`
- `\label{tree-structure-slow}` (`camera-ready.tex:265-270`, `572-583`) ->
  `walkWeightS_ge_of_intermediate_deg_le_three`, `prop_tree_structure_slow`,
  `prop_tree_structure_slow_of_walk`
- `\label{weights}`, `\label{s-entries}` (`camera-ready.tex:497-527`) ->
  `graphSageOp_pow_eq_sum_augWalkFinset`, `graphSageOp_pow_eq_sum_indicator`,
  `gcnOp_pow_eq_sum_augWalkFinset`
- `\label{s-t-conn-weight}`, Proposition 2' (`camera-ready.tex:596-598`, `621-636`) ->
  `walkWeightT_of_isAugWalk`, `prop_tree_structure_slow_gcn`,
  `prop_tree_structure_slow_gcn_of_walk`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_20068

open Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped Matrix.Norms.Frobenius

variable {V Ω : Type*}

section WalkCombinatorics

/-- Appends a terminal vertex $j$ to a length-$L$ vertex sequence
$w : \mathrm{Fin}(L + 1) \to V$. -/
def snocWalk {L : ℕ} (w : Fin (L + 1) → V) (j : V) : Fin (L + 2) → V :=
  @Fin.lastCases (L + 1) (fun _ ↦ V) j w

theorem snocWalk_def {L : ℕ} (w : Fin (L + 1) → V) (j : V) :
    snocWalk w j = @Fin.lastCases (L + 1) (fun _ ↦ V) j w := by
  rfl

/-- Drops the terminal vertex of a length-$(L + 1)$ vertex sequence
$w : \mathrm{Fin}(L + 2) \to V$. -/
def initWalk {L : ℕ} (w : Fin (L + 2) → V) : Fin (L + 1) → V :=
  fun t ↦ w t.castSucc

theorem initWalk_def {L : ℕ} (w : Fin (L + 2) → V) :
    initWalk w = fun t ↦ w t.castSucc := by
  rfl

@[simp]
theorem snocWalk_castSucc {L : ℕ} (w : Fin (L + 1) → V) (j : V) (t : Fin (L + 1)) :
    snocWalk w j t.castSucc = w t := by
  rw [snocWalk_def]
  exact Fin.lastCases_castSucc t

@[simp]
theorem snocWalk_last {L : ℕ} (w : Fin (L + 1) → V) (j : V) :
    snocWalk w j (Fin.last (L + 1)) = j := by
  rw [snocWalk_def]
  exact Fin.lastCases_last

@[simp]
theorem initWalk_apply {L : ℕ} (w : Fin (L + 2) → V) (t : Fin (L + 1)) :
    initWalk w t = w t.castSucc := by
  rfl

@[simp]
theorem initWalk_snocWalk {L : ℕ} (w : Fin (L + 1) → V) (j : V) :
    initWalk (snocWalk w j) = w := by
  ext t
  simp

theorem snocWalk_initWalk {L : ℕ} (w : Fin (L + 2) → V) :
    snocWalk (initWalk w) (w (Fin.last (L + 1))) = w := by
  ext t
  refine Fin.lastCases ?_ (fun s ↦ ?_) t
  · simp
  · simp

variable (G : SimpleGraph V)

private theorem withLoops_adj_univ_iff {u v : V} :
    (G.withLoops Set.univ).Adj u v ↔ u = v ∨ G.Adj u v := by
  simp [SimpleGraph.withLoops_adj]

/-- A sequence of $L + 1$ vertices $w : \mathrm{Fin}(L + 1) \to V$ is a path of length $L$ from
$i$ to $j$ in the self-loop augmented graph $\mathcal{G}'$ (`G.withLoops Set.univ`) if $w_0 = i$,
$w_L = j$, and consecutive vertices are adjacent in `G.withLoops Set.univ`. -/
def IsAugWalk {L : ℕ} (i j : V) (w : Fin (L + 1) → V) : Prop :=
  w 0 = i ∧ w (Fin.last L) = j ∧
    ∀ t : Fin L, (G.withLoops Set.univ).Adj (w t.castSucc) (w t.succ)

theorem isAugWalk_def {L : ℕ} (i j : V) (w : Fin (L + 1) → V) :
    IsAugWalk G i j w ↔
      w 0 = i ∧ w (Fin.last L) = j ∧
        ∀ t : Fin L, (G.withLoops Set.univ).Adj (w t.castSucc) (w t.succ) := by
  rfl

theorem isAugWalk_iff {L : ℕ} (i j : V) (w : Fin (L + 1) → V) :
    IsAugWalk G i j w ↔
      w 0 = i ∧ w (Fin.last L) = j ∧
        ∀ t : Fin L, w t.castSucc = w t.succ ∨ G.Adj (w t.castSucc) (w t.succ) := by
  simp only [isAugWalk_def, SimpleGraph.withLoops_adj, Set.mem_univ, and_true]

theorem IsAugWalk.start {L : ℕ} {i j : V} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) : w 0 = i :=
  ((isAugWalk_def G i j w).mp hw).1

theorem IsAugWalk.finish {L : ℕ} {i j : V} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) : w (Fin.last L) = j :=
  ((isAugWalk_def G i j w).mp hw).2.1

theorem IsAugWalk.step_looped {L : ℕ} {i j : V} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) (t : Fin L) :
    (G.withLoops Set.univ).Adj (w t.castSucc) (w t.succ) :=
  ((isAugWalk_def G i j w).mp hw).2.2 t

theorem IsAugWalk.step {L : ℕ} {i j : V} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) (t : Fin L) :
    w t.castSucc = w t.succ ∨ G.Adj (w t.castSucc) (w t.succ) :=
  (withLoops_adj_univ_iff G).mp (hw.step_looped G t)

instance instDecidableIsAugWalk [DecidableEq V] [DecidableRel G.Adj]
    {L : ℕ} (i j : V) (w : Fin (L + 1) → V) : Decidable (IsAugWalk G i j w) :=
  decidable_of_iff
    (w 0 = i ∧ w (Fin.last L) = j ∧
      ∀ t : Fin L, w t.castSucc = w t.succ ∨ G.Adj (w t.castSucc) (w t.succ))
    (isAugWalk_iff G i j w).symm

/-- The binary path indicator $a_{(i \to \ell_1 \to \ldots \to \ell_{L-1} \to j)} \in \{0, 1\}$
equal to $1$ when $w \in \mathcal{P}_L(i \to j)$ and $0$ otherwise (`camera-ready.tex:500`). -/
def augWalkIndicator [DecidableEq V] [DecidableRel G.Adj]
    {L : ℕ} (i j : V) (w : Fin (L + 1) → V) : ℝ :=
  if IsAugWalk G i j w then 1 else 0

theorem augWalkIndicator_def [DecidableEq V] [DecidableRel G.Adj]
    {L : ℕ} (i j : V) (w : Fin (L + 1) → V) :
    augWalkIndicator G i j w = if IsAugWalk G i j w then 1 else 0 := by
  rfl

theorem isAugWalk_zero_iff (i j : V) (w : Fin 1 → V) :
    IsAugWalk G i j w ↔ i = j ∧ w = fun _ ↦ i := by
  rw [isAugWalk_iff]
  constructor
  · rintro ⟨h0, h1, _⟩
    have hij : i = j := h0.symm.trans h1
    refine ⟨hij, ?_⟩
    ext t
    fin_cases t
    exact h0
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, fun t ↦ Fin.elim0 t⟩

private theorem isAugWalk_snocWalk_iff {L : ℕ} {i u j : V} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i u w) :
    IsAugWalk G i j (snocWalk w j) ↔ (G.withLoops Set.univ).Adj u j := by
  rw [isAugWalk_def]
  constructor
  · intro h
    have hstep := h.2.2 (Fin.last L)
    rw [snocWalk_castSucc, Fin.succ_last, snocWalk_last, hw.finish G] at hstep
    exact hstep
  · intro huj
    refine ⟨?_, ?_, ?_⟩
    · have h0 : (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc := rfl
      rw [h0, snocWalk_castSucc, hw.start G]
    · rw [snocWalk_last]
    · intro t
      refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · rw [snocWalk_castSucc, Fin.succ_last, snocWalk_last, hw.finish G]
        exact huj
      · rw [snocWalk_castSucc, ← Fin.castSucc_succ, snocWalk_castSucc]
        exact hw.step_looped G s

theorem isAugWalk_initWalk {L : ℕ} {i j : V} {w : Fin (L + 2) → V}
    (hw : IsAugWalk G i j w) :
    IsAugWalk G i (w (Fin.last L).castSucc) (initWalk w) ∧
      (G.withLoops Set.univ).Adj (w (Fin.last L).castSucc) j := by
  rw [isAugWalk_def]
  refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
  · change w (0 : Fin (L + 1)).castSucc = i
    exact hw.start G
  · intro t
    exact hw.step_looped G t.castSucc
  · have hlast := hw.step_looped G (Fin.last L)
    rwa [Fin.succ_last, hw.finish G] at hlast

variable {G}

/-- Padding a walk `p : G.Walk i j` of length at most $L$ by self-loops at $j$ produces a
length-$L$ walk in the augmented graph `G.withLoops Set.univ` (`camera-ready.tex:221`). -/
theorem IsAugWalk.of_walk_le {L : ℕ} {i j : V} (p : G.Walk i j) (hp : p.length ≤ L) :
    IsAugWalk G i j (fun t : Fin (L + 1) ↦ p.getVert t.val) := by
  rw [isAugWalk_def]
  refine ⟨?_, ?_, fun t ↦ ?_⟩
  · simp
  · exact p.getVert_of_length_le hp
  · rw [withLoops_adj_univ_iff]
    by_cases ht : t.val < p.length
    · exact Or.inr (p.adj_getVert_succ ht)
    · have hle : p.length ≤ t.val := Nat.le_of_not_lt ht
      have hle1 : p.length ≤ t.val + 1 := Nat.le_trans hle (Nat.le_succ _)
      left
      exact (p.getVert_of_length_le hle).trans (p.getVert_of_length_le hle1).symm

/-- A walk `p : G.Walk i j` induces a walk of exact length `p.length` in `G.withLoops Set.univ`.
-/
theorem IsAugWalk.of_walk_eq_length {i j : V} (p : G.Walk i j) :
    IsAugWalk G i j (fun t : Fin (p.length + 1) ↦ p.getVert t.val) :=
  IsAugWalk.of_walk_le p le_rfl

/-- Every length-$L$ path from $i$ to $j$ in the augmented graph `G.withLoops Set.univ` induces
a walk in $G$ from $i$ to $j$ of length at most $L$ (`camera-ready.tex:221`). -/
theorem exists_walk_length_le_of_isAugWalk :
    ∀ {L : ℕ} {i j : V} {w : Fin (L + 1) → V},
      IsAugWalk G i j w → ∃ p : G.Walk i j, p.length ≤ L
  | 0, i, j, w, hw => by
    have hij : i = j := ((isAugWalk_zero_iff G i j w).mp hw).1
    subst hij
    exact ⟨Walk.nil, le_rfl⟩
  | L + 1, i, j, w, hw => by
    rcases isAugWalk_initWalk G hw with ⟨hinit, huj⟩
    obtain ⟨p, hp⟩ := exists_walk_length_le_of_isAugWalk hinit
    rcases (withLoops_adj_univ_iff G).mp huj with hEq | hAdj
    · rw [← hEq]
      exact ⟨p, Nat.le_trans hp (Nat.le_succ L)⟩
    · refine ⟨p.concat hAdj, ?_⟩
      rw [Walk.length_concat]
      exact Nat.succ_le_succ hp

end WalkCombinatorics

section WalkWeights

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem deg_add_one_pos (i : V) : (0 : ℝ) < (G.degree i : ℝ) + 1 := by
  positivity

private theorem deg_add_one_ne_zero (i : V) : (G.degree i : ℝ) + 1 ≠ 0 :=
  ne_of_gt (deg_add_one_pos G i)

private theorem sqrt_deg_add_one_pos (i : V) : (0 : ℝ) < Real.sqrt ((G.degree i : ℝ) + 1) :=
  Real.sqrt_pos.mpr (deg_add_one_pos G i)

/-- The GraphSAGE path weight
$\omega_i(\ell_1, \ldots, \ell_{L-1}) = \prod_{t=0}^{L-1} (d_{w_t} + 1)^{-1}$ associated with a
length-$L$ walk $w$ (`camera-ready.tex:216, 507`). -/
noncomputable def walkWeightS {L : ℕ} (w : Fin (L + 1) → V) : ℝ :=
  ∏ t : Fin L, ((G.degree (w t.castSucc) : ℝ) + 1)⁻¹

theorem walkWeightS_def {L : ℕ} (w : Fin (L + 1) → V) :
    walkWeightS G w = ∏ t : Fin L, ((G.degree (w t.castSucc) : ℝ) + 1)⁻¹ := by
  rfl

theorem walkWeightS_pos {L : ℕ} (w : Fin (L + 1) → V) : 0 < walkWeightS G w := by
  rw [walkWeightS_def]
  exact prod_pos fun t _ ↦ inv_pos.mpr (deg_add_one_pos G (w t.castSucc))

theorem walkWeightS_nonneg {L : ℕ} (w : Fin (L + 1) → V) : 0 ≤ walkWeightS G w :=
  le_of_lt (walkWeightS_pos G w)

@[simp]
theorem walkWeightS_zero (w : Fin 1 → V) : walkWeightS G w = 1 := by
  simp [walkWeightS_def]

theorem walkWeightS_snocWalk {L : ℕ} (w : Fin (L + 1) → V) (j : V) :
    walkWeightS G (snocWalk w j) =
      walkWeightS G w * ((G.degree (w (Fin.last L)) : ℝ) + 1)⁻¹ := by
  rw [walkWeightS_def, walkWeightS_def, Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun t _ ↦ ?_
    rw [snocWalk_castSucc]
  · rw [snocWalk_castSucc]

/-- The symmetrically normalized GCN path weight
$\widetilde{\omega}_{ij}(\ell_1, \ldots, \ell_{L-1}) =
\sqrt{\frac{d_i + 1}{d_j + 1}}\, \omega_i(\ell_1, \ldots, \ell_{L-1})$
(`camera-ready.tex:219, 597`). -/
noncomputable def walkWeightT {L : ℕ} (w : Fin (L + 1) → V) : ℝ :=
  (Real.sqrt ((G.degree (w 0) : ℝ) + 1) /
    Real.sqrt ((G.degree (w (Fin.last L)) : ℝ) + 1)) * walkWeightS G w

theorem walkWeightT_def {L : ℕ} (w : Fin (L + 1) → V) :
    walkWeightT G w =
      (Real.sqrt ((G.degree (w 0) : ℝ) + 1) /
        Real.sqrt ((G.degree (w (Fin.last L)) : ℝ) + 1)) * walkWeightS G w := by
  rfl

theorem walkWeightT_pos {L : ℕ} (w : Fin (L + 1) → V) : 0 < walkWeightT G w := by
  rw [walkWeightT_def]
  exact mul_pos (div_pos (sqrt_deg_add_one_pos G _) (sqrt_deg_add_one_pos G _))
    (walkWeightS_pos G w)

theorem walkWeightT_nonneg {L : ℕ} (w : Fin (L + 1) → V) : 0 ≤ walkWeightT G w :=
  le_of_lt (walkWeightT_pos G w)

/-- Relation $\widetilde{\omega}_{ij} = \sqrt{(d_i + 1)/(d_j + 1)}\, \omega_i$ for any path
$w \in \mathcal{P}_L(i \to j)$. -/
theorem walkWeightT_of_isAugWalk {L : ℕ} {i j : V} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) :
    walkWeightT G w =
      (Real.sqrt ((G.degree i : ℝ) + 1) / Real.sqrt ((G.degree j : ℝ) + 1)) *
        walkWeightS G w := by
  rw [walkWeightT_def, hw.start G, hw.finish G]

/-- Single-path weight lower bound: if $w \in \mathcal{P}_L(i \to j)$ ($L \ge 1$) starts at a node
$i$ of degree $d$ and traverses intermediate nodes of degree at most $3$, then
$\omega_i(w) \ge (d + 1)^{-1} 4^{1 - L}$. -/
theorem walkWeightS_ge_of_intermediate_deg_le_three {L : ℕ} (hL : 1 ≤ L)
    {i j : V} {d : ℕ} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) (hdeg_i : G.degree i = d)
    (hdeg_inter : ∀ t : Fin L, t.val ≠ 0 → G.degree (w t.castSucc) ≤ 3) :
    ((d : ℝ) + 1)⁻¹ * (4 : ℝ) ^ (1 - (L : ℤ)) ≤ walkWeightS G w := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 1 := Nat.exists_eq_add_of_le' hL
  rw [walkWeightS_def, Fin.prod_univ_succ]
  have h0 : w (0 : Fin (m + 1)).castSucc = i := hw.start G
  rw [h0, hdeg_i]
  have hpow : (4 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = ((4 : ℝ)⁻¹) ^ m := by
    have hexp : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by omega
    rw [hexp, _root_.zpow_neg, zpow_natCast, inv_pow]
  rw [hpow]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  have hconst : ((4 : ℝ)⁻¹) ^ m = ∏ _s : Fin m, (4 : ℝ)⁻¹ := by
    simp
  rw [hconst]
  refine prod_le_prod₀ (fun _ _ ↦ by norm_num) fun s _ ↦ ?_
  have hs : G.degree (w s.succ.castSucc) ≤ 3 :=
    hdeg_inter s.succ (Nat.succ_ne_zero s.val)
  have hle : ((G.degree (w s.succ.castSucc) : ℝ) + 1) ≤ 4 := by
    have hcast : (G.degree (w s.succ.castSucc) : ℝ) ≤ 3 := by exact_mod_cast hs
    linarith
  exact inv_anti₀ (deg_add_one_pos G _) hle

end WalkWeights

section AugmentedWalkSums

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finite set $\mathcal{P}_L(i \to j)$ of all paths of length $L$ from node $i$ to node $j$
in the self-loop augmented graph $\mathcal{G}'$. -/
def augWalkFinset (L : ℕ) (i j : V) : Finset (Fin (L + 1) → V) :=
  univ.filter (IsAugWalk G i j)

theorem augWalkFinset_def (L : ℕ) (i j : V) :
    augWalkFinset G L i j = univ.filter (IsAugWalk G i j) := by
  rfl

@[simp]
theorem mem_augWalkFinset_iff {L : ℕ} {i j : V} {w : Fin (L + 1) → V} :
    w ∈ augWalkFinset G L i j ↔ IsAugWalk G i j w := by
  simp [augWalkFinset_def]

/-- Entry formula $s_{ij}^L = \sum_{w \in \mathcal{P}_L(i \to j)} \omega_i(w)$ expressing the
$(i, j)$ entry of $S^L$ as the sum of path weights over all length-$L$ paths from $i$ to $j$ in
$\mathcal{G}'$. -/
theorem graphSageOp_pow_eq_sum_augWalkFinset (L : ℕ) (i j : V) :
    (graphSageOp G ^ L) i j = ∑ w ∈ augWalkFinset G L i j, walkWeightS G w := by
  induction L generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hset : augWalkFinset G 0 i i = {fun _ ↦ i} := by
        ext w
        rw [mem_augWalkFinset_iff, isAugWalk_zero_iff, mem_singleton]
        simp
      rw [hset, sum_singleton, walkWeightS_zero]
      simp
    · have hset : augWalkFinset G 0 i j = ∅ := by
        ext w
        rw [mem_augWalkFinset_iff, isAugWalk_zero_iff]
        simp [hij]
      rw [hset, sum_empty]
      simp [hij]
  | succ L ih =>
    classical
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, sum_mul]
    have hsplit : ∑ u : V, ∑ w ∈ augWalkFinset G L i u, walkWeightS G w * graphSageOp G u j =
        ∑ u ∈ univ.filter (fun u ↦ (G.withLoops Set.univ).Adj u j),
          ∑ w ∈ augWalkFinset G L i u,
            walkWeightS G w * ((G.degree u : ℝ) + 1)⁻¹ := by
      rw [← sum_subset
        (subset_univ (univ.filter (fun u ↦ (G.withLoops Set.univ).Adj u j)))]
      · refine sum_congr rfl fun u hu ↦ ?_
        have huj : u = j ∨ G.Adj u j :=
          (withLoops_adj_univ_iff G).mp (mem_filter.mp hu).2
        refine sum_congr rfl fun w _ ↦ ?_
        rw [graphSageOp_apply, augAdjMatrix_apply_ite]
        simp [huj, div_eq_inv_mul]
      · intro u _ hunot
        have huj : ¬(u = j ∨ G.Adj u j) := by
          intro h
          apply hunot
          exact mem_filter.mpr ⟨mem_univ _, (withLoops_adj_univ_iff G).mpr h⟩
        refine sum_eq_zero fun w _ ↦ ?_
        rw [graphSageOp_apply, augAdjMatrix_apply_ite]
        simp [huj]
    rw [hsplit, ← sum_sigma (univ.filter (fun u ↦ (G.withLoops Set.univ).Adj u j))
      (fun u ↦ augWalkFinset G L i u)
      (fun p ↦ walkWeightS G p.2 * ((G.degree p.1 : ℝ) + 1)⁻¹)]
    refine sum_bij (fun p _ ↦ snocWalk p.2 j) ?_ ?_ ?_ ?_
    · rintro ⟨u, w⟩ hp
      rcases mem_sigma.mp hp with ⟨hu, hw⟩
      have huj : (G.withLoops Set.univ).Adj u j := (mem_filter.mp hu).2
      have hw' : IsAugWalk G i u w := (mem_augWalkFinset_iff G).mp hw
      exact (mem_augWalkFinset_iff G).mpr ((isAugWalk_snocWalk_iff G hw').mpr huj)
    · rintro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ hsnoc
      have hw₁ : IsAugWalk G i u₁ w₁ := (mem_augWalkFinset_iff G).mp (mem_sigma.mp hp₁).2
      have hw₂ : IsAugWalk G i u₂ w₂ := (mem_augWalkFinset_iff G).mp (mem_sigma.mp hp₂).2
      have hinit : w₁ = w₂ := by
        simpa [initWalk_snocWalk] using congrArg initWalk hsnoc
      subst hinit
      have hu : u₁ = u₂ := (hw₁.finish G).symm.trans (hw₂.finish G)
      subst hu
      rfl
    · intro w hw
      have hw' : IsAugWalk G i j w := (mem_augWalkFinset_iff G).mp hw
      rcases isAugWalk_initWalk G hw' with ⟨hinit, huj⟩
      refine ⟨⟨w (Fin.last L).castSucc, initWalk w⟩, ?_, ?_⟩
      · exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, huj⟩,
          (mem_augWalkFinset_iff G).mpr hinit⟩
      · dsimp only
        rw [← hw'.finish G, snocWalk_initWalk]
    · rintro ⟨u, w⟩ hp
      have hw : IsAugWalk G i u w := (mem_augWalkFinset_iff G).mp (mem_sigma.mp hp).2
      dsimp only
      rw [walkWeightS_snocWalk, hw.finish G]

/-- Indicator-sum formula
$s_{ij}^L = \sum_{\ell_1, \ldots, \ell_{L-1}} a_{(i \to \ell_1 \to \ldots \to \ell_{L-1} \to j)}
\omega_i(\ell_1, \ldots, \ell_{L-1})$. -/
theorem graphSageOp_pow_eq_sum_indicator (L : ℕ) (i j : V) :
    (graphSageOp G ^ L) i j =
      ∑ w : Fin (L + 1) → V, augWalkIndicator G i j w * walkWeightS G w := by
  rw [graphSageOp_pow_eq_sum_augWalkFinset]
  rw [← sum_subset (subset_univ (augWalkFinset G L i j))]
  · refine sum_congr rfl fun w hw ↦ ?_
    have hw' : IsAugWalk G i j w := (mem_augWalkFinset_iff G).mp hw
    simp [augWalkIndicator_def, hw']
  · intro w _ hwnot
    have hw' : ¬IsAugWalk G i j w := by
      simpa [mem_augWalkFinset_iff] using hwnot
    simp [augWalkIndicator_def, hw']

/-- Entry formula $t_{ij}^L = \sum_{w \in \mathcal{P}_L(i \to j)} \widetilde{\omega}_{ij}(w)$ for
the symmetrically normalized GCN operator $T^L$ (`camera-ready.tex:523-526`). -/
theorem gcnOp_pow_eq_sum_augWalkFinset (L : ℕ) (i j : V) :
    (gcnOp G ^ L) i j = ∑ w ∈ augWalkFinset G L i j, walkWeightT G w := by
  rw [gcnOp_pow_apply, graphSageOp_pow_eq_sum_augWalkFinset, mul_sum]
  refine sum_congr rfl fun w hw ↦ ?_
  exact (walkWeightT_of_isAugWalk G ((mem_augWalkFinset_iff G).mp hw)).symm

/-- Walk expansion of the GraphSAGE vector action:
$(S^L \mathbf{v})_i = \sum_{j \in V} \sum_{w \in \mathcal{P}_L(i \to j)} v_j \omega_i(w)$
(`camera-ready.tex:223`). -/
theorem graphSageOp_pow_mulVec_eq_sum_walks (L : ℕ) (v : V → ℝ) (i : V) :
    ((graphSageOp G ^ L) *ᵥ v) i =
      ∑ j : V, ∑ w ∈ augWalkFinset G L i j, v j * walkWeightS G w := by
  simp only [mulVec, dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [graphSageOp_pow_eq_sum_augWalkFinset, mul_comm, mul_sum]

/-- Walk expansion of the GCN vector action:
$(T^L \mathbf{v})_i = \sum_{j \in V} \sum_{w \in \mathcal{P}_L(i \to j)}
v_j \widetilde{\omega}_{ij}(w)$ (`camera-ready.tex:227`). -/
theorem gcnOp_pow_mulVec_eq_sum_walks (L : ℕ) (v : V → ℝ) (i : V) :
    ((gcnOp G ^ L) *ᵥ v) i =
      ∑ j : V, ∑ w ∈ augWalkFinset G L i j, v j * walkWeightT G w := by
  simp only [mulVec, dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [gcnOp_pow_eq_sum_augWalkFinset, mul_comm, mul_sum]

/-- Node-wise GraphSAGE noise variance as a sum of squared path-weight totals:
$\mathbb{E}[(S^L \bm{\varepsilon})_i^2] =
\sum_{j \in V} (\sum_{w \in \mathcal{P}_L(i \to j)} \omega_i(w))^2$ (`camera-ready.tex:233`). -/
theorem expected_graphSageOp_pow_noise_sq_eq_sum_walks [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) (i : V) :
    ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ =
      ∑ j : V, (∑ w ∈ augWalkFinset G L i j, walkWeightS G w) ^ 2 := by
  rw [expected_matrix_mul_noise_coord_sq hε (graphSageOp G ^ L) i]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [graphSageOp_pow_eq_sum_augWalkFinset]

/-- Node-wise GCN noise variance as a sum of squared path-weight totals:
$\mathbb{E}[(T^L \bm{\varepsilon})_i^2] =
\sum_{j \in V} (\sum_{w \in \mathcal{P}_L(i \to j)} \widetilde{\omega}_{ij}(w))^2$
(`camera-ready.tex:237`). -/
theorem expected_gcnOp_pow_noise_sq_eq_sum_walks [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) (i : V) :
    ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ =
      ∑ j : V, (∑ w ∈ augWalkFinset G L i j, walkWeightT G w) ^ 2 := by
  rw [expected_matrix_mul_noise_coord_sq hε (gcnOp G ^ L) i]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [gcnOp_pow_eq_sum_augWalkFinset]

/-- Three-way total variance identity for any matrix $P$:
$\|P\|_F^2 = \mathbb{E}[\|P\bm{\varepsilon}\|_2^2] =
\sum_{i \in V} \mathbb{E}[(P\bm{\varepsilon})_i^2]$ (`camera-ready.tex:239`). -/
theorem frob_norm_sq_eq_expected_normSq_eq_sum_coord_sq [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (P : Matrix V V ℝ) :
    ‖P‖ ^ 2 = ∫ ω, ‖WithLp.toLp 2 (P *ᵥ ε ω)‖ ^ 2 ∂μ ∧
      ∫ ω, ‖WithLp.toLp 2 (P *ᵥ ε ω)‖ ^ 2 ∂μ =
        ∑ i : V, ∫ ω, ((P *ᵥ ε ω) i) ^ 2 ∂μ := by
  have h1 := (expected_normSq_matrix_mul_noise hε P).symm
  have h2 : ∫ ω, ‖WithLp.toLp 2 (P *ᵥ ε ω)‖ ^ 2 ∂μ =
      ∑ i : V, ∫ ω, ((P *ᵥ ε ω) i) ^ 2 ∂μ := by
    rw [expected_normSq_matrix_mul_noise hε P, frob_norm_sq_eq_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    exact (expected_matrix_mul_noise_coord_sq hε P i).symm
  exact ⟨h1, h2⟩

/-- Three-way variance identity for GraphSAGE ($P = S^L$):
$\|S^L\|_F^2 = \mathbb{E}[\|S^L\bm{\varepsilon}\|_2^2] =
\sum_{i \in V} \mathbb{E}[(S^L\bm{\varepsilon})_i^2]$ (`camera-ready.tex:239`). -/
theorem graphSageOp_pow_variance_decomp [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) :
    ‖graphSageOp G ^ L‖ ^ 2 =
        ∫ ω, ‖WithLp.toLp 2 ((graphSageOp G ^ L) *ᵥ ε ω)‖ ^ 2 ∂μ ∧
      ∫ ω, ‖WithLp.toLp 2 ((graphSageOp G ^ L) *ᵥ ε ω)‖ ^ 2 ∂μ =
        ∑ i : V, ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ :=
  frob_norm_sq_eq_expected_normSq_eq_sum_coord_sq hε (graphSageOp G ^ L)

/-- Three-way variance identity for GCN ($P = T^L$):
$\|T^L\|_F^2 = \mathbb{E}[\|T^L\bm{\varepsilon}\|_2^2] =
\sum_{i \in V} \mathbb{E}[(T^L\bm{\varepsilon})_i^2]$ (`camera-ready.tex:239`). -/
theorem gcnOp_pow_variance_decomp [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) :
    ‖gcnOp G ^ L‖ ^ 2 =
        ∫ ω, ‖WithLp.toLp 2 ((gcnOp G ^ L) *ᵥ ε ω)‖ ^ 2 ∂μ ∧
      ∫ ω, ‖WithLp.toLp 2 ((gcnOp G ^ L) *ᵥ ε ω)‖ ^ 2 ∂μ =
        ∑ i : V, ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ :=
  frob_norm_sq_eq_expected_normSq_eq_sum_coord_sq hε (gcnOp G ^ L)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Every vertex along an augmented walk of length $L$ starting at $i$ belongs to the $t$-hop
closed ball `G.closedBallFinset i t`. -/
theorem mem_closedBallFinset_of_isAugWalk :
    ∀ {L : ℕ} {i j : V} {w : Fin (L + 1) → V},
      IsAugWalk G i j w → ∀ t : Fin (L + 1), w t ∈ G.closedBallFinset i t.val
  | 0, i, j, w, hw, t => by
    fin_cases t
    simp [hw.start G]
  | L + 1, i, j, w, hw, t => by
    rcases isAugWalk_initWalk G hw with ⟨hinit, huj⟩
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · have hu := mem_closedBallFinset_of_isAugWalk hinit (Fin.last L)
      change w (Fin.last (L + 1)) ∈ G.closedBallFinset i (L + 1)
      rw [hw.finish G]
      exact (mem_closedBallFinset_succ_iff G).mpr ⟨w (Fin.last L).castSucc, hu, huj⟩
    · exact mem_closedBallFinset_of_isAugWalk hinit s

/-- A node $j$ lies in the $L$-hop closed ball $\mathcal{N}^L(i)$ if and only if there exists a
length-$L$ path from $i$ to $j$ in the self-loop augmented graph $\mathcal{G}'$. -/
theorem mem_closedBallFinset_iff_augWalkFinset_nonempty (L : ℕ) (i j : V) :
    j ∈ G.closedBallFinset i L ↔ (augWalkFinset G L i j).Nonempty := by
  constructor
  · intro hj
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    induction L generalizing j with
    | zero =>
      rw [SimpleGraph.closedBallFinset_zero] at hj
      have hij : j = i := mem_singleton.mp hj
      subst hij
      have hmem : (fun _ : Fin 1 ↦ j) ∈ augWalkFinset G 0 j j := by
        rw [mem_augWalkFinset_iff, isAugWalk_zero_iff]
        exact ⟨rfl, rfl⟩
      rw [hne] at hmem
      exact notMem_empty _ hmem
    | succ L ih =>
      rcases (mem_closedBallFinset_succ_iff G).mp hj with ⟨u, hu, huj⟩
      apply ih u hu
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      have hw' : IsAugWalk G i u w := (mem_augWalkFinset_iff G).mp hw
      have hsnoc : snocWalk w j ∈ augWalkFinset G (L + 1) i j :=
        (mem_augWalkFinset_iff G).mpr ((isAugWalk_snocWalk_iff G hw').mpr huj)
      rw [hne] at hsnoc
      exact notMem_empty _ hsnoc
  · rintro ⟨w, hw⟩
    have hw' : IsAugWalk G i j w := (mem_augWalkFinset_iff G).mp hw
    have hlast := mem_closedBallFinset_of_isAugWalk G hw' (Fin.last L)
    simpa [hw'.finish G] using hlast

/-- Total GraphSAGE path weight conservation over all endpoints $j \in V$:
$\sum_{j \in V} \sum_{w \in \mathcal{P}_L(i \to j)} \omega_i(w) = 1$ (`camera-ready.tex:243`). -/
theorem sum_walkWeightS_eq_one (L : ℕ) (i : V) :
    ∑ j : V, ∑ w ∈ augWalkFinset G L i j, walkWeightS G w = 1 := by
  simp_rw [← graphSageOp_pow_eq_sum_augWalkFinset]
  exact sum_graphSageOp_pow_row G L i

/-- Total GraphSAGE path weight conservation restricted to the $L$-hop closed ball
$\mathcal{N}^L(i)$:
$\sum_{j \in \mathcal{N}^L(i)} \sum_{w \in \mathcal{P}_L(i \to j)} \omega_i(w) = 1$
(`camera-ready.tex:244`). -/
theorem sum_walkWeightS_closedBallFinset_eq_one (L : ℕ) (i : V) :
    ∑ j ∈ G.closedBallFinset i L, ∑ w ∈ augWalkFinset G L i j, walkWeightS G w = 1 := by
  simp_rw [← graphSageOp_pow_eq_sum_augWalkFinset]
  exact sum_graphSageOp_pow_closedBallFinset G L i

/-- Cauchy-Schwarz variance lower bound: for any depth $L$ and node $i$, the GraphSAGE variance
contribution at node $i$ is at least $|\mathcal{N}^L(i)|^{-1}$. -/
theorem var_localAvg_le_graphSage_node_var [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) (i : V) :
    ((G.closedBallFinset i L).card : ℝ)⁻¹ ≤
      ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ := by
  rw [expected_matrix_mul_noise_coord_sq hε (graphSageOp G ^ L) i]
  have hpos : (0 : ℝ) < ((G.closedBallFinset i L).card : ℝ) :=
    card_closedBallFinset_cast_pos G L i
  have hcs := sum_mul_sq_le_sq_mul_sq (G.closedBallFinset i L)
    (fun j ↦ (graphSageOp G ^ L) i j) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
  rw [sum_graphSageOp_pow_closedBallFinset G L i, one_pow] at hcs
  have hsub : ∑ j ∈ G.closedBallFinset i L, ((graphSageOp G ^ L) i j) ^ 2 ≤
      ∑ j : V, ((graphSageOp G ^ L) i j) ^ 2 :=
    sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hsub (le_of_lt hpos)
  rw [inv_le_iff_one_le_mul₀' hpos]
  linarith

/-- Variance comparison with the $L$-hop local average estimator:
$\mathrm{Var}(\overline{f}_{L, i}) \le \mathbb{E}[(S^L \bm{\varepsilon})_i^2]$
(`camera-ready.tex:246`). -/
theorem var_localAvgCoord_le_graphSage_node_var [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (L : ℕ) (fStar : V → ℝ) (i : V) :
    Var[fun ω ↦ localAvgCoord G L (responseVec fStar ε ω) i; μ] ≤
      ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ := by
  rw [var_localAvgCoord G hε L fStar i]
  exact var_localAvg_le_graphSage_node_var G hε L i

/-- At depth $L = 1$, the GraphSAGE node variance equals $|\mathcal{N}^1(i)|^{-1} =
(d_i + 1)^{-1}$ (`camera-ready.tex:249`). -/
theorem graphSage_node_var_one_eq_var_localAvg [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (i : V) :
    ∫ ω, (((graphSageOp G ^ 1) *ᵥ ε ω) i) ^ 2 ∂μ =
      ((G.closedBallFinset i 1).card : ℝ)⁻¹ := by
  rw [expected_matrix_mul_noise_coord_sq hε (graphSageOp G ^ 1) i, pow_one,
    card_closedBallFinset_one, Nat.cast_add, Nat.cast_one]
  have hsum : ∑ j : V, (graphSageOp G i j) ^ 2 =
      ∑ _j ∈ G.closedBallFinset i 1, (((G.degree i : ℝ) + 1)⁻¹) ^ 2 := by
    rw [← sum_subset (subset_univ (G.closedBallFinset i 1))]
    · refine sum_congr rfl fun j hj ↦ ?_
      have huj : i = j ∨ G.Adj i j := by
        rw [SimpleGraph.closedBallFinset_one_eq_insert_neighborFinset, mem_insert,
          G.mem_neighborFinset] at hj
        rcases hj with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr hadj
      rw [graphSageOp_apply, augAdjMatrix_apply_ite]
      simp [huj]
    · intro j _ hjnot
      have h0 := graphSageOp_pow_eq_zero_of_not_mem_closedBallFinset G (L := 1) hjnot
      rw [pow_one] at h0
      rw [h0, sq, mul_zero]
  rw [hsum, sum_const, card_closedBallFinset_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sq,
    ← mul_assoc, mul_inv_cancel₀ (deg_add_one_ne_zero G i), one_mul]

/-- At depth $L = 1$, the GraphSAGE node variance equals $\mathrm{Var}(\overline{f}_{1, i})$
(`camera-ready.tex:246-249`). -/
theorem graphSage_node_var_one_eq_var_localAvgCoord [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) (fStar : V → ℝ) (i : V) :
    ∫ ω, (((graphSageOp G ^ 1) *ᵥ ε ω) i) ^ 2 ∂μ =
      Var[fun ω ↦ localAvgCoord G 1 (responseVec fStar ε ω) i; μ] := by
  rw [var_localAvgCoord G hε 1 fStar i]
  exact graphSage_node_var_one_eq_var_localAvg G hε i

/-- Slow variance decay lower bound for GraphSAGE ($S^L$, Proposition 2): if there exists a
length-$L$ path ($L \ge 1$) in $\mathcal{G}'$ from node $i$ of degree $d$ to node $j$ whose
intermediate nodes all have degree at most $3$, then
$\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \ge (d + 1)^{-2} 4^{2 - 2L}$
(`camera-ready.tex:265-270`, `572-583`). -/
theorem prop_tree_structure_slow [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {L : ℕ} (hL : 1 ≤ L)
    {i j : V} {d : ℕ} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) (hdeg_i : G.degree i = d)
    (hdeg_inter : ∀ t : Fin L, t.val ≠ 0 → G.degree (w t.castSucc) ≤ 3) :
    ((d : ℝ) + 1) ^ (-(2 : ℤ)) * (4 : ℝ) ^ (2 - 2 * (L : ℤ)) ≤
      ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ := by
  rw [expected_matrix_mul_noise_coord_sq hε (graphSageOp G ^ L) i]
  have hw_mem : w ∈ augWalkFinset G L i j := (mem_augWalkFinset_iff G).mpr hw
  have hsingle : walkWeightS G w ≤ (graphSageOp G ^ L) i j := by
    rw [graphSageOp_pow_eq_sum_augWalkFinset]
    exact single_le_sum (fun w' _ ↦ walkWeightS_nonneg G w') hw_mem
  have hw_ge :=
    (walkWeightS_ge_of_intermediate_deg_le_three G hL hw hdeg_i hdeg_inter).trans hsingle
  have hsq : (((d : ℝ) + 1)⁻¹ * (4 : ℝ) ^ (1 - (L : ℤ))) ^ 2 ≤
      ((graphSageOp G ^ L) i j) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hw_ge 2
  have hj_le : ((graphSageOp G ^ L) i j) ^ 2 ≤
      ∑ j' : V, ((graphSageOp G ^ L) i j') ^ 2 :=
    single_le_sum (fun j' _ ↦ sq_nonneg _) (mem_univ j)
  refine (le_of_eq ?_).trans (hsq.trans hj_le)
  have hd : (((d : ℝ) + 1)⁻¹) ^ 2 = ((d : ℝ) + 1) ^ (-(2 : ℤ)) := by
    rw [_root_.zpow_neg, zpow_two, inv_pow]
    ring
  have h4 : ((4 : ℝ) ^ (1 - (L : ℤ))) ^ 2 = (4 : ℝ) ^ (2 - 2 * (L : ℤ)) := by
    rw [← zpow_natCast ((4 : ℝ) ^ (1 - (L : ℤ))) 2, ← _root_.zpow_mul]
    congr 1
    omega
  rw [mul_pow, hd, h4]

/-- Walk-based formulation of Proposition 2: for any `SimpleGraph.Walk` `p : G.Walk i j` of
exact length $L \ge 1$ whose intermediate vertices `p.getVert k` ($0 < k < L$) have degree at
most $3$, $\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \ge (d + 1)^{-2} 4^{2 - 2L}$. -/
theorem prop_tree_structure_slow_of_walk [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {L : ℕ} (hL : 1 ≤ L)
    {i j : V} {d : ℕ} (p : G.Walk i j) (hp : p.length = L)
    (hdeg_i : G.degree i = d)
    (hdeg_inter : ∀ k : ℕ, 0 < k → k < L → G.degree (p.getVert k) ≤ 3) :
    ((d : ℝ) + 1) ^ (-(2 : ℤ)) * (4 : ℝ) ^ (2 - 2 * (L : ℤ)) ≤
      ∫ ω, (((graphSageOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ :=
  prop_tree_structure_slow G hε hL (IsAugWalk.of_walk_le p hp.le) hdeg_i
    fun t ht ↦ hdeg_inter t.val (Nat.pos_of_ne_zero ht) t.isLt

/-- Slow variance decay lower bound for GCN ($T^L$, Proposition 2'): if there exists a length-$L$
path ($L \ge 1$) in $\mathcal{G}'$ from node $i$ of degree $d$ to node $j$ whose intermediate nodes
all have degree at most $3$, then
$\mathbb{E}[(T^L \bm{\varepsilon})_i^2] \ge \frac{4^{2 - 2L}}{(d + 1)(d_j + 1)}$
(`camera-ready.tex:621-636`). -/
theorem prop_tree_structure_slow_gcn [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {L : ℕ} (hL : 1 ≤ L)
    {i j : V} {d : ℕ} {w : Fin (L + 1) → V}
    (hw : IsAugWalk G i j w) (hdeg_i : G.degree i = d)
    (hdeg_inter : ∀ t : Fin L, t.val ≠ 0 → G.degree (w t.castSucc) ≤ 3) :
    (4 : ℝ) ^ (2 - 2 * (L : ℤ)) / (((d : ℝ) + 1) * ((G.degree j : ℝ) + 1)) ≤
      ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ := by
  rw [expected_matrix_mul_noise_coord_sq hε (gcnOp G ^ L) i]
  have hw_mem : w ∈ augWalkFinset G L i j := (mem_augWalkFinset_iff G).mpr hw
  have hsingle : walkWeightS G w ≤ (graphSageOp G ^ L) i j := by
    rw [graphSageOp_pow_eq_sum_augWalkFinset]
    exact single_le_sum (fun w' _ ↦ walkWeightS_nonneg G w') hw_mem
  have hw_ge :=
    (walkWeightS_ge_of_intermediate_deg_le_three G hL hw hdeg_i hdeg_inter).trans hsingle
  have hsq : (((d : ℝ) + 1)⁻¹ * (4 : ℝ) ^ (1 - (L : ℤ))) ^ 2 ≤ ((graphSageOp G ^ L) i j) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hw_ge 2
  have hj_le : ((gcnOp G ^ L) i j) ^ 2 ≤ ∑ j' : V, ((gcnOp G ^ L) i j') ^ 2 :=
    single_le_sum (fun j' _ ↦ sq_nonneg _) (mem_univ j)
  refine le_trans ?_ hj_le
  rw [gcnOp_pow_apply, hdeg_i, mul_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt (deg_add_one_pos G j))]
  have hmul := mul_le_mul_of_nonneg_left hsq
    (div_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) (le_of_lt (deg_add_one_pos G j)))
  refine (le_of_eq ?_).trans hmul
  have h4 : ((4 : ℝ) ^ (1 - (L : ℤ))) ^ 2 = (4 : ℝ) ^ (2 - 2 * (L : ℤ)) := by
    rw [← zpow_natCast ((4 : ℝ) ^ (1 - (L : ℤ))) 2, ← _root_.zpow_mul]
    congr 1
    omega
  have hd_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hdj_ne : ((G.degree j : ℝ) + 1) ≠ 0 := deg_add_one_ne_zero G j
  rw [mul_pow, h4]
  field_simp [hd_ne, hdj_ne]

/-- Walk-based formulation of Proposition 2': for any `SimpleGraph.Walk` `p : G.Walk i j` of
exact length $L \ge 1$ whose intermediate vertices `p.getVert k` ($0 < k < L$) have degree at
most $3$,
$\mathbb{E}[(T^L \bm{\varepsilon})_i^2] \ge \frac{4^{2 - 2L}}{(d + 1)(d_j + 1)}$. -/
theorem prop_tree_structure_slow_gcn_of_walk [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → V → ℝ}
    (hε : IsCenteredUnitUncorrelatedNoise μ ε) {L : ℕ} (hL : 1 ≤ L)
    {i j : V} {d : ℕ} (p : G.Walk i j) (hp : p.length = L)
    (hdeg_i : G.degree i = d)
    (hdeg_inter : ∀ k : ℕ, 0 < k → k < L → G.degree (p.getVert k) ≤ 3) :
    (4 : ℝ) ^ (2 - 2 * (L : ℤ)) / (((d : ℝ) + 1) * ((G.degree j : ℝ) + 1)) ≤
      ∫ ω, (((gcnOp G ^ L) *ᵥ ε ω) i) ^ 2 ∂μ :=
  prop_tree_structure_slow_gcn G hε hL (IsAugWalk.of_walk_le p hp.le) hdeg_i
    fun t ht ↦ hdeg_inter t.val (Nat.pos_of_ne_zero ht) t.isLt

end AugmentedWalkSums

end Papers.arxiv_2410_20068
