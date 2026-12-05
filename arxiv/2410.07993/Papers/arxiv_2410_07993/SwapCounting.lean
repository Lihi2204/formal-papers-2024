module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Hollom, "A uniform bound on almost
   colour-balanced perfect matchings in colour-balanced cliques", arXiv:2410.07993,
   https://arxiv.org/abs/2410.07993. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07993.WarmUp
public import Papers.arxiv_2410_07993.Grouping
public import Papers.arxiv_2410_07993.PartialOrder

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Swap-Pair Counting and Bucket Balance

Formalization of Hollom (`arXiv:2410.07993`, `subsec:contradiction`):
matching partner involution (`matchingPartner`, `partnerEdge`), swap-pair transition counts
(`yCount`, `pGroup`, `pCount`, `zDiff`, `xi`), symmetry (`yCount_symm`, `pCount_symm`,
`zDiff_symm`), partial and total sum identities (`eq:y-partial-sum` / `sum_yCount_eq`,
`eq:p-partial-sum` / `sum_pCount_eq`, `eq:y-and-p-sums` / `sum_yCount_total_eq`,
`sum_pCount_total_eq`, `eq:zero-sums` / `sum_xi_eq_zero`, `sum_zDiff_eq_zero`), and the bucket
nonnegativity claim (`claim:positive-z-sums` / `claim_positive_z_sums`). All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07993.matchingPartner`, `matchingPartner_adj`, `matchingPartner_eq`,
  `matchingPartner_involutive`, `matchingPartner_ne`.
- `Papers.arxiv_2410_07993.partnerEdge`, `partnerEdge_val`, `partnerEdge_involutive`,
  `partnerEdge_mem_iff`.
- `Papers.arxiv_2410_07993.edgeGroup`, `edgeGroup_def`.
- `Papers.arxiv_2410_07993.yCount`, `yCount_def`, `yCount_symm`, `pGroup`, `pGroup_def`,
  `pCount`, `pCount_def`, `pCount_symm`, `zDiff`, `zDiff_def`, `zDiff_symm`, `xi`, `xi_def`.
- `Papers.arxiv_2410_07993.sum_pGroup_eq`, `sum_yCount_eq`, `sum_pCount_eq`,
  `sum_yCount_total_eq`, `sum_pCount_total_eq`, `sum_zDiff_eq_zero`, `sum_xi_eq_zero`.
- `Papers.arxiv_2410_07993.claim_positive_z_sums`.

## Source correspondence

Corresponds to `arXiv:2410.07993`, `subsec:contradiction` (`main.tex:383-456`):
- `eq:y-and-p-sums`: `sum_yCount_total_eq`, `sum_pCount_total_eq`.
- `eq:zero-sums`: `sum_zDiff_eq_zero`, `sum_xi_eq_zero`.
- `claim:positive-z-sums`: `claim_positive_z_sums`.
- `eq:y-partial-sum`: `sum_yCount_eq`.
- `eq:p-partial-sum`: `sum_pCount_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07993

open SimpleGraph Finset
open scoped SimpleGraph.EdgeLabeling

/-! ### 1. Matching Partner Map and Partner Edge -/

section PartnerEdge

variable {V : Type*}

/-- Unique matching partner of `v` in a perfect matching `M`. -/
noncomputable def matchingPartner (M : (⊤ : SimpleGraph V).Subgraph)
    (hM : M.IsPerfectMatching) (v : V) : V :=
  ((Subgraph.isPerfectMatching_iff.mp hM) v).choose

/-- Every vertex is `M`-adjacent to its `matchingPartner`. -/
theorem matchingPartner_adj (M : (⊤ : SimpleGraph V).Subgraph) (hM : M.IsPerfectMatching)
    (v : V) : M.Adj v (matchingPartner M hM v) :=
  ((Subgraph.isPerfectMatching_iff.mp hM) v).choose_spec.1

/-- Any `M`-neighbor of `v` coincides with `matchingPartner M hM v`. -/
theorem matchingPartner_eq {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsPerfectMatching)
    {v w : V} (h : M.Adj v w) : matchingPartner M hM v = w :=
  (((Subgraph.isPerfectMatching_iff.mp hM) v).choose_spec.2 w h).symm

/-- `matchingPartner M hM` is an involution. -/
theorem matchingPartner_involutive (M : (⊤ : SimpleGraph V).Subgraph)
    (hM : M.IsPerfectMatching) : Function.Involutive (matchingPartner M hM) :=
  fun v ↦ matchingPartner_eq hM (matchingPartner_adj M hM v).symm

/-- No vertex equals its `matchingPartner`. -/
theorem matchingPartner_ne (M : (⊤ : SimpleGraph V).Subgraph) (hM : M.IsPerfectMatching)
    (v : V) : matchingPartner M hM v ≠ v :=
  (M.adj_sub (matchingPartner_adj M hM v)).symm

/-- Partner edge `s(μ u, μ v)` induced by the matching involution `μ = matchingPartner M hM`. -/
noncomputable def partnerEdge (M : (⊤ : SimpleGraph V).Subgraph) (hM : M.IsPerfectMatching)
    (e : (⊤ : SimpleGraph V).edgeSet) : (⊤ : SimpleGraph V).edgeSet :=
  ⟨Sym2.map (matchingPartner M hM) e.1, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
      change s(matchingPartner M hM u, matchingPartner M hM v) ∈ (⊤ : SimpleGraph V).edgeSet
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h ↦ hs ((matchingPartner_involutive M hM).injective h)⟩

/-- Underlying unordered pair of `partnerEdge M hM e`. -/
theorem partnerEdge_val (M : (⊤ : SimpleGraph V).Subgraph) (hM : M.IsPerfectMatching)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    (partnerEdge M hM e : Sym2 V) = Sym2.map (matchingPartner M hM) (e : Sym2 V) := by rfl

/-- `partnerEdge M hM` is an involution on edges of `(⊤ : SimpleGraph V)`. -/
theorem partnerEdge_involutive (M : (⊤ : SimpleGraph V).Subgraph) (hM : M.IsPerfectMatching) :
    Function.Involutive (partnerEdge M hM) := fun e ↦ by
  apply Subtype.ext
  rw [partnerEdge_val, partnerEdge_val, Sym2.map_map]
  have hcomp : (fun x ↦ matchingPartner M hM (matchingPartner M hM x)) = id :=
    funext (matchingPartner_involutive M hM)
  change Sym2.map (fun x ↦ matchingPartner M hM (matchingPartner M hM x)) e.1 = e.1
  rw [hcomp, Sym2.map_id]; rfl

private lemma partnerEdge_eq_of_mem {M : (⊤ : SimpleGraph V).Subgraph}
    (hM : M.IsPerfectMatching) {e : (⊤ : SimpleGraph V).edgeSet} (he : (e : Sym2 V) ∈ M.edgeSet) :
    (partnerEdge M hM e : Sym2 V) = (e : Sym2 V) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.inductionOn with
  | _ u v =>
    rw [Subgraph.mem_edgeSet] at he
    rw [partnerEdge_val, Sym2.map_mk, matchingPartner_eq hM he,
      matchingPartner_eq hM he.symm, Sym2.eq_swap]

/-- `partnerEdge M hM e` lies in `M.edgeSet` if and only if `e` does. -/
@[simp] theorem partnerEdge_mem_iff (M : (⊤ : SimpleGraph V).Subgraph)
    (hM : M.IsPerfectMatching) (e : (⊤ : SimpleGraph V).edgeSet) :
    (partnerEdge M hM e : Sym2 V) ∈ M.edgeSet ↔ (e : Sym2 V) ∈ M.edgeSet :=
  ⟨fun h ↦ by
    have heq := partnerEdge_eq_of_mem hM h
    rw [partnerEdge_involutive M hM] at heq; rwa [heq],
   fun h ↦ by rwa [partnerEdge_eq_of_mem hM h]⟩

end PartnerEdge

/-! ### 2. Swap-Pair Counts and Symmetry -/

section CountsAndSymmetry

/-- Colour-group index of edge `e` under reindexing `eK` and partition `P`. -/
noncomputable def edgeGroup {V K : Type*} {k : ℕ} (c : TopEdgeLabeling V K) (eK : Fin k ≃ K)
    (P : ColorPartition k) (e : (⊤ : SimpleGraph V).edgeSet) : Fin P.t :=
  P.groupOf (eK.symm (c e))

/-- Definitional expansion of `edgeGroup`. -/
theorem edgeGroup_def {V K : Type*} {k : ℕ} (c : TopEdgeLabeling V K) (eK : Fin k ≃ K)
    (P : ColorPartition k) (e : (⊤ : SimpleGraph V).edgeSet) :
    edgeGroup c eK P e = P.groupOf (eK.symm (c e)) := by rfl

/-- Number `y_{i,j}` of non-matching edges `e` with colour in group `i` whose partner edge has
colour in group `j` (half the number of ordered swap quadruples whose replacement edges land in
groups `(i, j)`). -/
noncomputable def yCount {V K : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k)
    (i j : Fin P.t) : ℕ := by
  classical
  exact #{e : (⊤ : SimpleGraph V).edgeSet |
    (e : Sym2 V) ∉ M.edgeSet ∧ edgeGroup c eK P e = i ∧
      edgeGroup c eK P (partnerEdge M hM e) = j}

/-- Definitional expansion of `yCount`. -/
theorem yCount_def {V K : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t)
    [DecidablePred fun e : (⊤ : SimpleGraph V).edgeSet ↦
      (e : Sym2 V) ∉ M.edgeSet ∧ edgeGroup c eK P e = i ∧
        edgeGroup c eK P (partnerEdge M hM e) = j] :
    yCount c M hM eK P i j =
      #{e : (⊤ : SimpleGraph V).edgeSet |
        (e : Sym2 V) ∉ M.edgeSet ∧ edgeGroup c eK P e = i ∧
          edgeGroup c eK P (partnerEdge M hM e) = j} := by
  classical
  dsimp only [yCount]; congr 1; ext e; simp

/-- Number `p_i` of matching edges in `M` whose colour lies in group `i`. -/
def pGroup {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (eK : Fin k ≃ K) (P : ColorPartition k) (i : Fin P.t) : ℕ :=
  ∑ x ∈ P.groupSet i, c.subgraphEdgeCount M (eK x)

/-- Definitional expansion of `pGroup`. -/
theorem pGroup_def {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (eK : Fin k ≃ K) (P : ColorPartition k) (i : Fin P.t) :
    pGroup c M eK P i = ∑ x ∈ P.groupSet i, c.subgraphEdgeCount M (eK x) := by rfl

/-- Number `p_{i,j}` of ordered swap pairs leaving colour groups `(i, j)`. -/
def pCount {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) : ℕ :=
  if i = j then 2 * pGroup c M eK P i * (pGroup c M eK P i - 1)
  else 2 * pGroup c M eK P i * pGroup c M eK P j

/-- Definitional expansion of `pCount`. -/
theorem pCount_def {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) :
    pCount c M eK P i j =
      if i = j then 2 * pGroup c M eK P i * (pGroup c M eK P i - 1)
      else 2 * pGroup c M eK P i * pGroup c M eK P j := by rfl

/-- Signed net transition count `z_{i,j} = y_{i,j} - p_{i,j}`. -/
noncomputable def zDiff {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k)
    (i j : Fin P.t) : ℤ :=
  (yCount c M hM eK P i j : ℤ) - (pCount c M eK P i j : ℤ)

/-- Definitional expansion of `zDiff`. -/
theorem zDiff_def {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) :
    zDiff c M hM eK P i j = (yCount c M hM eK P i j : ℤ) - (pCount c M eK P i j : ℤ) := by rfl

/-- Row sum `ξ_i = ∑ j, z_{i,j}`. -/
noncomputable def xi {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i : Fin P.t) : ℤ :=
  ∑ j : Fin P.t, zDiff c M hM eK P i j

/-- Definitional expansion of `xi`. -/
theorem xi_def {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i : Fin P.t) :
    xi c M hM eK P i = ∑ j : Fin P.t, zDiff c M hM eK P i j := by rfl

/-- Symmetry `y_{i,j} = y_{j,i}`. -/
theorem yCount_symm {V K : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) :
    yCount c M hM eK P i j = yCount c M hM eK P j i := by
  classical
  rw [yCount_def, yCount_def]
  refine Finset.card_bij (fun e _ ↦ partnerEdge M hM e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ (partnerEdge_involutive M hM).injective h) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [partnerEdge_mem_iff, partnerEdge_involutive M hM]; exact ⟨he.1, he.2.2, he.2.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨partnerEdge M hM e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      partnerEdge_involutive M hM e⟩
    rw [partnerEdge_mem_iff, partnerEdge_involutive M hM]; exact ⟨he.1, he.2.2, he.2.1⟩

/-- Symmetry `p_{i,j} = p_{j,i}`. -/
theorem pCount_symm {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) :
    pCount c M eK P i j = pCount c M eK P j i := by
  rw [pCount_def, pCount_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte]; ring

/-- Symmetry `z_{i,j} = z_{j,i}`. -/
theorem zDiff_symm {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) :
    zDiff c M hM eK P i j = zDiff c M hM eK P j i := by
  rw [zDiff_def, zDiff_def, yCount_symm, pCount_symm]

end CountsAndSymmetry

/-! ### 3. Partial and Total Sums -/

section PartialAndTotalSums

private lemma card_filter_edgeGroup_eq {V K : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : TopEdgeLabeling V K) (eK : Fin k ≃ K) (P : ColorPartition k)
    (p : (⊤ : SimpleGraph V).edgeSet → Prop) [DecidablePred p] (i : Fin P.t)
    [∀ x : Fin k, DecidablePred fun e : (⊤ : SimpleGraph V).edgeSet ↦ p e ∧ c e = eK x] :
    #{e : (⊤ : SimpleGraph V).edgeSet | p e ∧ edgeGroup c eK P e = i} =
      ∑ x ∈ P.groupSet i, #{e : (⊤ : SimpleGraph V).edgeSet | p e ∧ c e = eK x} := by
  classical
  let S : Finset (⊤ : SimpleGraph V).edgeSet :=
    Finset.univ.filter fun e ↦ p e ∧ edgeGroup c eK P e = i
  have hfib : #S = ∑ x ∈ P.groupSet i, #{e ∈ S | eK.symm (c e) = x} :=
    Finset.card_eq_sum_card_fiberwise fun e he ↦ by
      change e ∈ S at he; rw [Finset.mem_filter] at he; exact (P.groupOf_eq_iff _ i).mp he.2.2
  change #S = _
  rw [hfib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  congr 1; ext e; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨hp, _⟩, heq⟩ ↦ ⟨hp, by rw [← heq, Equiv.apply_symm_apply]⟩,
    fun ⟨hp, hc'⟩ ↦ ⟨⟨hp, ?_⟩, by simp [hc']⟩⟩
  rw [edgeGroup_def, P.groupOf_eq_iff, hc', Equiv.symm_apply_apply]; exact hx

private lemma sum_pGroup_eq_card_edgeFinset {V K : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq K] {k : ℕ} (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph)
    [DecidableRel M.Adj] (eK : Fin k ≃ K) (P : ColorPartition k) :
    ∑ i : Fin P.t, pGroup c M eK P i = #M.spanningCoe.edgeFinset := by
  let _ : Fintype K := Fintype.ofEquiv (Fin k) eK
  simp_rw [pGroup_def]
  rw [P.sum_groupSet_eq_sum (fun x ↦ c.subgraphEdgeCount M (eK x)),
    Equiv.sum_comp eK (fun y ↦ c.subgraphEdgeCount M y),
    c.sum_subgraphEdgeCount_eq_card_edgeFinset M]

/-- The group sizes `p_i` in the matching sum to `k * n` when `|V| = 2 * k * n`. -/
theorem sum_pGroup_eq {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k n : ℕ}
    (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (hV : Fintype.card V = 2 * k * n) (eK : Fin k ≃ K)
    (P : ColorPartition k) : ∑ i : Fin P.t, pGroup c M eK P i = k * n := by
  rw [sum_pGroup_eq_card_edgeFinset]
  have hcard := SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM
  rw [hV, mul_assoc] at hcard; omega

private lemma sum_yCount_eq_card_filter {V K : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i : Fin P.t)
    [DecidablePred fun e : (⊤ : SimpleGraph V).edgeSet ↦
      (e : Sym2 V) ∉ M.edgeSet ∧ edgeGroup c eK P e = i] :
    ∑ j : Fin P.t, yCount c M hM eK P i j =
      #{e : (⊤ : SimpleGraph V).edgeSet |
        (e : Sym2 V) ∉ M.edgeSet ∧ edgeGroup c eK P e = i} := by
  classical
  let S : Finset (⊤ : SimpleGraph V).edgeSet :=
    Finset.univ.filter fun e ↦ (e : Sym2 V) ∉ M.edgeSet ∧ edgeGroup c eK P e = i
  have hfib : #S = ∑ j : Fin P.t, #{e ∈ S | edgeGroup c eK P (partnerEdge M hM e) = j} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [yCount_def]; congr 1; ext e
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

/-- Partial row sum for `yCount`: `∑ j, y_{i,j} = |A_i| * n * (2 * n * k - 1) - p_i`. -/
theorem sum_yCount_eq {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    {k n : ℕ} (hk : 1 ≤ k) (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k)
    (i : Fin P.t) :
    ∑ j : Fin P.t, yCount c M hM eK P i j =
      P.groupSize i * n * (2 * n * k - 1) - pGroup c M eK P i := by
  classical
  rw [sum_yCount_eq_card_filter,
    card_filter_edgeGroup_eq c eK P (fun e ↦ (e : Sym2 V) ∉ M.edgeSet) i]
  have hsum_add :
      pGroup c M eK P i +
          ∑ x ∈ P.groupSet i, #{e : (⊤ : SimpleGraph V).edgeSet |
            (e : Sym2 V) ∉ M.edgeSet ∧ c e = eK x} =
        ∑ x ∈ P.groupSet i, c.edgeCount (eK x) := by
    rw [pGroup_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦
      (c.edgeCount_eq_subgraphEdgeCount_add_card_filter M (eK x)).symm
  have hbal : ∀ y : K, c.edgeCount y = n * (2 * n * k - 1) :=
    (TopEdgeLabeling.isColorBalanced_iff_forall_edgeCount_eq c
      (by rw [hV]; ring) hK hk).mp hc
  rw [Finset.sum_congr rfl fun x _ ↦ hbal (eK x), Finset.sum_const, smul_eq_mul,
    ← P.groupSize_def, ← mul_assoc] at hsum_add
  omega

private lemma sum_pCount_eq_of_sum {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    {k : ℕ} (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (eK : Fin k ≃ K) (P : ColorPartition k) (i : Fin P.t) (m : ℕ)
    (hm : ∑ j : Fin P.t, pGroup c M eK P j = m) :
    ∑ j : Fin P.t, pCount c M eK P i j = 2 * pGroup c M eK P i * (m - 1) := by
  by_cases hpi : pGroup c M eK P i = 0
  · simp [pCount_def, hpi]
  · have hpi_pos : 1 ≤ pGroup c M eK P i := Nat.pos_of_ne_zero hpi
    have hm_pos : 1 ≤ m := hpi_pos.trans
      (hm ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hterm : ∀ j : Fin P.t,
        pCount c M eK P i j + (if j = i then 2 * pGroup c M eK P i else 0) =
          2 * pGroup c M eK P i * pGroup c M eK P j := fun j ↦ by
      rw [pCount_def]; by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        rw [show 2 * pGroup c M eK P i * (pGroup c M eK P i - 1) + 2 * pGroup c M eK P i =
          2 * pGroup c M eK P i * (pGroup c M eK P i - 1 + 1) by ring,
          Nat.sub_add_cancel hpi_pos]
      · simp [hij, Ne.symm hij]
    have hsum : (∑ j : Fin P.t, pCount c M eK P i j) + 2 * pGroup c M eK P i =
        2 * pGroup c M eK P i * m := by
      calc (∑ j : Fin P.t, pCount c M eK P i j) + 2 * pGroup c M eK P i
          = ∑ j : Fin P.t,
              (pCount c M eK P i j + if j = i then 2 * pGroup c M eK P i else 0) := by
            simp [Finset.sum_add_distrib]
        _ = 2 * pGroup c M eK P i * m := by
            rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hm]
    have hrhs : 2 * pGroup c M eK P i * m =
        2 * pGroup c M eK P i * (m - 1) + 2 * pGroup c M eK P i := by
      cases m with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega

/-- Partial row sum for `pCount`: `∑ j, p_{i,j} = 2 * p_i * (k * n - 1)`. -/
theorem sum_pCount_eq {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k n : ℕ}
    (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (hV : Fintype.card V = 2 * k * n) (eK : Fin k ≃ K)
    (P : ColorPartition k) (i : Fin P.t) :
    ∑ j : Fin P.t, pCount c M eK P i j = 2 * pGroup c M eK P i * (k * n - 1) :=
  sum_pCount_eq_of_sum c M eK P i (k * n) (sum_pGroup_eq c hM hV eK P)

private lemma sum_yCount_total_eq_of_perfectMatching {V K : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) :
    ∑ i : Fin P.t, ∑ j : Fin P.t, yCount c M hM eK P i j =
      2 * #M.spanningCoe.edgeFinset * (#M.spanningCoe.edgeFinset - 1) := by
  classical
  let m : ℕ := #M.spanningCoe.edgeFinset
  have hsum_i : ∑ i : Fin P.t, ∑ j : Fin P.t, yCount c M hM eK P i j =
      #{e : (⊤ : SimpleGraph V).edgeSet | (e : Sym2 V) ∉ M.edgeSet} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e : (⊤ : SimpleGraph V).edgeSet ↦
      edgeGroup c eK P e) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_yCount_eq_card_filter]; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hpart : #{e : (⊤ : SimpleGraph V).edgeSet | (e : Sym2 V) ∈ M.edgeSet} +
      #{e : (⊤ : SimpleGraph V).edgeSet | (e : Sym2 V) ∉ M.edgeSet} =
      #(⊤ : SimpleGraph V).edgeFinset := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, SimpleGraph.edgeFinset_card]
  have hmem_M : #{e : (⊤ : SimpleGraph V).edgeSet | (e : Sym2 V) ∈ M.edgeSet} = m := by
    refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter] at he; rw [SimpleGraph.mem_edgeFinset]; exact he.2
    · rw [SimpleGraph.mem_edgeFinset] at hs
      exact ⟨⟨s, SimpleGraph.edgeSet_mono M.spanningCoe_le hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  have htop_card : #(⊤ : SimpleGraph V).edgeFinset = Nat.choose (2 * m) 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      ← SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM]
  have harith : Nat.choose (2 * m) 2 - m = 2 * m * (m - 1) := by
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (m + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
      have h1 : m + 1 ≤ (m + 1) * (2 * m + 1) := Nat.le_mul_of_pos_right _ (by omega)
      zify [h1]; simp only [Nat.add_sub_cancel]; ring
  rw [hsum_i]
  exact (show #{e : (⊤ : SimpleGraph V).edgeSet | (e : Sym2 V) ∉ M.edgeSet} =
    Nat.choose (2 * m) 2 - m by omega).trans harith

private lemma sum_pCount_total_eq_of_perfectMatching {V K : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq K] {k : ℕ} (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (eK : Fin k ≃ K) (P : ColorPartition k) :
    ∑ i : Fin P.t, ∑ j : Fin P.t, pCount c M eK P i j =
      2 * #M.spanningCoe.edgeFinset * (#M.spanningCoe.edgeFinset - 1) := by
  have hm := sum_pGroup_eq_card_edgeFinset c M eK P
  calc ∑ i : Fin P.t, ∑ j : Fin P.t, pCount c M eK P i j
      = ∑ i : Fin P.t, 2 * pGroup c M eK P i * (#M.spanningCoe.edgeFinset - 1) :=
        Finset.sum_congr rfl fun i _ ↦
          sum_pCount_eq_of_sum c M eK P i #M.spanningCoe.edgeFinset hm
    _ = 2 * #M.spanningCoe.edgeFinset * (#M.spanningCoe.edgeFinset - 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hm]

/-- Total sum of `yCount`: `∑ i, ∑ j, y_{i,j} = 2 * (k * n) * (k * n - 1)`. -/
theorem sum_yCount_total_eq {V K : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}
    (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (hV : Fintype.card V = 2 * k * n) (eK : Fin k ≃ K)
    (P : ColorPartition k) :
    ∑ i : Fin P.t, ∑ j : Fin P.t, yCount c M hM eK P i j = 2 * (k * n) * (k * n - 1) := by
  have hcard := SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM
  rw [hV, mul_assoc] at hcard
  rw [sum_yCount_total_eq_of_perfectMatching, show #M.spanningCoe.edgeFinset = k * n by omega]

/-- Total sum of `pCount`: `∑ i, ∑ j, p_{i,j} = 2 * (k * n) * (k * n - 1)`. -/
theorem sum_pCount_total_eq {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k n : ℕ}
    (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (hV : Fintype.card V = 2 * k * n) (eK : Fin k ≃ K)
    (P : ColorPartition k) :
    ∑ i : Fin P.t, ∑ j : Fin P.t, pCount c M eK P i j = 2 * (k * n) * (k * n - 1) := by
  have hcard := SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM
  rw [hV, mul_assoc] at hcard
  rw [sum_pCount_total_eq_of_perfectMatching, show #M.spanningCoe.edgeFinset = k * n by omega]

/-- Total sum of `zDiff` vanishes. -/
theorem sum_zDiff_eq_zero {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) :
    ∑ i : Fin P.t, ∑ j : Fin P.t, zDiff c M hM eK P i j = 0 := by
  simp_rw [zDiff_def, Finset.sum_sub_distrib, ← Nat.cast_sum]
  rw [sum_yCount_total_eq_of_perfectMatching c hM eK P,
    sum_pCount_total_eq_of_perfectMatching c eK P, sub_self]

/-- Total sum of `xi` vanishes. -/
theorem sum_xi_eq_zero {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K] {k : ℕ}
    (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) :
    ∑ i : Fin P.t, xi c M hM eK P i = 0 := by
  simp_rw [xi_def]; exact sum_zDiff_eq_zero c hM eK P

end PartialAndTotalSums

/-! ### 4. Double Counting of Swap Quadruples and Bucket Nonnegativity -/

section DoubleCounting

private def swapQuads {V : Type*} [Fintype V] [DecidableEq V]
    (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj] : Finset (V × V × V × V) :=
  Finset.univ.filter fun (u, v, x, y) ↦ M.Adj u v ∧ M.Adj x y ∧ s(u, v) ≠ s(x, y)

private lemma mem_swapQuads_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj] (u v x y : V) :
    (u, v, x, y) ∈ swapQuads M ↔ M.Adj u v ∧ M.Adj x y ∧ s(u, v) ≠ s(x, y) := by
  simp [swapQuads]

private noncomputable def symEdgeGroup {V K : Type*} {k : ℕ} (c : TopEdgeLabeling V K)
    (eK : Fin k ≃ K) (P : ColorPartition k) (s : Sym2 V) : Fin P.t := by
  classical
  exact if h : s ∈ (⊤ : SimpleGraph V).edgeSet then edgeGroup c eK P ⟨s, h⟩ else ⟨0, P.ht⟩

private lemma symEdgeGroup_eq_edgeGroup {V K : Type*} {k : ℕ} (c : TopEdgeLabeling V K)
    (eK : Fin k ≃ K) (P : ColorPartition k) (e : (⊤ : SimpleGraph V).edgeSet) :
    symEdgeGroup c eK P (e : Sym2 V) = edgeGroup c eK P e := by
  classical
  dsimp only [symEdgeGroup]
  split_ifs with h
  · rfl
  · exact absurd e.2 h

private lemma symEdgeGroup_mk {V K : Type*} {k : ℕ} (c : TopEdgeLabeling V K)
    (eK : Fin k ≃ K) (P : ColorPartition k) {u v : V} (huv : u ≠ v) :
    symEdgeGroup c eK P s(u, v) = P.groupOf (eK.symm (c.get u v huv)) := by
  have hm : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet := (SimpleGraph.mem_edgeSet _).mpr huv
  change symEdgeGroup c eK P ((⟨s(u, v), hm⟩ : (⊤ : SimpleGraph V).edgeSet) : Sym2 V) = _
  rw [symEdgeGroup_eq_edgeGroup, edgeGroup_def]; rfl

private noncomputable def oldPair {V K : Type*} {k : ℕ} (c : TopEdgeLabeling V K)
    (eK : Fin k ≃ K) (P : ColorPartition k) (q : V × V × V × V) : Fin P.t × Fin P.t :=
  (symEdgeGroup c eK P s(q.1, q.2.1), symEdgeGroup c eK P s(q.2.2.1, q.2.2.2))

private noncomputable def newPair {V K : Type*} {k : ℕ} (c : TopEdgeLabeling V K)
    (eK : Fin k ≃ K) (P : ColorPartition k) (q : V × V × V × V) : Fin P.t × Fin P.t :=
  (symEdgeGroup c eK P s(q.1, q.2.2.1), symEdgeGroup c eK P s(q.2.1, q.2.2.2))

private lemma card_orderedPairs_eq_two_mul_edgeSet {V : Type*}
    (A : Finset (V × V)) (B : Finset (⊤ : SimpleGraph V).edgeSet)
    (hiff : ∀ u v : V, (u, v) ∈ A ↔
      ∃ h : u ≠ v, (⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr h⟩ :
        (⊤ : SimpleGraph V).edgeSet) ∈ B) :
    #A = 2 * #B := by
  classical
  let B_sym : Finset (Sym2 V) := B.image Subtype.val
  have hfib : #A = ∑ s ∈ B_sym, #{p ∈ A | s(p.1, p.2) = s} :=
    Finset.card_eq_sum_card_fiberwise fun ⟨u, v⟩ huv ↦ by
      obtain ⟨huv_ne, heB⟩ := (hiff u v).mp huv
      exact Finset.mem_image.mpr ⟨⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr huv_ne⟩, heB, rfl⟩
  have hterm : ∀ s ∈ B_sym, #{p ∈ A | s(p.1, p.2) = s} = 2 := fun s hs ↦ by
    obtain ⟨⟨s', hs'⟩, heB, rfl⟩ := Finset.mem_image.mp hs
    induction s' using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := (SimpleGraph.mem_edgeSet _).mp hs'
      have huA : (u, v) ∈ A := (hiff u v).mpr ⟨huv, heB⟩
      have hvA : (v, u) ∈ A := (hiff v u).mpr
        ⟨huv.symm, by simpa only [Sym2.eq_swap] using heB⟩
      have heq : Finset.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) A = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h,
          fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨huA, .inl ⟨rfl, rfl⟩⟩)
            (fun ⟨rfl, rfl⟩ ↦ ⟨hvA, .inr ⟨rfl, rfl⟩⟩)⟩
      rw [heq, Finset.card_pair (fun h ↦ huv (congrArg Prod.fst h))]
  rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    Finset.card_image_of_injective B Subtype.val_injective, mul_comm]

private lemma swapQuads_card_newPair {V K : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) :
    #{q ∈ swapQuads M | newPair c eK P q = (i, j)} = 2 * yCount c M hM eK P i j := by
  classical
  let μ := matchingPartner M hM
  let A : Finset (V × V) := Finset.univ.filter fun p : V × V ↦
    p.1 ≠ p.2 ∧ ¬ M.Adj p.1 p.2 ∧
      symEdgeGroup c eK P s(p.1, p.2) = i ∧ symEdgeGroup c eK P s(μ p.1, μ p.2) = j
  have hA_eq : #A = #{q ∈ swapQuads M | newPair c eK P q = (i, j)} := by
    refine Finset.card_bij (fun p _ ↦ (p.1, μ p.1, p.2, μ p.2)) (fun ⟨u, x⟩ hux ↦ ?_)
      (fun ⟨u₁, x₁⟩ _ ⟨u₂, x₂⟩ _ h ↦ ?_) (fun ⟨u, v, x, y⟩ hq ↦ ?_)
    · change (u, x) ∈ A at hux
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hux
      rcases hux with ⟨hne_ux, hnotM, hi, hj⟩
      have hne_edge : s(u, μ u) ≠ s(x, μ x) := fun heq ↦ by
        have hmem : x ∈ s(u, μ u) := heq ▸ Sym2.mem_mk_left x (μ x)
        rw [Sym2.mem_iff] at hmem
        exact hmem.elim (fun h ↦ hne_ux h.symm) (fun h ↦ hnotM (h ▸ matchingPartner_adj M hM u))
      rw [Finset.mem_filter, mem_swapQuads_iff]
      exact ⟨⟨matchingPartner_adj M hM u, matchingPartner_adj M hM x, hne_edge⟩, Prod.ext hi hj⟩
    · simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2.1
    · rw [Finset.mem_filter, mem_swapQuads_iff] at hq
      rcases hq with ⟨⟨huv, hxy, hne⟩, hnew⟩
      obtain ⟨_, _, hux, _, hvx, _⟩ := uv_xy_pairwise_ne hM huv hxy hne
      have hv : μ u = v := matchingPartner_eq hM huv
      have hy : μ x = y := matchingPartner_eq hM hxy
      have hnotM : ¬ M.Adj u x := fun hadj ↦ hvx (hv ▸ matchingPartner_eq hM hadj)
      have h2 : symEdgeGroup c eK P s(μ u, μ x) = j := by
        simpa only [newPair, hv, hy] using congrArg Prod.snd hnew
      exact ⟨(u, x), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hux, hnotM, congrArg Prod.fst hnew, h2⟩, by simp [hv, hy]⟩
  let B : Finset (⊤ : SimpleGraph V).edgeSet := Finset.univ.filter fun e ↦
    (e : Sym2 V) ∉ M.edgeSet ∧ edgeGroup c eK P e = i ∧
      edgeGroup c eK P (partnerEdge M hM e) = j
  have hB_card : #B = yCount c M hM eK P i j := by rw [yCount_def]
  rw [← hA_eq, ← hB_card]
  refine card_orderedPairs_eq_two_mul_edgeSet A B fun u x ↦ ?_
  simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
  refine ⟨fun ⟨hux, hnotM, hi, hj⟩ ↦ ⟨hux, hnotM, ?_, ?_⟩, fun ⟨hux, hnotM, hi, hj⟩ ↦
    ⟨hux, hnotM, ?_, ?_⟩⟩
  · rwa [← symEdgeGroup_eq_edgeGroup c eK P ⟨s(u, x), _⟩]
  · rw [← symEdgeGroup_eq_edgeGroup c eK P (partnerEdge M hM ⟨s(u, x), _⟩)]; exact hj
  · rwa [symEdgeGroup_eq_edgeGroup c eK P ⟨s(u, x), (SimpleGraph.mem_edgeSet _).mpr hux⟩]
  · rw [← symEdgeGroup_eq_edgeGroup c eK P (partnerEdge M hM ⟨s(u, x), _⟩)] at hj; exact hj

private lemma swapQuads_card_oldPair {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    {k : ℕ} (c : TopEdgeLabeling V K) (M : (⊤ : SimpleGraph V).Subgraph) [DecidableRel M.Adj]
    (eK : Fin k ≃ K) (P : ColorPartition k) (i j : Fin P.t) :
    #{q ∈ swapQuads M | oldPair c eK P q = (i, j)} = 2 * pCount c M eK P i j := by
  classical
  let ordM : Fin P.t → Finset (V × V) := fun r ↦
    Finset.univ.filter fun p ↦ M.Adj p.1 p.2 ∧ symEdgeGroup c eK P s(p.1, p.2) = r
  have hord : ∀ r, #(ordM r) = 2 * pGroup c M eK P r := fun r ↦ by
    let E_r : Finset (⊤ : SimpleGraph V).edgeSet := Finset.univ.filter fun e ↦
      (e : Sym2 V) ∈ M.edgeSet ∧ edgeGroup c eK P e = r
    have hE_r : #E_r = pGroup c M eK P r := by
      rw [card_filter_edgeGroup_eq c eK P (fun e ↦ (e : Sym2 V) ∈ M.edgeSet) r, pGroup_def]
      exact Finset.sum_congr rfl fun x _ ↦
        (c.subgraphEdgeCount_eq_card_filter_edgeSet M (eK x)).symm
    rw [← hE_r]
    refine card_orderedPairs_eq_two_mul_edgeSet (ordM r) E_r fun u v ↦ ?_
    simp only [ordM, E_r, Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
    refine ⟨fun ⟨hadj, hr⟩ ↦ ⟨M.adj_sub hadj, hadj, ?_⟩, fun ⟨huv, hadj, hr⟩ ↦ ⟨hadj, ?_⟩⟩
    · rwa [← symEdgeGroup_eq_edgeGroup c eK P ⟨s(u, v), _⟩]
    · rwa [symEdgeGroup_eq_edgeGroup c eK P ⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr huv⟩]
  let S : Finset (V × V × V × V) := (swapQuads M).filter fun q ↦ oldPair c eK P q = (i, j)
  let P_ij : Finset ((V × V) × (V × V)) :=
    (ordM i ×ˢ ordM j).filter fun p ↦ s(p.1.1, p.1.2) ≠ s(p.2.1, p.2.2)
  have hS_eq : #S = #P_ij := by
    refine Finset.card_bij (fun q _ ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2)))
      (fun ⟨u, v, x, y⟩ hq ↦ ?_) (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h ↦ ?_)
      (fun ⟨⟨u, v⟩, ⟨x, y⟩⟩ hp ↦ ?_)
    · change (u, v, x, y) ∈ S at hq
      simp only [S, Finset.mem_filter, mem_swapQuads_iff] at hq
      rcases hq with ⟨⟨huv, hxy, hne⟩, hold⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, congrArg Prod.fst hold⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, congrArg Prod.snd hold⟩⟩, hne⟩
    · simp only [Prod.mk.injEq] at h
      exact congrArg₂ Prod.mk h.1.1 (congrArg₂ Prod.mk h.1.2 (congrArg₂ Prod.mk h.2.1 h.2.2))
    · change ((u, v), (x, y)) ∈ P_ij at hp
      simp only [P_ij, Finset.mem_filter, Finset.mem_product, ordM, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨⟨huv, hi⟩, ⟨hxy, hj⟩⟩, hne⟩
      exact ⟨(u, v, x, y), Finset.mem_filter.mpr
        ⟨(mem_swapQuads_iff M u v x y).mpr ⟨huv, hxy, hne⟩, Prod.ext hi hj⟩, rfl⟩
  change #S = 2 * pCount c M eK P i j
  rw [hS_eq, pCount_def]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hfib : #P_ij = ∑ p₁ ∈ ordM i, #{p ∈ P_ij | p.1 = p₁} :=
      Finset.card_eq_sum_card_fiberwise fun p hp ↦
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hfib_card : ∀ p₁ ∈ ordM i, #{p ∈ P_ij | p.1 = p₁} = 2 * pGroup c M eK P i - 2 := by
      rintro ⟨u, v⟩ huv
      have huv_mem := huv
      simp only [ordM, Finset.mem_filter, Finset.mem_univ, true_and] at huv_mem
      have hvu_mem : (v, u) ∈ ordM i := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huv_mem.1.symm, by rw [Sym2.eq_swap]; exact huv_mem.2⟩
      have hbij : #{p ∈ P_ij | p.1 = (u, v)} = #(((ordM i).erase (u, v)).erase (v, u)) := by
        refine Finset.card_bij (fun p _ ↦ p.2) (fun ⟨p₁, ⟨x, y⟩⟩ hp ↦ ?_)
          (fun _ ha _ hb h ↦ Prod.ext
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
          (fun ⟨x, y⟩ hp₂ ↦ ?_)
        · simp only [Finset.mem_filter, P_ij, Finset.mem_product] at hp
          rcases hp with ⟨⟨⟨_, hp₂⟩, hne⟩, rfl⟩
          simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, Sym2.eq_iff] at hne ⊢
          exact ⟨fun ⟨h1, h2⟩ ↦ hne (.inr ⟨h2.symm, h1.symm⟩),
            fun ⟨h1, h2⟩ ↦ hne (.inl ⟨h1.symm, h2.symm⟩), hp₂⟩
        · simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq] at hp₂
          refine ⟨((u, v), (x, y)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨huv, hp₂.2.2⟩, fun h ↦ ?_⟩, rfl⟩, rfl⟩
          rw [Sym2.eq_iff] at h
          exact h.elim (fun ⟨h1, h2⟩ ↦ hp₂.2.1 ⟨h1.symm, h2.symm⟩)
            (fun ⟨h1, h2⟩ ↦ hp₂.1 ⟨h2.symm, h1.symm⟩)
      have hne_pair : (v, u) ≠ (u, v) := fun h ↦ M.adj_sub huv_mem.1 (congrArg Prod.fst h).symm
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_pair, hvu_mem⟩),
        Finset.card_erase_of_mem huv, hord i]; omega
    rw [hfib, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, hord i]
    cases pGroup c M eK P i with
    | zero => simp
    | succ p => rw [show 2 * (p + 1) - 2 = 2 * p by omega, Nat.add_sub_cancel]; ring
  · simp only [hij, ↓reduceIte]
    have hP_eq : P_ij = ordM i ×ˢ ordM j :=
      Finset.filter_eq_self.mpr fun ⟨⟨u, v⟩, ⟨x, y⟩⟩ hp heq ↦ by
        simp only [Finset.mem_product, ordM, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hij (by rw [← hp.1.2, heq, hp.2.2])
    rw [hP_eq, Finset.card_product, hord i, hord j]; ring

private lemma card_filter_mem_eq_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (H : Finset β) (g : β → ℕ)
    (hcard : ∀ b, #{a ∈ s | f a = b} = g b) :
    #{a ∈ s | f a ∈ H} = ∑ b ∈ H, g b := by
  rw [Finset.card_eq_sum_card_fiberwise (s := s.filter fun a ↦ f a ∈ H) (t := H) (f := f)
    (fun _ ha ↦ (Finset.mem_filter.mp ha).2)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [← hcard b]; congr 1; ext a; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨ha, _⟩, heq⟩ ↦ ⟨ha, heq⟩, fun ⟨ha, heq⟩ ↦ ⟨⟨ha, heq ▸ hb⟩, heq⟩⟩

/-- Bucket-prefix nonnegativity of `zDiff` (`\label{claim:positive-z-sums}`, `main.tex:L423-429`):
for every `h : ℕ`, the sum of `z_{i,j}` over all `(i, j)` in buckets `< h` is nonnegative. -/
theorem claim_positive_z_sums {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    {k : ℕ} {c : TopEdgeLabeling V K} {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (hno : HasNoContradictingSwap c M) (eK : Fin k ≃ K)
    (P : ColorPartition k) (h : ℕ) :
    0 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin P.t × Fin P.t ↦
        (bucketOf P (fun j ↦ c.subgraphEdgeCount M (eK j)) p).1 < h),
      zDiff c M hM eK P p.1 p.2 := by
  classical
  let m : Fin k → ℕ := fun j ↦ c.subgraphEdgeCount M (eK j)
  let H : Finset (Fin P.t × Fin P.t) := Finset.univ.filter fun p ↦ (bucketOf P m p).1 < h
  change 0 ≤ ∑ p ∈ H, zDiff c M hM eK P p.1 p.2
  have hsub_quad :
      (swapQuads M).filter (fun q ↦ oldPair c eK P q ∈ H) ⊆
        (swapQuads M).filter (fun q ↦ newPair c eK P q ∈ H) := by
    intro ⟨u, v, x, y⟩ hq
    rw [Finset.mem_filter, mem_swapQuads_iff] at hq ⊢
    rcases hq with ⟨⟨huv, hxy, hne⟩, holdH⟩
    obtain ⟨_, _, hux, _, _, hvy⟩ := uv_xy_pairwise_ne hM huv hxy hne
    have hnodown := obs_no_down_arrows c hno eK P huv hxy hne hux hvy
    change ¬ bucketOf P m _ < bucketOf P m _ at hnodown
    simp only [← symEdgeGroup_mk c eK P (M.adj_sub huv),
      ← symEdgeGroup_mk c eK P (M.adj_sub hxy), ← symEdgeGroup_mk c eK P hux,
      ← symEdgeGroup_mk c eK P hvy] at hnodown
    have hle : (bucketOf P m (newPair c eK P (u, v, x, y))).1 ≤
        (bucketOf P m (oldPair c eK P (u, v, x, y))).1 := not_lt.mp hnodown
    rw [Finset.mem_filter] at holdH
    exact ⟨⟨huv, hxy, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans_lt holdH.2⟩⟩
  have hcard_le := Finset.card_le_card hsub_quad
  rw [card_filter_mem_eq_sum (swapQuads M) (oldPair c eK P) H
      (fun p ↦ 2 * pCount c M eK P p.1 p.2) (fun p ↦ swapQuads_card_oldPair c M eK P p.1 p.2),
    card_filter_mem_eq_sum (swapQuads M) (newPair c eK P) H
      (fun p ↦ 2 * yCount c M hM eK P p.1 p.2) (fun p ↦ swapQuads_card_newPair c hM eK P p.1 p.2),
    ← Finset.mul_sum, ← Finset.mul_sum] at hcard_le
  have hint : ((∑ p ∈ H, pCount c M eK P p.1 p.2 : ℕ) : ℤ) ≤
      ((∑ p ∈ H, yCount c M hM eK P p.1 p.2 : ℕ) : ℤ) := Int.ofNat_le.mpr (by omega)
  simp only [zDiff_def, Finset.sum_sub_distrib, ← Nat.cast_sum]; omega

end DoubleCounting

end Papers.arxiv_2410_07993
