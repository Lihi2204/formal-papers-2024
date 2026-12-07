module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maidoun Mortada, Olivier Togni, "Further
   results and questions on S-packing coloring of subcubic graphs", arXiv:2407.07424,
   https://arxiv.org/abs/2407.07424, DOI: https://doi.org/10.1016/j.disc.2024.114376. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07424.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Rat.Defs

/-!
# `(1, 1, 3, 3)`-Packing Coloring of `1`-Saturated Subcubic Graphs

This module formalizes Section 2 of Maidoun Mortada and Olivier Togni, *Further Results and
Questions on $S$-Packing Coloring of Subcubic Graphs* (`arXiv:2407.07424`, *Discrete
Mathematics*, 2025), proving Theorem 1: every finite `1`-saturated subcubic
graph is `(1, 1, 3, 3)`-packing colorable.

## Main declarations

* **Weighted independent sets and maximal paths**: `vertexWeight20`, `phiWeight20`, `phiWeight`,
  `IsMaxWeightIndepSet`, `IsBadTwo`, `IsWeakBadThree`, `IsMidBadThree`, `IsBadVertex`,
  `thetaCount`, `IsOptimalIndepSet`.
* **Fathers, siblings, and Claim 2 counterexample + repair**: `IsFather`, `AreSiblings`,
  `IsBadSibling`, `errata_claim12_counterexample`, `midBadThree_no_badSibling`,
  `badTwo_badSibling_adj_of_ne`, `badTwo_at_most_one_nonadj_badSibling`,
  `weakBadThree_badSiblings_adj`.
* **Claim 1**: `claim11_no_adj_three_vertices_in_compl` (Claims 3–5 and Theorem 1 are formalized in
  `OneSaturatedClaims13to15` and `OneSaturated1133`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.07424`, Section 2):

* Claim 1 (line 270): `claim11_no_adj_three_vertices_in_compl`.
* Claim 2 (line 327): `errata_claim12_counterexample`, `midBadThree_no_badSibling`,
  `badTwo_badSibling_adj_of_ne`, `badTwo_at_most_one_nonadj_badSibling`,
  `weakBadThree_badSiblings_adj`.

## Formalization Notes

In `main.tex`, Section 2, Claim 2 (lines 327–340),
the statement asserts that every weak bad `3`-vertex has at most one bad sibling; in the proof
(lines 338–339), the set $S' = (S \setminus (N(v) \cup N(w))) \cup \{u, v, w\}$ is assumed
independent, which fails when two bad siblings $v, w$ of a weak bad `3`-vertex $u$ are adjacent.
`errata_claim12_counterexample` constructs the `6`-vertex `1`-saturated subcubic graph
`errataClaim12Graph` (`Fin 6`) and optimal independent set `{1, 2}` where the weak bad
`3`-vertex `0` has two adjacent bad siblings `4` and `5`. `weakBadThree_badSiblings_adj` proves
the sharp repair: any two distinct bad siblings of a weak bad `3`-vertex are adjacent (forming
a $\mathcal{P}_1$ path), so every bad set still contains at most one sibling of any vertex.
-/

public section

namespace Papers.arxiv_2407_07424

open SimpleGraph

/-! ### 1. Weight Function `φ(T)`, Maximal Paths in `G[V \ S]`, and `θ(T)` -/

section WeightAndPaths

variable {V : Type*}

/-- Integer-scaled (`20 × φ`) vertex weight in `arXiv:2407.07424` Section 2: `20` for a
`3`-vertex adjacent to a `3`-vertex (`X₁`), `14` (`20 × 0.7`) for a `3`-vertex with no
`3`-vertex neighbor (`X₀`), `7` (`20 × 0.35`) for a `2`-vertex (`Y`), and `0` otherwise. -/
noncomputable def vertexWeight20 (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact if IsKVertex G 3 v then
    if ∃ w : V, G.Adj v w ∧ IsKVertex G 3 w then 20 else 14
  else if IsKVertex G 2 v then 7 else 0

/-- Scaled weight `20 * φ(T)` of a finite vertex subset `T : Finset V`. -/
@[expose] noncomputable def phiWeight20 (G : SimpleGraph V) (T : Finset V) : ℕ :=
  ∑ v ∈ T, vertexWeight20 G v

/-- Unfolding lemma for `phiWeight20`. -/
lemma phiWeight20_def (G : SimpleGraph V) (T : Finset V) :
    phiWeight20 G T = ∑ v ∈ T, vertexWeight20 G v := rfl

/-- Rational weight `φ(T) = |X₁(T)| + 0.7 |X₀(T)| + 0.35 |Y(T)|` of a finite vertex subset `T`. -/
@[expose] noncomputable def phiWeight (G : SimpleGraph V) (T : Finset V) : ℚ :=
  (phiWeight20 G T : ℚ) / 20

/-- An independent set `S : Finset V` has maximum `φ`-weight among all independent finsets. -/
@[expose] def IsMaxWeightIndepSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧
    ∀ T : Finset V, G.IsIndepSet (T : Set V) → phiWeight20 G T ≤ phiWeight20 G S

/-- Set of neighbors of `u` outside `S` in a finite vertex type. -/
noncomputable def complNbrs [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact G.neighborFinset u \ S

/-- Set of neighbors of `u` inside `S` in a finite vertex type. -/
noncomputable def inNbrs [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact G.neighborFinset u ∩ S

/-- A *bad `2`-vertex* in `G[V \ S]`: a `2`-vertex outside `S` with exactly one neighbor outside
`S` (equivalently, lying on a maximal path of type $\mathcal{P}_1$, $\mathcal{P}_2$, or
$\mathcal{P}_3$). -/
@[expose] def IsBadTwo [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : Prop :=
  u ∉ S ∧ IsKVertex G 2 u ∧ (complNbrs G S u).card = 1

/-- A *weak bad `3`-vertex* in `G[V \ S]`: a `3`-vertex outside `S` with exactly one neighbor
outside `S` (equivalently, the degree-`3` endpoint of a maximal path of type $\mathcal{P}_2$). -/
@[expose] def IsWeakBadThree [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : Prop :=
  u ∉ S ∧ IsKVertex G 3 u ∧ (complNbrs G S u).card = 1

/-- A *mid bad `3`-vertex* in `G[V \ S]`: a `3`-vertex outside `S` with two neighbors outside `S`
(equivalently, the interior degree-`3` vertex of a maximal path of type $\mathcal{P}_3$). -/
@[expose] def IsMidBadThree [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : Prop :=
  u ∉ S ∧ IsKVertex G 3 u ∧ (complNbrs G S u).card = 2

/-- A *bad vertex* in `G[V \ S]`: a bad `2`-vertex, weak bad `3`-vertex, or mid bad `3`-vertex. -/
@[expose] def IsBadVertex [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : Prop :=
  IsBadTwo G S u ∨ IsWeakBadThree G S u ∨ IsMidBadThree G S u

/-- The parameter `θ(T)` counting the number of maximal paths of type $\mathcal{P}_2$ in
`G[V \ T]`, equal to the number of weak bad `3`-vertices outside `T`. -/
noncomputable def thetaCount [Fintype V] (G : SimpleGraph V) (T : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u ↦ IsWeakBadThree G T u).card

/-- Unfolding lemma for `thetaCount`. -/
lemma thetaCount_def [Fintype V] (G : SimpleGraph V) (T : Finset V)
    [DecidablePred fun u ↦ IsWeakBadThree G T u] :
    thetaCount G T = (Finset.univ.filter fun u ↦ IsWeakBadThree G T u).card := by
  unfold thetaCount
  convert rfl

/-- A maximum-weight independent set `S` minimizing `θ(S)` among all maximum-weight independent
sets. -/
@[expose] def IsOptimalIndepSet [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsMaxWeightIndepSet G S ∧
    ∀ T : Finset V, IsMaxWeightIndepSet G T → thetaCount G S ≤ thetaCount G T

/-- Vertex `x ∈ S` is a *father* of `u ∉ S` if `G.Adj x u`. -/
@[expose] def IsFather (G : SimpleGraph V) (S : Finset V) (x u : V) : Prop :=
  x ∈ S ∧ u ∉ S ∧ G.Adj x u

/-- Two distinct non-adjacent vertices `u, v ∉ S` are *siblings* if they share a common father
`x ∈ S`. -/
@[expose] def AreSiblings (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  u ∉ S ∧ v ∉ S ∧ u ≠ v ∧ ¬ G.Adj u v ∧ ∃ x : V, IsFather G S x u ∧ IsFather G S x v

/-- Vertex `v` is a *bad sibling* of `u` if `u` and `v` are siblings and `v` is a bad vertex. -/
@[expose] def IsBadSibling [Fintype V] (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  AreSiblings G S u v ∧ IsBadVertex G S v

end WeightAndPaths

/-! ### 2. Claim 2 Counterexample (`errataClaim12Graph` on `Fin 6`) -/

section ErrataCounterexample

/-- The independent set `{1, 2}` in the `6`-vertex `1`-saturated subcubic graph
`errataClaim12Graph` (`Fin 6`). -/
@[expose] def errataClaim12IndepSet : Finset (Fin 6) := {1, 2}

private instance instDecidableRelErrataGraph : DecidableRel errataClaim12Graph.Adj :=
  fun u v ↦ by rw [errataClaim12Graph_def]; infer_instance

private lemma errataClaim12Graph_isSaturated : IsSaturatedSubcubic errataClaim12Graph 1 := by
  rw [isSaturatedSubcubic_def]
  refine ⟨fun v ↦ ⟨Set.toFinite _, ?_⟩, fun v hv ↦ ?_⟩
  · rw [ncard_neighborSet]
    fin_cases v <;> decide
  · rw [isKVertex_iff_degree_eq] at hv
    have hset : {w : Fin 6 | errataClaim12Graph.Adj v w ∧ IsKVertex errataClaim12Graph 3 w} =
        ((Finset.univ.filter fun w : Fin 6 ↦
          errataClaim12Graph.Adj v w ∧ errataClaim12Graph.degree w = 3) : Set (Fin 6)) := by
      ext w
      simp [isKVertex_iff_degree_eq]
    rw [hset, Set.ncard_coe_finset]
    fin_cases v <;> simp at hv <;> decide

private lemma errataClaim12Graph_vertexWeight20 (v : Fin 6) :
    vertexWeight20 errataClaim12Graph v =
      if v = 0 ∨ v = 1 then 20 else 7 := by
  simp only [vertexWeight20, isKVertex_iff_degree_eq]
  fin_cases v <;> decide

private lemma errataClaim12IndepSet_isIndep :
    errataClaim12Graph.IsIndepSet (errataClaim12IndepSet : Set (Fin 6)) := by
  intro u hu v hv huv
  simp only [errataClaim12IndepSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact absurd rfl huv | decide

private lemma errataClaim12IndepSet_phiWeight20 :
    phiWeight20 errataClaim12Graph errataClaim12IndepSet = 27 := by
  simp only [phiWeight20, errataClaim12IndepSet, errataClaim12Graph_vertexWeight20]
  decide

private lemma errataClaim12Graph_phiWeight20_le (T : Finset (Fin 6))
    (hT : errataClaim12Graph.IsIndepSet (T : Set (Fin 6))) :
    phiWeight20 errataClaim12Graph T ≤ 27 := by
  simp only [phiWeight20, errataClaim12Graph_vertexWeight20]
  have hsum : ∑ v ∈ T, (if v = (0 : Fin 6) ∨ v = 1 then 20 else 7) =
      ∑ v ∈ Finset.univ, if v ∈ T then (if v = (0 : Fin 6) ∨ v = 1 then 20 else 7) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext v; simp
  rw [hsum, Fin.sum_univ_six]
  have h01 : ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T) := fun ⟨h0, h1⟩ ↦
    hT h0 h1 (by decide) (by decide)
  have h02 : ¬ ((0 : Fin 6) ∈ T ∧ (2 : Fin 6) ∈ T) := fun ⟨h0, h2⟩ ↦
    hT h0 h2 (by decide) (by decide)
  have h03 : ¬ ((0 : Fin 6) ∈ T ∧ (3 : Fin 6) ∈ T) := fun ⟨h0, h3⟩ ↦
    hT h0 h3 (by decide) (by decide)
  have h23 : ¬ ((2 : Fin 6) ∈ T ∧ (3 : Fin 6) ∈ T) := fun ⟨h2, h3⟩ ↦
    hT h2 h3 (by decide) (by decide)
  have h14 : ¬ ((1 : Fin 6) ∈ T ∧ (4 : Fin 6) ∈ T) := fun ⟨h1, h4⟩ ↦
    hT h1 h4 (by decide) (by decide)
  have h15 : ¬ ((1 : Fin 6) ∈ T ∧ (5 : Fin 6) ∈ T) := fun ⟨h1, h5⟩ ↦
    hT h1 h5 (by decide) (by decide)
  have h45 : ¬ ((4 : Fin 6) ∈ T ∧ (5 : Fin 6) ∈ T) := fun ⟨h4, h5⟩ ↦
    hT h4 h5 (by decide) (by decide)
  by_cases h0 : (0 : Fin 6) ∈ T <;> by_cases h1 : (1 : Fin 6) ∈ T <;>
    by_cases h2 : (2 : Fin 6) ∈ T <;> by_cases h3 : (3 : Fin 6) ∈ T <;>
    by_cases h4 : (4 : Fin 6) ∈ T <;> by_cases h5 : (5 : Fin 6) ∈ T <;>
    simp_all

private lemma errataClaim12IndepSet_isMaxWeight :
    IsMaxWeightIndepSet errataClaim12Graph errataClaim12IndepSet :=
  ⟨errataClaim12IndepSet_isIndep, fun T hT ↦
    errataClaim12IndepSet_phiWeight20 ▸ errataClaim12Graph_phiWeight20_le T hT⟩

private lemma errataClaim12IndepSet_thetaCount :
    thetaCount errataClaim12Graph errataClaim12IndepSet = 1 := by
  classical
  have hset : (Finset.univ.filter fun u : Fin 6 ↦
      IsWeakBadThree errataClaim12Graph errataClaim12IndepSet u) = {0} := by
    ext u
    have hiff : IsWeakBadThree errataClaim12Graph errataClaim12IndepSet u ↔
        u ∉ errataClaim12IndepSet ∧ errataClaim12Graph.degree u = 3 ∧
          ((errataClaim12Graph.neighborFinset u).filter (· ∉ errataClaim12IndepSet)).card = 1 := by
      simp only [IsWeakBadThree, isKVertex_iff_degree_eq, complNbrs, Finset.sdiff_eq_filter]
      convert Iff.rfl
    rw [Finset.mem_filter, Finset.mem_singleton, hiff]
    fin_cases u <;> decide
  have htheta : thetaCount errataClaim12Graph errataClaim12IndepSet =
      (Finset.univ.filter fun u : Fin 6 ↦
        IsWeakBadThree errataClaim12Graph errataClaim12IndepSet u).card := by
    simp only [thetaCount]
  rw [htheta, hset, Finset.card_singleton]

private lemma errataClaim12IndepSet_isOptimal :
    IsOptimalIndepSet errataClaim12Graph errataClaim12IndepSet := by
  refine ⟨errataClaim12IndepSet_isMaxWeight, fun T hT ↦ ?_⟩
  rw [errataClaim12IndepSet_thetaCount]
  have hphi : phiWeight20 errataClaim12Graph T = 27 :=
    le_antisymm (errataClaim12Graph_phiWeight20_le T hT.1)
      (errataClaim12IndepSet_phiWeight20 ▸ hT.2 errataClaim12IndepSet errataClaim12IndepSet_isIndep)
  simp only [phiWeight20, errataClaim12Graph_vertexWeight20] at hphi
  have hsum : ∑ v ∈ T, (if v = (0 : Fin 6) ∨ v = 1 then 20 else 7) =
      ∑ v ∈ Finset.univ, if v ∈ T then (if v = (0 : Fin 6) ∨ v = 1 then 20 else 7) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext v; simp
  rw [hsum, Fin.sum_univ_six] at hphi
  have h01 : ¬ ((0 : Fin 6) ∈ T ∧ (1 : Fin 6) ∈ T) := fun ⟨h0, h1⟩ ↦
    hT.1 h0 h1 (by decide) (by decide)
  have h02 : ¬ ((0 : Fin 6) ∈ T ∧ (2 : Fin 6) ∈ T) := fun ⟨h0, h2⟩ ↦
    hT.1 h0 h2 (by decide) (by decide)
  have h03 : ¬ ((0 : Fin 6) ∈ T ∧ (3 : Fin 6) ∈ T) := fun ⟨h0, h3⟩ ↦
    hT.1 h0 h3 (by decide) (by decide)
  have h23 : ¬ ((2 : Fin 6) ∈ T ∧ (3 : Fin 6) ∈ T) := fun ⟨h2, h3⟩ ↦
    hT.1 h2 h3 (by decide) (by decide)
  have h14 : ¬ ((1 : Fin 6) ∈ T ∧ (4 : Fin 6) ∈ T) := fun ⟨h1, h4⟩ ↦
    hT.1 h1 h4 (by decide) (by decide)
  have h15 : ¬ ((1 : Fin 6) ∈ T ∧ (5 : Fin 6) ∈ T) := fun ⟨h1, h5⟩ ↦
    hT.1 h1 h5 (by decide) (by decide)
  have h45 : ¬ ((4 : Fin 6) ∈ T ∧ (5 : Fin 6) ∈ T) := fun ⟨h4, h5⟩ ↦
    hT.1 h4 h5 (by decide) (by decide)
  classical
  by_cases h0 : (0 : Fin 6) ∈ T
  · have h1 : (1 : Fin 6) ∉ T := fun h ↦ h01 ⟨h0, h⟩
    have h2 : (2 : Fin 6) ∉ T := fun h ↦ h02 ⟨h0, h⟩
    have h3 : (3 : Fin 6) ∉ T := fun h ↦ h03 ⟨h0, h⟩
    have hwb1 : IsWeakBadThree errataClaim12Graph T 1 := by
      refine ⟨h1, isKVertex_iff_degree_eq.mpr (by decide), ?_⟩
      have hsub : complNbrs errataClaim12Graph T 1 =
          ({0, 4, 5} : Finset (Fin 6)).filter (· ∉ T) := by
        ext w
        have hmem : errataClaim12Graph.Adj 1 w ↔ w = 0 ∨ w = 4 ∨ w = 5 := by
          fin_cases w <;> decide
        simp [complNbrs, hmem]
      rw [hsub, Finset.card_filter,
        Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
        Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
        Finset.sum_singleton]
      clear hsub
      by_cases h4 : (4 : Fin 6) ∈ T <;> by_cases h5 : (5 : Fin 6) ∈ T <;> simp_all
    have hmem : (1 : Fin 6) ∈ Finset.univ.filter fun u ↦ IsWeakBadThree errataClaim12Graph T u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb1⟩
    rw [thetaCount]
    exact Finset.card_pos.mpr ⟨1, hmem⟩
  · by_cases h1 : (1 : Fin 6) ∈ T
    · have h4 : (4 : Fin 6) ∉ T := fun h ↦ h14 ⟨h1, h⟩
      have h5 : (5 : Fin 6) ∉ T := fun h ↦ h15 ⟨h1, h⟩
      have hwb0 : IsWeakBadThree errataClaim12Graph T 0 := by
        refine ⟨h0, isKVertex_iff_degree_eq.mpr (by decide), ?_⟩
        have hsub : complNbrs errataClaim12Graph T 0 =
            ({1, 2, 3} : Finset (Fin 6)).filter (· ∉ T) := by
          ext w
          have hmem : errataClaim12Graph.Adj 0 w ↔ w = 1 ∨ w = 2 ∨ w = 3 := by
            fin_cases w <;> decide
          simp [complNbrs, hmem]
        rw [hsub, Finset.card_filter,
          Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3} : Finset (Fin 6))),
          Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3} : Finset (Fin 6))),
          Finset.sum_singleton]
        clear hsub
        by_cases h2 : (2 : Fin 6) ∈ T <;> by_cases h3 : (3 : Fin 6) ∈ T <;> simp_all
      have hmem : (0 : Fin 6) ∈ Finset.univ.filter fun u ↦ IsWeakBadThree errataClaim12Graph T u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb0⟩
      rw [thetaCount]
      exact Finset.card_pos.mpr ⟨0, hmem⟩
    · by_cases h2 : (2 : Fin 6) ∈ T <;> by_cases h3 : (3 : Fin 6) ∈ T <;>
        by_cases h4 : (4 : Fin 6) ∈ T <;> by_cases h5 : (5 : Fin 6) ∈ T <;>
        simp_all

/-- **Counterexample to Claim 1.2 of `arXiv:2407.07424`**:
`errataClaim12Graph` (`Fin 6`) is a connected `1`-saturated subcubic graph with minimum degree `2`,
and `errataClaim12IndepSet = {1, 2}` maximizes `φ` and minimizes `θ` among `φ`-maximizers,
yet vertex `0` is a weak bad `3`-vertex having two distinct bad siblings `4` and `5` (which are
adjacent to each other). -/
theorem errata_claim12_counterexample :
    IsSaturatedSubcubic errataClaim12Graph 1 ∧
    errataClaim12Graph.Connected ∧
    (∀ v : Fin 6, 2 ≤ (errataClaim12Graph.neighborSet v).ncard) ∧
    IsOptimalIndepSet errataClaim12Graph errataClaim12IndepSet ∧
    IsWeakBadThree errataClaim12Graph errataClaim12IndepSet 0 ∧
    IsBadSibling errataClaim12Graph errataClaim12IndepSet 0 4 ∧
    IsBadSibling errataClaim12Graph errataClaim12IndepSet 0 5 ∧
    (4 : Fin 6) ≠ 5 ∧
    errataClaim12Graph.Adj 4 5 := by
  refine ⟨errataClaim12Graph_isSaturated, ?_, ?_,
    errataClaim12IndepSet_isOptimal, ?_, ?_, ?_, by decide, by decide⟩
  · refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ w : Fin 6, errataClaim12Graph.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : errataClaim12Graph.Adj 0 1)).trans
          (Adj.reachable (by decide : errataClaim12Graph.Adj 1 4))
      · exact (Adj.reachable (by decide : errataClaim12Graph.Adj 0 1)).trans
          (Adj.reachable (by decide : errataClaim12Graph.Adj 1 5))
    exact (h0 u).symm.trans (h0 v)
  · intro v
    rw [ncard_neighborSet]
    fin_cases v <;> decide
  · refine ⟨by decide, isKVertex_iff_degree_eq.mpr (by decide), ?_⟩
    have hsub : complNbrs errataClaim12Graph errataClaim12IndepSet 0 =
        ({1, 2, 3} : Finset (Fin 6)).filter (· ∉ errataClaim12IndepSet) := by
      ext w
      have hmem : errataClaim12Graph.Adj 0 w ↔ w = 1 ∨ w = 2 ∨ w = 3 := by fin_cases w <;> decide
      simp [complNbrs, hmem]
    rw [hsub]; decide
  · refine ⟨⟨by decide, by decide, by decide, by decide, 1,
        by simp only [IsFather, errataClaim12IndepSet]; decide,
        by simp only [IsFather, errataClaim12IndepSet]; decide⟩,
      Or.inl ⟨by decide, isKVertex_iff_degree_eq.mpr (by decide), ?_⟩⟩
    have hsub : complNbrs errataClaim12Graph errataClaim12IndepSet 4 =
        ({1, 5} : Finset (Fin 6)).filter (· ∉ errataClaim12IndepSet) := by
      ext w
      have hmem : errataClaim12Graph.Adj 4 w ↔ w = 1 ∨ w = 5 := by fin_cases w <;> decide
      simp [complNbrs, hmem]
    rw [hsub]; decide
  · refine ⟨⟨by decide, by decide, by decide, by decide, 1,
        by simp only [IsFather, errataClaim12IndepSet]; decide,
        by simp only [IsFather, errataClaim12IndepSet]; decide⟩,
      Or.inl ⟨by decide, isKVertex_iff_degree_eq.mpr (by decide), ?_⟩⟩
    have hsub : complNbrs errataClaim12Graph errataClaim12IndepSet 5 =
        ({1, 4} : Finset (Fin 6)).filter (· ∉ errataClaim12IndepSet) := by
      ext w
      have hmem : errataClaim12Graph.Adj 5 w ↔ w = 1 ∨ w = 4 := by fin_cases w <;> decide
      simp [complNbrs, hmem]
    rw [hsub]; decide

end ErrataCounterexample

/-! ### 3. Structural Properties of Maximum-Weight Independent Sets and Claim 1.1 -/

section MaxWeightStructure

variable {V : Type*}

/-- Membership characterization for `complNbrs G S u`. -/
theorem mem_complNbrs [Fintype V] (G : SimpleGraph V) (S : Finset V) (u w : V) :
    w ∈ complNbrs G S u ↔ G.Adj u w ∧ w ∉ S := by
  classical
  simp [complNbrs]

/-- Membership characterization for `inNbrs G S u`. -/
theorem mem_inNbrs [Fintype V] (G : SimpleGraph V) (S : Finset V) (u w : V) :
    w ∈ inNbrs G S u ↔ G.Adj u w ∧ w ∈ S := by
  classical
  simp [inNbrs]

/-- Degree partition identity `(inNbrs G S u).card + (complNbrs G S u).card = G.degree u`. -/
theorem inNbrs_card_add_complNbrs_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) :
    (inNbrs G S u).card + (complNbrs G S u).card = G.degree u := by
  classical
  have hunion : inNbrs G S u ∪ complNbrs G S u = G.neighborFinset u := by
    ext w
    simp only [Finset.mem_union, mem_inNbrs, mem_complNbrs, mem_neighborFinset]
    tauto
  have hdisj : Disjoint (inNbrs G S u) (complNbrs G S u) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact ((mem_complNbrs G S u w).mp hw2).2 ((mem_inNbrs G S u w).mp hw1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree]

/-- Uniform upper bound `vertexWeight20 G v ≤ 20`. -/
theorem vertexWeight20_le_twenty (G : SimpleGraph V) (v : V) :
    vertexWeight20 G v ≤ 20 := by
  simp only [vertexWeight20]
  split_ifs <;> omega

/-- A `3`-vertex adjacent to a `3`-vertex has scaled weight `20`. -/
theorem vertexWeight20_eq_twenty_of_adj_three {G : SimpleGraph V} {u v : V}
    (hu : IsKVertex G 3 u) (hv : IsKVertex G 3 v) (hadj : G.Adj u v) :
    vertexWeight20 G u = 20 := by
  simp only [vertexWeight20, hu, ↓reduceIte, ite_eq_left_iff]
  exact fun h ↦ absurd ⟨v, hadj, hv⟩ h

/-- Any `3`-vertex has scaled weight at least `14`. -/
theorem vertexWeight20_ge_fourteen_of_three {G : SimpleGraph V} {u : V}
    (hu : IsKVertex G 3 u) :
    14 ≤ vertexWeight20 G u := by
  simp only [vertexWeight20, hu, ↓reduceIte]
  split_ifs <;> omega

/-- Any `2`-vertex has scaled weight `7`. -/
theorem vertexWeight20_eq_seven_of_two {G : SimpleGraph V} {u : V}
    (hu : IsKVertex G 2 u) :
    vertexWeight20 G u = 7 := by
  have hnot3 : ¬ IsKVertex G 3 u := fun h3 ↦ by
    have h23 : (2 : ℕ) = 3 := hu.2.symm.trans h3.2
    omega
  simp only [vertexWeight20, hnot3, hu, ↓reduceIte]

private lemma vertexWeight20_ge_seven_of_min_deg_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v) (u : V) :
    7 ≤ vertexWeight20 G u := by
  have hle : G.degree u ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) u
  have hge : 2 ≤ G.degree u := hmin u
  have hcases : G.degree u = 2 ∨ G.degree u = 3 := by omega
  rcases hcases with h2 | h3
  · rw [vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr h2)]
  · exact (by omega : 7 ≤ 14).trans
      (vertexWeight20_ge_fourteen_of_three (isKVertex_iff_degree_eq.mpr h3))

/-- In a `1`-saturated subcubic graph with `δ ≥ 2`, two `3`-neighbors of a `3`-vertex
coincide. -/
theorem unique_three_neighbor_of_one_saturated {G : SimpleGraph V}
    (hG : IsSaturatedSubcubic G 1) {u v w : V}
    (hu : IsKVertex G 3 u) (hv : IsKVertex G 3 v) (hw : IsKVertex G 3 w)
    (huv : G.Adj u v) (huw : G.Adj u w) :
    v = w := by
  by_contra hne
  have hsub : ({v, w} : Set V) ⊆ {x : V | G.Adj u x ∧ IsKVertex G 3 x} := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨huv, hv⟩
    · exact ⟨huw, hw⟩
  have hfin : {x : V | G.Adj u x ∧ IsKVertex G 3 x}.Finite := (hG.1 u).1.subset fun _ h ↦ h.1
  have hle : ({v, w} : Set V).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub hfin).trans (hG.2 u hu)
  rw [Set.ncard_pair hne] at hle
  omega

/-- In a `1`-saturated subcubic graph with `δ ≥ 2`, a neighbor of a `3`-vertex distinct from its
unique `3`-neighbor is a `2`-vertex. -/
theorem adj_two_of_one_saturated [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSaturatedSubcubic G 1) (hmin : ∀ x : V, 2 ≤ G.degree x) {u v w : V}
    (hu : IsKVertex G 3 u) (hv : IsKVertex G 3 v) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : w ≠ v) :
    IsKVertex G 2 w := by
  have hle : G.degree w ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) w
  have hge : 2 ≤ G.degree w := hmin w
  have hnot3 : G.degree w ≠ 3 := fun h3 ↦
    hvw (unique_three_neighbor_of_one_saturated hG hu (isKVertex_iff_degree_eq.mpr h3) hv huw huv)
  exact isKVertex_iff_degree_eq.mpr (by omega)

private lemma phiWeight20_union_disjoint [DecidableEq V] (G : SimpleGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) :
    phiWeight20 G (A ∪ B) = phiWeight20 G A + phiWeight20 G B :=
  Finset.sum_union hdisj

/-- Weight difference identity for replacing a subset `R ⊆ S` by `A`. -/
theorem phiWeight20_replace [DecidableEq V] (G : SimpleGraph V) {S R A : Finset V}
    (hRS : R ⊆ S) (hSA : Disjoint S A) :
    phiWeight20 G ((S \ R) ∪ A) + phiWeight20 G R = phiWeight20 G S + phiWeight20 G A := by
  have hdisj1 : Disjoint (S \ R) A := hSA.mono_left Finset.sdiff_subset
  have hdisj2 : Disjoint (S \ R) R := Finset.sdiff_disjoint
  rw [phiWeight20_union_disjoint G hdisj1, add_right_comm, ← phiWeight20_union_disjoint G hdisj2,
    Finset.sdiff_union_of_subset hRS]

private lemma inNbrs_nonempty_of_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : u ∉ S) :
    1 ≤ (inNbrs G S u).card := by
  classical
  by_contra hlt
  have hempty : inNbrs G S u = ∅ := Finset.card_eq_zero.mp (by omega)
  have hind : G.IsIndepSet ((insert u S : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
    · exact absurd rfl hxy
    · intro hadj
      have hmem : y ∈ inNbrs G S x := (mem_inNbrs G S x y).mpr ⟨hadj, hyS⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty y hmem
    · intro hadj
      have hmem : x ∈ inNbrs G S y := (mem_inNbrs G S y x).mpr ⟨hadj.symm, hxS⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    · exact hS.1 hxS hyS hxy
  have hphi : phiWeight20 G (insert u S) = vertexWeight20 G u + phiWeight20 G S := by
    simp only [phiWeight20, Finset.sum_insert hu]
  have hw : 7 ≤ vertexWeight20 G u := vertexWeight20_ge_seven_of_min_deg_two hG hmin u
  have hle := hS.2 (insert u S) hind
  omega

/-- Every vertex outside an optimal independent set `S` has at most two neighbors outside `S`. -/
theorem complNbrs_card_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : u ∉ S) :
    (complNbrs G S u).card ≤ 2 := by
  have hsum := inNbrs_card_add_complNbrs_card G S u
  have hin := inNbrs_nonempty_of_notMem hG hmin hS hu
  have hdeg : G.degree u ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) u
  omega

/-- Every `2`-vertex outside an optimal independent set `S` has at most one neighbor outside `S`. -/
theorem complNbrs_card_le_one_of_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : u ∉ S) (h2 : IsKVertex G 2 u) :
    (complNbrs G S u).card ≤ 1 := by
  have hsum := inNbrs_card_add_complNbrs_card G S u
  have hin := inNbrs_nonempty_of_notMem hG hmin hS hu
  have hdeg : G.degree u = 2 := isKVertex_iff_degree_eq.mp h2
  omega

/-- **Claim 1.1** of `arXiv:2407.07424`: in a `1`-saturated subcubic graph with
minimum degree at least `2`, no two `3`-vertices outside a maximum-weight independent set `S` are
adjacent. -/
theorem claim11_no_adj_three_vertices_in_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (hu3 : IsKVertex G 3 u) (hv3 : IsKVertex G 3 v) :
    ¬ G.Adj u v := by
  classical
  intro hadj
  have hvu : v ∈ complNbrs G S u := (mem_complNbrs G S u v).mpr ⟨hadj, hv⟩
  have hcpos : 1 ≤ (complNbrs G S u).card := Finset.card_pos.mpr ⟨v, hvu⟩
  have hsum := inNbrs_card_add_complNbrs_card G S u
  have hdeg : G.degree u = 3 := isKVertex_iff_degree_eq.mp hu3
  have hin_le : (inNbrs G S u).card ≤ 2 := by omega
  have hall2 : ∀ x ∈ inNbrs G S u, vertexWeight20 G x = 7 := by
    intro x hx
    obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hx
    have hxv : x ≠ v := fun h ↦ hv (h ▸ hxS)
    exact vertexWeight20_eq_seven_of_two (adj_two_of_one_saturated hG hmin hu3 hv3 hadj hux hxv)
  have hphiR : phiWeight20 G (inNbrs G S u) ≤ 14 := by
    calc phiWeight20 G (inNbrs G S u)
        = ∑ x ∈ inNbrs G S u, 7 := Finset.sum_congr rfl hall2
      _ = (inNbrs G S u).card * 7 := by simp
      _ ≤ 2 * 7 := Nat.mul_le_mul_right 7 hin_le
  have hphiu : vertexWeight20 G u = 20 := vertexWeight20_eq_twenty_of_adj_three hu3 hv3 hadj
  let S' := (S \ inNbrs G S u) ∪ {u}
  have hind : G.IsIndepSet (S' : Set V) := by
    intro a ha b hb hab
    simp only [S', Finset.coe_union, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_union,
      Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    rcases ha with ⟨haS, haN⟩ | rfl <;> rcases hb with ⟨hbS, hbN⟩ | rfl
    · exact hS.1 haS hbS hab
    · intro hadj'
      exact haN ((mem_inNbrs G S b a).mpr ⟨hadj'.symm, haS⟩)
    · intro hadj'
      exact hbN ((mem_inNbrs G S a b).mpr ⟨hadj', hbS⟩)
    · exact absurd rfl hab
  have hRS : inNbrs G S u ⊆ S := fun x hx ↦ ((mem_inNbrs G S u x).mp hx).2
  have hdisj : Disjoint S ({u} : Finset V) := Finset.disjoint_singleton_right.mpr hu
  have hrep : phiWeight20 G S' + phiWeight20 G (inNbrs G S u) =
      phiWeight20 G S + phiWeight20 G ({u} : Finset V) :=
    phiWeight20_replace G hRS hdisj
  have hphiA : phiWeight20 G ({u} : Finset V) = 20 := by
    simp only [phiWeight20, Finset.sum_singleton, hphiu]
  have hle := hS.2 S' hind
  omega

/-- The unique neighbor of `u` outside `S` when `(complNbrs G S u).card = 1` (e.g., when `u` is a
bad `2`-vertex or a weak bad `3`-vertex), defaulting to `u` otherwise. -/
noncomputable def badNbr [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : V := by
  classical
  exact if h : (complNbrs G S u).Nonempty then h.choose else u

/-- Definitional unfolding of `badNbr`. -/
lemma badNbr_def [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) :
    badNbr G S u =
      @dite _ (complNbrs G S u).Nonempty (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ u) := by
  unfold badNbr
  convert rfl

/-- A vertex `u` is a *$\mathcal{P}_{1,2}$-vertex* if it lies on a maximal path of type
$\mathcal{P}_1$ or $\mathcal{P}_2$ in $G[\overline{S}]$ (i.e., `u` is a weak bad `3`-vertex or a
bad `2`-vertex whose outside neighbor is not a mid bad `3`-vertex). -/
@[expose] def IsP12Vertex [Fintype V] (G : SimpleGraph V) (S : Finset V) (u : V) : Prop :=
  IsWeakBadThree G S u ∨ (IsBadTwo G S u ∧ ¬ IsMidBadThree G S (badNbr G S u))

/-- Every $\mathcal{P}_{1,2}$-vertex is a bad vertex. -/
theorem isP12Vertex_isBadVertex [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hu : IsP12Vertex G S u) :
    IsBadVertex G S u := by
  rcases hu with h | ⟨h, _⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

private lemma badNbr_mem_complNbrs [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hcard : (complNbrs G S u).card = 1) :
    badNbr G S u ∈ complNbrs G S u := by
  have hne : (complNbrs G S u).Nonempty := Finset.card_pos.mp (by omega)
  unfold badNbr
  by_cases h : (complNbrs G S u).Nonempty
  · simp [h, h.choose_spec]
  · exact absurd hne h

/-- When `(complNbrs G S u).card = 1`, `complNbrs G S u = {badNbr G S u}`. -/
theorem complNbrs_eq_singleton_badNbr [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hcard : (complNbrs G S u).card = 1) :
    complNbrs G S u = {badNbr G S u} := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hmem := badNbr_mem_complNbrs hcard
  rw [hw, Finset.mem_singleton] at hmem
  rw [hw, hmem]

/-- When `(complNbrs G S u).card = 1`, any neighbor of `u` outside `S` equals `badNbr G S u`. -/
theorem eq_badNbr_of_adj_notMem [Fintype V] {G : SimpleGraph V} {S : Finset V} {u w : V}
    (hcard : (complNbrs G S u).card = 1) (hadj : G.Adj u w) (hw : w ∉ S) :
    w = badNbr G S u := by
  have hmem : w ∈ complNbrs G S u := (mem_complNbrs G S u w).mpr ⟨hadj, hw⟩
  rw [complNbrs_eq_singleton_badNbr hcard, Finset.mem_singleton] at hmem
  exact hmem

private lemma badNbr_notMem [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hcard : (complNbrs G S u).card = 1) :
    badNbr G S u ∉ S :=
  ((mem_complNbrs G S u (badNbr G S u)).mp (badNbr_mem_complNbrs hcard)).2

/-- When `(complNbrs G S u).card = 1`, `u` is adjacent to `badNbr G S u`. -/
theorem adj_badNbr [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hcard : (complNbrs G S u).card = 1) :
    G.Adj u (badNbr G S u) :=
  ((mem_complNbrs G S u (badNbr G S u)).mp (badNbr_mem_complNbrs hcard)).1

/-- When `(complNbrs G S u).card = 1`, `badNbr G S u ≠ u`. -/
theorem badNbr_ne [Fintype V] {G : SimpleGraph V} {S : Finset V} {u : V}
    (hcard : (complNbrs G S u).card = 1) :
    badNbr G S u ≠ u :=
  (adj_badNbr hcard).ne'

/-- For a weak bad `3`-vertex `u`, `badNbr G S u` is a bad `2`-vertex outside `S`. -/
theorem badNbr_of_weakBadThree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : IsWeakBadThree G S u) :
    IsBadTwo G S (badNbr G S u) ∧ badNbr G S (badNbr G S u) = u := by
  obtain ⟨huS, hu3, hcard⟩ := hu
  set u' := badNbr G S u
  have hu'S : u' ∉ S := badNbr_notMem hcard
  have huu' : G.Adj u u' := adj_badNbr hcard
  have hdeg_le : G.degree u' ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) u'
  have hdeg_ge : 2 ≤ G.degree u' := hmin u'
  have hnot3 : G.degree u' ≠ 3 := fun h3 ↦
    claim11_no_adj_three_vertices_in_compl hG hmin hS huS hu'S hu3
      (isKVertex_iff_degree_eq.mpr h3) huu'
  have hu'2 : IsKVertex G 2 u' := isKVertex_iff_degree_eq.mpr (by omega)
  have hle1 : (complNbrs G S u').card ≤ 1 := complNbrs_card_le_one_of_two hG hmin hS hu'S hu'2
  have hmem : u ∈ complNbrs G S u' := (mem_complNbrs G S u' u).mpr ⟨huu'.symm, huS⟩
  have hge1 : 1 ≤ (complNbrs G S u').card := Finset.card_pos.mpr ⟨u, hmem⟩
  have hcard' : (complNbrs G S u').card = 1 := by omega
  exact ⟨⟨hu'S, hu'2, hcard'⟩, (eq_badNbr_of_adj_notMem hcard' huu'.symm huS).symm⟩

/-- For a bad `2`-vertex `u`, `badNbr G S u` lies outside `S` and is either a bad `2`-vertex or a
mid bad `3`-vertex. -/
theorem badNbr_of_badTwo [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : IsBadTwo G S u) :
    IsBadVertex G S (badNbr G S u) := by
  obtain ⟨huS, _, hcard⟩ := hu
  set u' := badNbr G S u
  have hu'S : u' ∉ S := badNbr_notMem hcard
  have huu' : G.Adj u u' := adj_badNbr hcard
  have hmem : u ∈ complNbrs G S u' := (mem_complNbrs G S u' u).mpr ⟨huu'.symm, huS⟩
  have hge1 : 1 ≤ (complNbrs G S u').card := Finset.card_pos.mpr ⟨u, hmem⟩
  have hle2 : (complNbrs G S u').card ≤ 2 := complNbrs_card_le_two hG hmin hS hu'S
  have hdeg_le : G.degree u' ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) u'
  have hdeg_ge : 2 ≤ G.degree u' := hmin u'
  have hcases : G.degree u' = 2 ∨ G.degree u' = 3 := by omega
  rcases hcases with h2 | h3
  · have hle1 : (complNbrs G S u').card ≤ 1 :=
      complNbrs_card_le_one_of_two hG hmin hS hu'S (isKVertex_iff_degree_eq.mpr h2)
    exact Or.inl ⟨hu'S, isKVertex_iff_degree_eq.mpr h2, by omega⟩
  · have hc12 : (complNbrs G S u').card = 1 ∨ (complNbrs G S u').card = 2 := by omega
    rcases hc12 with hc1 | hc2
    · exact Or.inr (Or.inl ⟨hu'S, isKVertex_iff_degree_eq.mpr h3, hc1⟩)
    · exact Or.inr (Or.inr ⟨hu'S, isKVertex_iff_degree_eq.mpr h3, hc2⟩)

/-- A mid bad `3`-vertex has a unique neighbor inside `S`. -/
theorem midBadThree_inNbrs [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : IsMidBadThree G S u) :
    ∃ x : V, inNbrs G S u = {x} ∧ IsKVertex G 3 x := by
  classical
  obtain ⟨huS, hu3, hcard⟩ := hu
  have hsum := inNbrs_card_add_complNbrs_card G S u
  have hdeg : G.degree u = 3 := isKVertex_iff_degree_eq.mp hu3
  have hin1 : (inNbrs G S u).card = 1 := by omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hin1
  have hxmem : x ∈ inNbrs G S u := by rw [hx]; exact Finset.mem_singleton_self x
  obtain ⟨hux, hxS⟩ := (mem_inNbrs G S u x).mp hxmem
  refine ⟨x, hx, ?_⟩
  have hdeg_le : G.degree x ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) x
  have hdeg_ge : 2 ≤ G.degree x := hmin x
  by_contra hnot3
  have hdeg_ne3 : G.degree x ≠ 3 := fun h3 ↦ hnot3 (isKVertex_iff_degree_eq.mpr h3)
  have hx2 : IsKVertex G 2 x := isKVertex_iff_degree_eq.mpr (by omega)
  have hphix : vertexWeight20 G x = 7 := vertexWeight20_eq_seven_of_two hx2
  have hphiu : 14 ≤ vertexWeight20 G u := vertexWeight20_ge_fourteen_of_three hu3
  let S' := (S \ inNbrs G S u) ∪ {u}
  have hind : G.IsIndepSet (S' : Set V) := by
    intro a ha b hb hab
    simp only [S', Finset.coe_union, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_union,
      Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    rcases ha with ⟨haS, haN⟩ | rfl <;> rcases hb with ⟨hbS, hbN⟩ | rfl
    · exact hS.1 haS hbS hab
    · intro hadj
      exact haN ((mem_inNbrs G S b a).mpr ⟨hadj.symm, haS⟩)
    · intro hadj
      exact hbN ((mem_inNbrs G S a b).mpr ⟨hadj, hbS⟩)
    · exact absurd rfl hab
  have hRS : inNbrs G S u ⊆ S := fun y hy ↦ ((mem_inNbrs G S u y).mp hy).2
  have hdisj : Disjoint S ({u} : Finset V) := Finset.disjoint_singleton_right.mpr huS
  have hrep : phiWeight20 G S' + phiWeight20 G (inNbrs G S u) =
      phiWeight20 G S + phiWeight20 G ({u} : Finset V) :=
    phiWeight20_replace G hRS hdisj
  have hphiR : phiWeight20 G (inNbrs G S u) = 7 := by
    rw [hx]; simp only [phiWeight20, Finset.sum_singleton, hphix]
  have hphiA : phiWeight20 G ({u} : Finset V) = vertexWeight20 G u := by
    simp only [phiWeight20, Finset.sum_singleton]
  have hle := hS.2 S' hind
  omega

/-- A mid bad `3`-vertex has two distinct neighbors outside `S`, both bad `2`-vertices. -/
theorem midBadThree_complNbrs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : IsMidBadThree G S u) :
    ∃ v w : V, v ≠ w ∧ ¬ G.Adj v w ∧ complNbrs G S u = {v, w} ∧
      IsBadTwo G S v ∧ IsBadTwo G S w ∧ badNbr G S v = u ∧ badNbr G S w = u := by
  obtain ⟨huS, hu3, hcard⟩ := hu
  obtain ⟨v, w, hvw, hset⟩ := Finset.card_eq_two.mp hcard
  have hvmem : v ∈ complNbrs G S u := by rw [hset]; simp
  have hwmem : w ∈ complNbrs G S u := by rw [hset]; simp
  obtain ⟨huv, hvS⟩ := (mem_complNbrs G S u v).mp hvmem
  obtain ⟨huw, hwS⟩ := (mem_complNbrs G S u w).mp hwmem
  have hv_two : IsKVertex G 2 v := by
    have hdeg_le : G.degree v ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) v
    have hdeg_ge : 2 ≤ G.degree v := hmin v
    have hnot3 : G.degree v ≠ 3 := fun h3 ↦
      claim11_no_adj_three_vertices_in_compl hG hmin hS huS hvS hu3
        (isKVertex_iff_degree_eq.mpr h3) huv
    exact isKVertex_iff_degree_eq.mpr (by omega)
  have hw_two : IsKVertex G 2 w := by
    have hdeg_le : G.degree w ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) w
    have hdeg_ge : 2 ≤ G.degree w := hmin w
    have hnot3 : G.degree w ≠ 3 := fun h3 ↦
      claim11_no_adj_three_vertices_in_compl hG hmin hS huS hwS hu3
        (isKVertex_iff_degree_eq.mpr h3) huw
    exact isKVertex_iff_degree_eq.mpr (by omega)
  have hvc1 : (complNbrs G S v).card = 1 := by
    have hle1 := complNbrs_card_le_one_of_two hG hmin hS hvS hv_two
    have hge1 : 1 ≤ (complNbrs G S v).card :=
      Finset.card_pos.mpr ⟨u, (mem_complNbrs G S v u).mpr ⟨huv.symm, huS⟩⟩
    omega
  have hwc1 : (complNbrs G S w).card = 1 := by
    have hle1 := complNbrs_card_le_one_of_two hG hmin hS hwS hw_two
    have hge1 : 1 ≤ (complNbrs G S w).card :=
      Finset.card_pos.mpr ⟨u, (mem_complNbrs G S w u).mpr ⟨huw.symm, huS⟩⟩
    omega
  have hbv : badNbr G S v = u := (eq_badNbr_of_adj_notMem hvc1 huv.symm huS).symm
  have hbw : badNbr G S w = u := (eq_badNbr_of_adj_notMem hwc1 huw.symm huS).symm
  have hnadj : ¬ G.Adj v w := by
    intro hadj
    have hfin_ne : (inNbrs G S v).Nonempty :=
      Finset.card_pos.mp (by have := inNbrs_nonempty_of_notMem hG hmin hS hvS; omega)
    obtain ⟨f, hf⟩ := hfin_ne
    obtain ⟨hvf, hfS⟩ := (mem_inNbrs G S v f).mp hf
    have hsub : ({u, w, f} : Finset V) ⊆ G.neighborFinset v := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [mem_neighborFinset]
      rcases ha with rfl | rfl | rfl
      · exact huv.symm
      · exact hadj
      · exact hvf
    have hfu : f ≠ u := fun h ↦ huS (h ▸ hfS)
    have hfw : f ≠ w := fun h ↦ hwS (h ▸ hfS)
    have hcard3 : 3 ≤ (G.neighborFinset v).card := by
      calc 3 = ({u, w, f} : Finset V).card := by
            rw [Finset.card_insert_of_notMem (by simp [huw.ne, hfu.symm]),
              Finset.card_pair hfw.symm]
        _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
    have hdeg2 : G.degree v = 2 := isKVertex_iff_degree_eq.mp hv_two
    rw [card_neighborFinset_eq_degree] at hcard3
    omega
  exact ⟨v, w, hvw, hnadj, hset, ⟨hvS, hv_two, hvc1⟩, ⟨hwS, hw_two, hwc1⟩, hbv, hbw⟩

/-- Any two vertices outside `S` at distance `≤ 3` in `G` have a shared neighbor in `S` or
adjacent neighbors in `S`. -/
theorem edist_gt_three_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hn2 : ∀ x : V, ¬ (G.Adj u x ∧ G.Adj x v))
    (hn3a : ∀ x ∈ complNbrs G S u, ∀ y ∈ inNbrs G S v, ¬ G.Adj x y)
    (hn3b : ∀ x ∈ inNbrs G S u, ∀ y ∈ complNbrs G S v, ¬ G.Adj x y) :
    (3 : ℕ∞) < G.edist u v := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hle)
  rw [← hp] at hle
  have hlen : p.length ≤ 3 := Nat.cast_le.mp hle
  cases p with
  | nil => exact huv rfl
  | @cons _ x _ hux q =>
    cases q with
    | nil => exact hnadj hux
    | @cons _ y _ hxy r =>
      cases r with
      | nil => exact hn2 x ⟨hux, hxy⟩
      | @cons _ z _ hyz s =>
        cases s with
        | nil =>
          by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
          · exact hS.1 hxS hyS hxy.ne hxy
          · exact hn3b x ((mem_inNbrs G S u x).mpr ⟨hux, hxS⟩)
              y ((mem_complNbrs G S v y).mpr ⟨hyz.symm, hyS⟩) hxy
          · exact hn3a x ((mem_complNbrs G S u x).mpr ⟨hux, hxS⟩)
              y ((mem_inNbrs G S v y).mpr ⟨hyz.symm, hyS⟩) hxy
          · have hxu : u ∈ complNbrs G S x := (mem_complNbrs G S x u).mpr ⟨hux.symm, hu⟩
            have hxy' : y ∈ complNbrs G S x := (mem_complNbrs G S x y).mpr ⟨hxy, hyS⟩
            have huy : u ≠ y := fun h ↦ hnadj (h ▸ hyz)
            have hxc2 : 2 ≤ (complNbrs G S x).card :=
              Finset.one_lt_card.mpr ⟨u, hxu, y, hxy', huy⟩
            have hyx : x ∈ complNbrs G S y := (mem_complNbrs G S y x).mpr ⟨hxy.symm, hxS⟩
            have hyv' : v ∈ complNbrs G S y := (mem_complNbrs G S y v).mpr ⟨hyz, hv⟩
            have hxv : x ≠ v := fun h ↦ hnadj (h ▸ hux)
            have hyc2 : 2 ≤ (complNbrs G S y).card :=
              Finset.one_lt_card.mpr ⟨x, hyx, v, hyv', hxv⟩
            have hx3 : IsKVertex G 3 x := by
              have hle' := complNbrs_card_le_two hG hmin hS hxS
              have hsum := inNbrs_card_add_complNbrs_card G S x
              have hin := inNbrs_nonempty_of_notMem hG hmin hS hxS
              have hdeg_le : G.degree x ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) x
              exact isKVertex_iff_degree_eq.mpr (by omega)
            have hy3 : IsKVertex G 3 y := by
              have hle' := complNbrs_card_le_two hG hmin hS hyS
              have hsum := inNbrs_card_add_complNbrs_card G S y
              have hin := inNbrs_nonempty_of_notMem hG hmin hS hyS
              have hdeg_le : G.degree y ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) y
              exact isKVertex_iff_degree_eq.mpr (by omega)
            exact claim11_no_adj_three_vertices_in_compl hG hmin hS hxS hyS hx3 hy3 hxy
        | cons _ _ => simp at hlen; omega

end MaxWeightStructure

end Papers.arxiv_2407_07424
