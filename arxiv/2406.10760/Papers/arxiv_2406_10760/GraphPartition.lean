module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs

import Mathlib.Data.Nat.Choose.Basic

/-!
# Balanced Graph Cuts and Good Vertex Subsets

This module formalizes Section 4.1 of `arXiv:2406.10760`: given any finite simple graph
$\mathcal{G} = (V, E)$ on $|V| \ge 2$ vertices, a balanced cut $S \subseteq V$ of size
$\lfloor |V| / 2 \rfloor$ carries at least $|E| / 2 = |V| d / 4$ crossing edges, and under the
bounded maximum-degree condition $d_{\max} \le C d$ (with $d > 0$, or more generally $C \ge 1$),
filtering $S$ yields a $(1 / (16 C), d / 4)$-good vertex subset $T \subseteq S$.

## Main declarations

- `Papers.arxiv_2406_10760.outDegree`: number of neighbors of vertex $i$ outside $Q$.
- `Papers.arxiv_2406_10760.cutEdgeCount`: number of edges crossing the cut $(S, S^c)$.
- `Papers.arxiv_2406_10760.IsGoodVertexSubset`: $(\delta, k)$-good vertex subset predicate.
- `Papers.arxiv_2406_10760.exists_balanced_cut_ge_half_edges`: existence of a balanced cut
  $S$ with $|S| = \lfloor |V| / 2 \rfloor$ and $|E(S, S^c)| \ge |E| / 2 = |V| d / 4$.
- `Papers.arxiv_2406_10760.exists_good_vertex_subset`: existence of a
  $(1 / (16 C), d / 4)$-good vertex subset $T$ with $|T| \le \lfloor |V| / 2 \rfloor$.

## Source correspondence

In `main.tex` (`arXiv:2406.10760`), Section 4.1 (lines 1544–1609):
- Line 1545: `outDegree`.
- Definition 4.1 (lines 1546–1549): `IsGoodVertexSubset`.
- Lemma 4.3 (`\label{lem:bipar}`, lines 1564–1578): `cutEdgeCount`,
  `exists_balanced_cut_two_mul_ge_card_edgeFinset`, `exists_balanced_cut_ge_half_edges`.
- Lemma 4.2 (`\label{lem:T-set}`, lines 1551–1553 and 1581–1609):
  `one_le_of_forall_degree_le_mul_averageDegree`, `exists_good_vertex_subset_of_one_le`,
  `exists_good_vertex_subset`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2406_10760

section OutDegreeAndCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of neighbors of vertex `i` in `Γ` lying outside the subset `Q`:
$d^{\mathrm{out}}_i(Q) = |\{j \in Q^c : i \sim j\}|$. -/
def outDegree (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (Q : Finset V) (i : V) : ℕ :=
  (Finset.univ.filter fun j ↦ j ∉ Q ∧ Γ.Adj i j).card

/-- Definitional unfolding of `outDegree`. -/
theorem outDegree_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (Q : Finset V) (i : V) :
    outDegree Γ Q i = (Finset.univ.filter fun j ↦ j ∉ Q ∧ Γ.Adj i j).card := by
  rfl

/-- Equivalence `outDegree Γ Q i = (Γ.neighborFinset i \ Q).card`. -/
theorem outDegree_eq_card_neighborFinset_sdiff (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (Q : Finset V) (i : V) :
    outDegree Γ Q i = (Γ.neighborFinset i \ Q).card := by
  rw [outDegree_def]
  congr 1
  ext j
  simp [SimpleGraph.mem_neighborFinset, and_comm]

/-- Out-degree outside any subset `Q` is bounded above by the full graph degree. -/
theorem outDegree_le_degree (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (Q : Finset V) (i : V) :
    outDegree Γ Q i ≤ Γ.degree i := by
  rw [outDegree_eq_card_neighborFinset_sdiff, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.sdiff_subset

/-- Antitonicity of `outDegree` in the forbidden vertex set: if `T ⊆ S`, then
`outDegree Γ S i ≤ outDegree Γ T i`. -/
theorem outDegree_anti (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {T S : Finset V}
    (hTS : T ⊆ S) (i : V) :
    outDegree Γ S i ≤ outDegree Γ T i := by
  rw [outDegree_def, outDegree_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨fun hT ↦ hj.1 (hTS hT), hj.2⟩

/-- Out-degree outside the empty set equals the full graph degree. -/
@[simp, grind =]
theorem outDegree_empty (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (i : V) :
    outDegree Γ ∅ i = Γ.degree i := by
  rw [outDegree_eq_card_neighborFinset_sdiff, Finset.sdiff_empty,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Out-degree outside `Finset.univ` vanishes identically. -/
@[simp, grind =]
theorem outDegree_univ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (i : V) :
    outDegree Γ Finset.univ i = 0 := by
  rw [outDegree_def]
  simp

/-- Number of edges of `Γ` crossing the cut `(S, Sᶜ)`:
$|E(S, S^c)| = \sum_{i \in S} d^{\mathrm{out}}_i(S)$. -/
def cutEdgeCount (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V) : ℕ :=
  ∑ i ∈ S, outDegree Γ S i

/-- Definitional unfolding of `cutEdgeCount`. -/
theorem cutEdgeCount_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V) :
    cutEdgeCount Γ S = ∑ i ∈ S, outDegree Γ S i := by
  rfl

/-- Ordered-pair cardinality representation of `cutEdgeCount`:
$|E(S, S^c)| = |\{(i, j) \in S \times S^c : i \sim j\}|$. -/
theorem cutEdgeCount_eq_card_ordered (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V) :
    cutEdgeCount Γ S = ((S ×ˢ Sᶜ).filter fun p ↦ Γ.Adj p.1 p.2).card := by
  rw [cutEdgeCount_def]
  have hfilter : ((S ×ˢ Sᶜ).filter fun p ↦ Γ.Adj p.1 p.2) =
      S.biUnion fun i ↦ (Finset.univ.filter fun j ↦ j ∉ S ∧ Γ.Adj i j).map
        ⟨Prod.mk i, fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, hj⟩, hadj⟩
      exact ⟨i, hi, j, ⟨hj, hadj⟩, rfl⟩
    · rintro ⟨a, ha, b, ⟨hb, hadj⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨⟨ha, hb⟩, hadj⟩
  rw [hfilter, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_map, outDegree_def]
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map] at hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := hp₁
    obtain ⟨j₂, _, hEq⟩ := hp₂
    exact hne (Prod.mk.inj hEq).1.symm

/-- Unordered-edge cardinality representation of `cutEdgeCount`:
$|E(S, S^c)|$ equals the number of edges in `Γ.edgeFinset` having one endpoint in `S` and the
other endpoint outside `S`. -/
theorem cutEdgeCount_eq_card_cutEdges (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V) :
    cutEdgeCount Γ S =
      (Γ.edgeFinset.filter fun e ↦ ∃ i ∈ S, ∃ j ∈ Sᶜ, e = s(i, j)).card := by
  rw [cutEdgeCount_eq_card_ordered]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hp.2, p.1, hp.1.1, p.2, Finset.mem_compl.mpr hp.1.2, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (hp₂.1.2 (h1 ▸ hp₁.1.1))
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_compl] at he
    obtain ⟨hedge, i, hi, j, hj, rfl⟩ := he
    refine ⟨(i, j), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    exact ⟨⟨hi, hj⟩, hedge⟩

/-- Every cut counts at most the total number of edges in `Γ`. -/
theorem cutEdgeCount_le_card_edgeFinset (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V) :
    cutEdgeCount Γ S ≤ Γ.edgeFinset.card := by
  rw [cutEdgeCount_eq_card_cutEdges]
  exact Finset.card_filter_le _ _

/-- Twice the cut edge count is bounded above by the sum of vertex degrees. -/
theorem two_mul_cutEdgeCount_le_sum_degrees (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (S : Finset V) :
    2 * cutEdgeCount Γ S ≤ ∑ i : V, Γ.degree i := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact Nat.mul_le_mul_left 2 (cutEdgeCount_le_card_edgeFinset Γ S)

/-- Cut symmetry: `cutEdgeCount Γ Sᶜ = cutEdgeCount Γ S`. -/
theorem cutEdgeCount_compl (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V) :
    cutEdgeCount Γ Sᶜ = cutEdgeCount Γ S := by
  rw [cutEdgeCount_eq_card_ordered, cutEdgeCount_eq_card_ordered]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ hEq
    exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not] at hp ⊢
    exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩

end OutDegreeAndCut

section GoodSubsetAndPartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset of vertices `T ⊆ V` is `(δ, k)`-good in `Γ` if `|T| ≥ δ |V|` and every vertex
`i ∈ T` has at least `k` neighbors in `Γ` outside `T`. -/
def IsGoodVertexSubset (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (δ k : ℝ)
    (T : Finset V) : Prop :=
  δ * (Fintype.card V : ℝ) ≤ (T.card : ℝ) ∧ ∀ i ∈ T, k ≤ (outDegree Γ T i : ℝ)

/-- Definitional unfolding of `IsGoodVertexSubset`. -/
theorem isGoodVertexSubset_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (δ k : ℝ)
    (T : Finset V) :
    IsGoodVertexSubset Γ δ k T =
      (δ * (Fintype.card V : ℝ) ≤ (T.card : ℝ) ∧ ∀ i ∈ T, k ≤ (outDegree Γ T i : ℝ)) := by
  rfl

@[simp, grind =]
theorem isGoodVertexSubset_iff (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {δ k : ℝ}
    {T : Finset V} :
    IsGoodVertexSubset Γ δ k T ↔
      δ * (Fintype.card V : ℝ) ≤ (T.card : ℝ) ∧ ∀ i ∈ T, k ≤ (outDegree Γ T i : ℝ) := by
  exact Iff.rfl

private lemma choose_half_le_four_mul_choose_sub_two {N : ℕ} (hN : 2 ≤ N) :
    N.choose (N / 2) ≤ 4 * (N - 2).choose (N / 2 - 1) := by
  set ℓ : ℕ := N / 2
  have hℓ_pos : 0 < ℓ := by omega
  have hℓ_le : ℓ ≤ N := by omega
  have hℓ_le_sub : ℓ ≤ N - 1 := by omega
  have hN_sub_ℓ_pos : 0 < N - ℓ := by omega
  have h1 : (N - 1) * (N - 2).choose (ℓ - 1) = (N - 1).choose ℓ * ℓ := by
    have hs := Nat.add_one_mul_choose_eq (N - 2) (ℓ - 1)
    have hN1 : N - 2 + 1 = N - 1 := by omega
    have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
    rw [hN1, hℓ1] at hs
    exact hs
  have h2 : N * (N - 1).choose ℓ = N.choose ℓ * (N - ℓ) := by
    have hs := Nat.add_one_mul_choose_eq (N - 1) (N - ℓ - 1)
    have hN0 : N - 1 + 1 = N := by omega
    have hNℓ : N - ℓ - 1 + 1 = N - ℓ := by omega
    rw [hN0, hNℓ] at hs
    have hsym1 : (N - 1).choose (N - ℓ - 1) = (N - 1).choose ℓ := by
      have hsub : N - 1 - ℓ = N - ℓ - 1 := by omega
      rw [← hsub, Nat.choose_symm hℓ_le_sub]
    have hsym2 : N.choose (N - ℓ) = N.choose ℓ := Nat.choose_symm hℓ_le
    rw [hsym1, hsym2] at hs
    exact hs
  have hid : ℓ * (N - ℓ) * N.choose ℓ = N * (N - 1) * (N - 2).choose (ℓ - 1) := by
    calc
      ℓ * (N - ℓ) * N.choose ℓ
          = (N.choose ℓ * (N - ℓ)) * ℓ := by ring
      _ = (N * (N - 1).choose ℓ) * ℓ := by rw [h2]
      _ = N * ((N - 1).choose ℓ * ℓ) := by ring
      _ = N * ((N - 1) * (N - 2).choose (ℓ - 1)) := by rw [← h1]
      _ = N * (N - 1) * (N - 2).choose (ℓ - 1) := by ring
  have hineq : N * (N - 1) ≤ 4 * (ℓ * (N - ℓ)) := by
    have hmod : N = 2 * ℓ ∨ N = 2 * ℓ + 1 := by omega
    rcases hmod with hN2 | hN2
    · have hNℓ : N - ℓ = ℓ := by omega
      rw [hNℓ, hN2]
      calc
        (2 * ℓ) * (2 * ℓ - 1) ≤ (2 * ℓ) * (2 * ℓ) :=
          Nat.mul_le_mul_left (2 * ℓ) (Nat.sub_le _ _)
        _ = 4 * (ℓ * ℓ) := by ring
    · have hNℓ : N - ℓ = ℓ + 1 := by omega
      have hsub1 : N - 1 = 2 * ℓ := by omega
      rw [hNℓ, hsub1, hN2]
      nlinarith
  have hmul : ℓ * (N - ℓ) * N.choose ℓ ≤ ℓ * (N - ℓ) * (4 * (N - 2).choose (ℓ - 1)) := by
    calc
      ℓ * (N - ℓ) * N.choose ℓ
          = N * (N - 1) * (N - 2).choose (ℓ - 1) := hid
      _ ≤ (4 * (ℓ * (N - ℓ))) * (N - 2).choose (ℓ - 1) :=
          Nat.mul_le_mul_right _ hineq
      _ = ℓ * (N - ℓ) * (4 * (N - 2).choose (ℓ - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hℓ_pos hN_sub_ℓ_pos)

private lemma card_powersetCard_filter_mem_not_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {i j : V} (hij : i ≠ j) :
    ((Finset.powersetCard ℓ (Finset.univ : Finset V)).filter
        fun U ↦ i ∈ U ∧ j ∉ U).card =
      (Fintype.card V - 2).choose (ℓ - 1) := by
  let R : Finset V := (Finset.univ.erase i).erase j
  have hR_card : R.card = Fintype.card V - 2 := by
    have hj_mem : j ∈ (Finset.univ : Finset V).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
    omega
  rw [← hR_card, ← Finset.card_powersetCard (ℓ - 1) R]
  symm
  refine Finset.card_bij (fun W _ ↦ insert i W) ?_ ?_ ?_
  · intro W hW
    rw [Finset.mem_powersetCard] at hW
    have hi_not : i ∉ W := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hW.1 hi)).2).1 rfl
    have hj_not : j ∉ W := fun hj ↦ (Finset.mem_erase.mp (hW.1 hj)).1 rfl
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i W, ?_⟩
    · rw [Finset.card_insert_of_notMem hi_not, hW.2]
      omega
    · simp [hij.symm, hj_not]
  · intro W₁ hW₁ W₂ hW₂ hEq
    rw [Finset.mem_powersetCard] at hW₁ hW₂
    have hi₁ : i ∉ W₁ := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hW₁.1 hi)).2).1 rfl
    have hi₂ : i ∉ W₂ := fun hi ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hW₂.1 hi)).2).1 rfl
    have her := congrArg (fun s : Finset V ↦ s.erase i) hEq
    simpa only [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using her
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU
    refine ⟨U.erase i, ?_, Finset.insert_erase hU.2.1⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx' := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_univ x⟩⟩
      rintro rfl
      exact hU.2.2 hx'.2
    · rw [Finset.card_erase_of_mem hU.2.1, hU.1.2]

private lemma sum_powersetCard_cutEdgeCount (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ U ∈ Finset.powersetCard ℓ (Finset.univ : Finset V), cutEdgeCount Γ U =
      2 * Γ.edgeFinset.card * (Fintype.card V - 2).choose (ℓ - 1) := by
  let Pset : Finset (Finset V) := Finset.powersetCard ℓ (Finset.univ : Finset V)
  have hcut (U : Finset V) :
      cutEdgeCount Γ U =
        ∑ i : V, ∑ j : V, if i ∈ U ∧ j ∉ U ∧ Γ.Adj i j then 1 else 0 := by
    rw [cutEdgeCount_def]
    have hinner (i : V) :
        outDegree Γ U i = ∑ j : V, if j ∉ U ∧ Γ.Adj i j then 1 else 0 := by
      rw [outDegree_def, Finset.card_filter]
    simp_rw [hinner]
    rw [← Finset.sum_subset (Finset.subset_univ U) fun i _ hiU ↦ ?_]
    · refine Finset.sum_congr rfl fun i hiU ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hiU]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [hiU]
  calc
    ∑ U ∈ Pset, cutEdgeCount Γ U
        = ∑ U ∈ Pset, ∑ i : V, ∑ j : V, if i ∈ U ∧ j ∉ U ∧ Γ.Adj i j then 1 else 0 :=
          Finset.sum_congr rfl fun U _ ↦ hcut U
    _ = ∑ i : V, ∑ U ∈ Pset, ∑ j : V, if i ∈ U ∧ j ∉ U ∧ Γ.Adj i j then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ i : V, ∑ j : V, ∑ U ∈ Pset, if i ∈ U ∧ j ∉ U ∧ Γ.Adj i j then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : V, ∑ j : V, if Γ.Adj i j then (Fintype.card V - 2).choose (ℓ - 1) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hadj : Γ.Adj i j
          · simp only [hadj, and_true, ↓reduceIte, ← Finset.card_filter]
            exact card_powersetCard_filter_mem_not_mem hℓ (Γ.ne_of_adj hadj)
          · simp [hadj]
    _ = (∑ i : V, Γ.degree i) * (Fintype.card V - 2).choose (ℓ - 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_ite, Finset.sum_const,
            Finset.sum_const_zero, add_zero, smul_eq_mul]
          congr 2
          ext j
          simp [SimpleGraph.mem_neighborFinset]
    _ = 2 * Γ.edgeFinset.card * (Fintype.card V - 2).choose (ℓ - 1) := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges]

/-- Natural-number balanced-cut bound: every finite simple graph on `|V| ≥ 2` vertices admits a
subset `S` of size `|V| / 2` with `|E| ≤ 2 * |E(S, Sᶜ)|`. -/
theorem exists_balanced_cut_two_mul_ge_card_edgeFinset (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (hN : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      Γ.edgeFinset.card ≤ 2 * cutEdgeCount Γ S := by
  let ℓ : ℕ := Fintype.card V / 2
  let Pset : Finset (Finset V) := Finset.powersetCard ℓ (Finset.univ : Finset V)
  have hℓ : 1 ≤ ℓ := by omega
  have hℓ_le : ℓ ≤ Fintype.card V := by omega
  have hPset_card : Pset.card = (Fintype.card V).choose ℓ := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hPset_nonempty : Pset.Nonempty := by
    rw [← Finset.card_pos, hPset_card]
    exact Nat.choose_pos hℓ_le
  have hsum : ∑ U ∈ Pset, (2 * cutEdgeCount Γ U) =
      Γ.edgeFinset.card * (4 * (Fintype.card V - 2).choose (ℓ - 1)) := by
    rw [← Finset.mul_sum, sum_powersetCard_cutEdgeCount Γ hℓ]
    ring
  have hle : ∑ _U ∈ Pset, Γ.edgeFinset.card ≤ ∑ U ∈ Pset, (2 * cutEdgeCount Γ U) := by
    rw [Finset.sum_const, smul_eq_mul, hPset_card, hsum, mul_comm _ Γ.edgeFinset.card]
    exact Nat.mul_le_mul_left Γ.edgeFinset.card (choose_half_le_four_mul_choose_sub_two hN)
  obtain ⟨S, hS_mem, hS_le⟩ := Finset.exists_le_of_sum_le hPset_nonempty hle
  rw [Finset.mem_powersetCard] at hS_mem
  exact ⟨S, hS_mem.2, hS_le⟩

/-- Balanced-cut edge bound (real form): every finite simple graph `Γ` on `|V| ≥ 2` vertices admits
a vertex subset `S` of cardinality `|V| / 2` with
`|E| / 2 ≤ |E(S, Sᶜ)|` and `|V| * d / 4 ≤ |E(S, Sᶜ)|`, where `d = Γ.averageDegree`. -/
theorem exists_balanced_cut_ge_half_edges (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (hN : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      (Γ.edgeFinset.card : ℝ) / 2 ≤ (cutEdgeCount Γ S : ℝ) ∧
      (Fintype.card V : ℝ) * Γ.averageDegree / 4 ≤ (cutEdgeCount Γ S : ℝ) := by
  obtain ⟨S, hcard, hcut⟩ := exists_balanced_cut_two_mul_ge_card_edgeFinset Γ hN
  have hcutR : (Γ.edgeFinset.card : ℝ) ≤ 2 * (cutEdgeCount Γ S : ℝ) := by
    exact_mod_cast hcut
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have havg := SimpleGraph.averageDegree_mul_card_eq_two_mul_card_edgeFinset Γ
  refine ⟨S, hcard, by linarith, by linarith⟩

omit [DecidableEq V] in
/-- If `Γ` has positive average degree and every vertex degree satisfies `deg(i) ≤ C * d`, then
automatically `1 ≤ C`. -/
theorem one_le_of_forall_degree_le_mul_averageDegree (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {C : ℝ} (havg : 0 < Γ.averageDegree)
    (hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree) :
    1 ≤ C := by
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hz : Γ.averageDegree = 0 := SimpleGraph.averageDegree_eq_zero_of_isEmpty Γ
    linarith
  have hsum : Γ.averageDegree * (Fintype.card V : ℝ) = ∑ i : V, (Γ.degree i : ℝ) :=
    SimpleGraph.averageDegree_mul_card_eq_sum_degrees Γ
  have hle : ∑ i : V, (Γ.degree i : ℝ) ≤ (Fintype.card V : ℝ) * (C * Γ.averageDegree) := by
    calc
      ∑ i : V, (Γ.degree i : ℝ) ≤ ∑ _i : V, (C * Γ.averageDegree) :=
        Finset.sum_le_sum fun i _ ↦ hdeg i
      _ = (Fintype.card V : ℝ) * (C * Γ.averageDegree) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_pos : 0 < Γ.averageDegree * (Fintype.card V : ℝ) := mul_pos havg hcard_pos
  nlinarith

/-- Existence of a `(1 / (16 * C), d / 4)`-good vertex subset `T` with `|T| ≤ |V| / 2`, assuming
`|V| ≥ 2`, `1 ≤ C`, and `deg(i) ≤ C * d` for all `i : V` (including edgeless graphs `d = 0`). -/
theorem exists_good_vertex_subset_of_one_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {C : ℝ} (hN : 2 ≤ Fintype.card V) (hC : 1 ≤ C)
    (hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree) :
    ∃ T : Finset V, T.card ≤ Fintype.card V / 2 ∧
      IsGoodVertexSubset Γ (1 / (16 * C)) (Γ.averageDegree / 4) T := by
  obtain ⟨S, hScard, _, hScut⟩ := exists_balanced_cut_ge_half_edges Γ hN
  have hC_pos : 0 < C := by linarith
  have hN_le_four_S : (Fintype.card V : ℝ) ≤ 4 * (S.card : ℝ) := by
    have hnat : Fintype.card V ≤ 4 * S.card := by omega
    exact_mod_cast hnat
  have htwo_S_le_N : 2 * (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hnat : 2 * S.card ≤ Fintype.card V := by omega
    exact_mod_cast hnat
  rcases eq_or_lt_of_le (SimpleGraph.averageDegree_nonneg Γ) with hd0 | havg
  · refine ⟨S, hScard.le, ?_, ?_⟩
    · have h16 : (4 : ℝ) ≤ 16 * C := by linarith
      have hdiv : (Fintype.card V : ℝ) / (16 * C) ≤ (Fintype.card V : ℝ) / 4 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) h16
      have : (1 / (16 * C)) * (Fintype.card V : ℝ) = (Fintype.card V : ℝ) / (16 * C) := by ring
      linarith
    · intro i _
      rw [← hd0]
      simp
  · let T : Finset V := S.filter fun i ↦ Γ.averageDegree / 4 ≤ (outDegree Γ S i : ℝ)
    have hT_sub : T ⊆ S := Finset.filter_subset _ S
    have hT_card_le : T.card ≤ Fintype.card V / 2 := (Finset.card_le_card hT_sub).trans hScard.le
    have hsum_split : (cutEdgeCount Γ S : ℝ) =
        ∑ i ∈ T, (outDegree Γ S i : ℝ) + ∑ i ∈ S \ T, (outDegree Γ S i : ℝ) := by
      rw [cutEdgeCount_def, Nat.cast_sum, ← Finset.sum_union disjoint_sdiff,
        Finset.union_sdiff_of_subset hT_sub]
    have hsum_T : ∑ i ∈ T, (outDegree Γ S i : ℝ) ≤ (T.card : ℝ) * (C * Γ.averageDegree) := by
      calc
        ∑ i ∈ T, (outDegree Γ S i : ℝ)
            ≤ ∑ _i ∈ T, (C * Γ.averageDegree) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hle : (outDegree Γ S i : ℝ) ≤ (Γ.degree i : ℝ) := by
                exact_mod_cast outDegree_le_degree Γ S i
              exact hle.trans (hdeg i)
        _ = (T.card : ℝ) * (C * Γ.averageDegree) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_sdiff :
        ∑ i ∈ S \ T, (outDegree Γ S i : ℝ) ≤
          ((S.card : ℝ) - (T.card : ℝ)) * (Γ.averageDegree / 4) := by
      have hcard_sdiff : ((S \ T).card : ℝ) = (S.card : ℝ) - (T.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hT_sub, Nat.cast_sub (Finset.card_le_card hT_sub)]
      calc
        ∑ i ∈ S \ T, (outDegree Γ S i : ℝ)
            ≤ ∑ _i ∈ S \ T, (Γ.averageDegree / 4) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_sdiff] at hi
              have hnot : ¬ Γ.averageDegree / 4 ≤ (outDegree Γ S i : ℝ) := by
                intro hge
                exact hi.2 (Finset.mem_filter.mpr ⟨hi.1, hge⟩)
              linarith
        _ = ((S \ T).card : ℝ) * (Γ.averageDegree / 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((S.card : ℝ) - (T.card : ℝ)) * (Γ.averageDegree / 4) := by
              rw [hcard_sdiff]
    have hlower : (S.card : ℝ) * Γ.averageDegree / 2 ≤ (cutEdgeCount Γ S : ℝ) := by
      have hmul : (2 * (S.card : ℝ)) * Γ.averageDegree ≤ (Fintype.card V : ℝ) * Γ.averageDegree :=
        mul_le_mul_of_nonneg_right htwo_S_le_N havg.le
      linarith
    have hbound : (S.card : ℝ) * Γ.averageDegree / 4 ≤
        (C - 1 / 4) * Γ.averageDegree * (T.card : ℝ) := by
      linarith
    have hbound2 : (S.card : ℝ) * Γ.averageDegree / 4 ≤
        C * Γ.averageDegree * (T.card : ℝ) := by
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * Γ.averageDegree * (T.card : ℝ) := by positivity
      linarith
    have hS_le_4CT : (S.card : ℝ) ≤ 4 * C * (T.card : ℝ) := by
      nlinarith
    have hN_le_16CT : (Fintype.card V : ℝ) ≤ 16 * C * (T.card : ℝ) := by
      linarith
    have hcard_good : (1 / (16 * C)) * (Fintype.card V : ℝ) ≤ (T.card : ℝ) := by
      rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 16 * C)]
      linarith
    refine ⟨T, hT_card_le, hcard_good, ?_⟩
    intro i hi
    have hge_S : Γ.averageDegree / 4 ≤ (outDegree Γ S i : ℝ) := (Finset.mem_filter.mp hi).2
    have hanti : (outDegree Γ S i : ℝ) ≤ (outDegree Γ T i : ℝ) := by
      exact_mod_cast outDegree_anti Γ hT_sub i
    exact hge_S.trans hanti

/-- Existence of a `(1 / (16 * C), d / 4)`-good vertex subset `T` with `|T| ≤ |V| / 2` for any
finite simple graph `Γ` on `|V| ≥ 2` vertices with positive average degree `d = Γ.averageDegree > 0`
and bounded maximum degree `deg(i) ≤ C * d`. -/
theorem exists_good_vertex_subset (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {C : ℝ} (hN : 2 ≤ Fintype.card V) (havg : 0 < Γ.averageDegree)
    (hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree) :
    ∃ T : Finset V, T.card ≤ Fintype.card V / 2 ∧
      IsGoodVertexSubset Γ (1 / (16 * C)) (Γ.averageDegree / 4) T :=
  exists_good_vertex_subset_of_one_le Γ hN
    (one_le_of_forall_degree_le_mul_averageDegree Γ havg hdeg) hdeg

end GoodSubsetAndPartitions

end Papers.arxiv_2406_10760
